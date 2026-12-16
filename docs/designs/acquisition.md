# Acquisition

Acquisition reads the vendor's bars of one series and publishes them on three topics: the raw topic, the semi-clean topic and the clean topic. No process gives the clean data of every finite raw topic, so the cleaning is done offline, and the online part publishes the semi-clean series in the meantime. The consumers merge the semi-clean and the clean topics into one current series. The Lean is `lean/CleanStream.lean`, the data, and `lean/Acquisition.lean`, the component. The evidence on the vendor's stream, with its sources, is `docs/designs/research/stream.md`. The vendor is Massive, its bars of US stocks.

## The axioms of a published stream

The axioms are read from Kafka's topic partition, as the model of a stream (`docs/designs/research/stream.md`, Part 1). Kafka is not in the definition: in the Lean a stream is a Kahn log, which holds A1 to A4 by what a log is (`Kahn.Log`). An implementation that carries a log, on Kafka say, shows that it keeps A5 to A7.

- **A1.** One ordered sequence, which only grows at its end.
- **A2.** A record, once written, is never changed.
- **A3.** Each record has a fixed position, and positions increase along the sequence.
- **A4.** Every reader sees the same sequence, from any position it starts at, as often as it likes.
- **A5.** One writer's records are in the order it wrote them, also when a write is retried.
- **A6.** No record is in the sequence twice.
- **A7.** A record written is not lost.

A series of k-lines adds one axiom:

- **S.** Each k-line's `index` is its place, a later k-line has a later date, and each k-line keeps market's rules (`CleanStream.Valid`).

## The vendor's stream

How the vendor's stream behaves (`docs/designs/research/stream.md`, Part 2, which gives the evidence for each):

1. One bar is sent several times, each time a new version, for up to 15 minutes after its window.
2. Bars do not arrive in date order: a re-sent bar is dated up to 15 minutes before bars already received.
3. No message says a bar is final, and its first version may be incomplete.
4. A window with no eligible trade has no bar. A missing bar is normal: one busy stock had bars in 885 of its 960 minutes.
5. There is no sequence number and no replay. A client that was disconnected gets nothing of what it missed, and the connection is reset every night.
6. A bar on the stream can be wrong: a trade reported more than 15 minutes late is left out, and a trade cancelled later stays in.
7. Corrections are never sent after 15 minutes. The history takes in late trades at the end of the day and drops cancelled trades a few days later. Nothing announces either: a client learns of a correction only by asking again and comparing.
8. A split rewrites the whole adjusted history, at any later time. The unadjusted history is the one the vendor advises keeping as a permanent record. A ticker can be renamed or reused.
9. A timestamp is the start of the bar's window, in UTC: milliseconds on the stream and in the history, nanoseconds in the daily files. A daily bar is stamped at midnight Eastern.
10. Only some trades count toward a bar, and price and volume count different trades.
11. The stream is real-time or 15 minutes delayed, by the plan.
12. The same bar differs in form, and can differ in value, between the stream, the history and the daily files.

## The gap

The vendor's stream holds none of the axioms. The one thing it gives is that the messages of one connection arrive in the order they were sent. Each row is what acquisition has to do so that what it publishes holds the axiom.

| Axiom | The vendor's stream | What acquisition has to do |
|---|---|---|
| A1 one sequence | each connection starts a new one; re-sent bars go back in time (1, 2, 5) | join every connection and the history into one sequence that outlives them, its order fixed by a rule |
| A2 never changed | the vendor tells clients to overwrite; the history changes later (1, 6, 7, 8) | publish a change of a bar as a further record, never as an edit; read unadjusted prices |
| A3 fixed positions | a bar has no number, only its start time, with holes where no trade counted (1, 4, 5) | give each bar its position by its own count; the date stays a field, never the position |
| A4 same for every reader | no replay; two clients see different things (5, 7, 8, 11) | read the vendor once, into one log; everything downstream reads that log, never the vendor |
| A5 the writer's order | no order of sending is stated (2) | rest the published order on nothing the vendor sends in |
| A6 no duplicate | the same bar is re-sent on purpose; the history repeats what the stream gave (1, 5, 12) | decide which version of a bar is the bar of the series, and where the other versions go |
| A7 nothing lost | nightly resets, nothing re-sent; a lost bar looks like a quiet minute (4, 5) | fill every gap of the connection from the history before going on |
| S date order, valid bars | out of date order, unnumbered, some bars wrong (2, 3, 6) | keep date order and number the bars itself; leave out a bar that breaks market's rules |

## Why the cleaning is offline

The clean data of the record is, for each window whose last word keeps market's rules, the vendor's last word on it, in date order, each k-line at its place (`CleanStream.CleanOf`). A statement read before its window began is no word of the vendor's (`CleanStream.Statement.begun`).

No process gives the clean data of every finite raw topic (`CleanStream.no_process_raw`). The reason is that the vendor may always say a window again, changed, and a process never takes back what it has given. A bar's life on the vendor's side has no moment at which it is final:

```mermaid
flowchart LR
  W["the window closes"] --> S1["first version on the stream<br/>per-second bar: 2 s after<br/>per-minute bar: not stated"]
  S1 --> S2["re-sent versions on the stream<br/>up to 15 min after"]
  S2 --> H1["the history takes in trades reported late<br/>at the end of the day"]
  H1 --> H2["the history drops cancelled trades<br/>a few days after"]
  H2 --> H3["corrections of an earlier day<br/>no limit stated"]
  H3 -.-> N["no message ever says the bar is final"]
```

So the clean data is made offline, by a function of a snapshot of the record, which is no process. What the online part can publish is each bar as known at the first watermark due for it, at least a fixed delay after its window, never changed: the semi-clean series. Most bars are never revised after 15 minutes: that needs a trade reported more than 15 minutes late, or a trade cancelled or corrected, and the vendor counts a cancel in roughly one of 100,000 to 400,000 trades. What cannot be had is a guarantee that a bar is final, not a bar that is right.

Two more limits follow from the vendor's stream. A lost bar and a quiet minute look the same on the stream (features 4, 5): only the history tells them apart, so completeness rests on reading the history for every gap of the connection. A bar first seen late cannot join a published series in date order (features 2, 4): it waits for the clean data.

## The three topics

All three are acquisition's. Its online part, two processes, writes the raw topic and the semi-clean topic (`Acquisition.Online`). Its offline part, a function of a snapshot, makes the clean data, from which the clean topic is fed (`Acquisition.Offline`).

- **The raw topic** is the vendor's statements as read, each bar as the vendor gave it with the time it was read, prices unadjusted, and watermarks, each a time up to which acquisition has read the vendor with no gap (`CleanStream.Record`). Acquisition is its one writer and computes nothing in it. It writes statements in the order it receives them. It writes a watermark only once everything up to it is read, each gap filled from the history first. It asks the history again for each window at set ages, and writes what is returned as statements like any other. It is the one record of the vendor: nothing else reads the vendor. Its spec: the raw topic is the records, nothing refused, merged, changed or added (`Acquisition.Online.Spec`). In the Lean the online part's input already holds the watermarks, each one true: a modelling choice.
- **The semi-clean topic** is the raw topic's semi-clean series (`CleanStream.SemiCleanOf`). A window of date `D` is due at its end plus the settling delay, `D + p + d` (`CleanStream.due`). Its settled word is the vendor's last word on it before the first watermark due for it (`CleanStream.SettledWord`). The semi-clean series holds, of each window whose settled word keeps market's rules, that word, as a well-formed series. It is never changed. With a watermark written at least once each watermark interval, as the design asks of the raw topic's writer, it is at most `d` and a watermark interval behind the market; the Lean does not require that. It is not final: a statement written to the raw topic after a window's due watermark stays in the raw topic, and the semi-clean topic does not take it.
- **The clean topic** is fed from the offline part. The offline part reads a snapshot of the raw record in the database, where warehousing pushes the raw topic, and makes the snapshot's clean data. Its spec: what it makes of a snapshot is the snapshot's clean data (`Acquisition.Offline.Spec`). It keeps that data in the clean store, rows stamped with their snapshot, so that no row is rewritten. It publishes the clean data up to a line, a date: the windows it has confirmed. Each publication ends with the mark of its line (`Acquisition.Published`), because a reader needs the line and the k-lines do not tell it: a window before the line may have no k-line, its bar refused or none given. Within a version the topic only grows. When a published bar has to change, the topic is removed and made again under its name, a new version, read from its start. In a working space a version of the clean topic enters the network as an input log, which acquisition passes on (`Acquisition.run`).

No topic of their own carries the corrections or the refused bars: they are statements in the raw topic, for whatever reads the raw record.

## The cleaning algorithm

The cleaning algorithm is the offline part's, and it is not yet worked out. The offline spec now asks for the clean data as `CleanStream.CleanOf` states it: the vendor's last word on each window, those that keep market's rules. The research on detecting and correcting errors in ticks and bars is `docs/designs/research/acquisition.md`. What the algorithm has to settle:

- When a window is confirmed: the horizon `H` after a window's end, the ages at which acquisition asks the history again, and how far back. The vendor announces no revision (feature 7); only asking the history again at several ages measures how late it revises.
- How the record shows that the history was asked again for a window when the answer holds no bar for it, and what such an answer means for a window the record has a bar for.
- Whether a difference found before the line may be left, a volume alone say.
- Whether a statement records which feed it came from, the stream or the history.

## The consumers

The engine and the chart read the semi-clean and the clean topics. These are two series, each with its own places. Each consumer merges them into the current k-line series: the clean topic's k-lines up to the clean topic's line, then the semi-clean topic's k-lines after it. The merge is by date and line, not by arrival: no process merges two logs by arrival (`Kahn.no_arrival_merge`). Where a publication of the clean topic changes the current series behind its end, the consumer computes again from the first changed window. The merge is the consumers' spec, and it is not yet in the Lean (`docs/designs/spec.md`).

A consumer is not told, by any topic, of a correction as it arrives (it meets it as the clean topic's bar, once the window is confirmed), why a settled window is missing, how far settling has gone, or a bar still forming. These are in the raw topic alone, which the consumers do not read.

## Parameters

- **The series' signature:** the security, the market, the exchange, the source and the period (`Acquisition.Signature`). It names the series' topics.
- **The feed:** the vendor's real-time stream or its 15-minute delayed one (feature 11).
- **The settling delay `d`:** 15 minutes for the real-time stream, the time in which the vendor re-sends a bar.
- **The watermark interval:** how often acquisition writes a watermark as it reads.
- **The horizon `H`, the ages at which the history is asked again, and how far back:** the cleaning algorithm's.

## What is left

- The cleaning algorithm (above).
- The merge, the consumers' spec, in the Lean.
- How a reader of the clean topic learns that a new version has replaced it. The proposal: the version in the topic's name, so that the name alone tells.
- How a reader of the semi-clean topic learns how far settling has gone, and why a settled window is missing. The proposal: a mark on the semi-clean topic, as the clean topic carries the marks of its lines.
- Whether the chart shows a window before it settles: its versions are in the raw topic alone.
- The value of `d` for the delayed stream, whose handling of re-sent bars the vendor does not state.
- Tying the period `p` of acquisition's spec, in milliseconds, to the period of the series' signature, a string. A window's end is its date plus `p`, a fixed length, which a daily window across a change of daylight saving time does not have (feature 9).
- The clean topic's spec in the Lean: each version the offline part's clean data up to its line, ending with the line's mark. The Lean puts no condition on it.
- Whether a per-minute bar is first sent before its minute ends. Only watching the stream settles it.
