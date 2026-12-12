# Acquisition: the published stream's axioms against the vendor's stream

Acquisition reads the vendor's bars of one series and publishes them as a stream of k-lines. Everything downstream builds on what is published and checks nothing again. This document sets the axioms the published stream must hold against the stream the vendor actually provides, states the gap, proves what cannot be had, gives the two routes that remain, defines the semi-clean series, the stream route 2 publishes, and sets the three topics of a series that follow from the two routes. The Lean is `lean/CleanStream.lean`. The evidence, with its sources, is `docs/designs/research/stream.md`; the vendor is Massive, its bars of US stocks.

## The axioms of the published stream

The axioms are read from Kafka's topic partition, as the model of a stream (`docs/designs/research/stream.md`, Part 1). Kafka itself is not in the definition: in the Lean a stream is a Kahn log, which holds A1 to A4 by what a log is (`Kahn.Log`), and an implementation that carries a log, on Kafka say, shows that it keeps A5 to A7, so that each reader reads the log that was written.

- **A1.** One ordered sequence, which only grows at its end.
- **A2.** A record, once written, is never changed.
- **A3.** Each record has a fixed position, and positions increase along the sequence.
- **A4.** Every reader sees the same sequence, from any position it starts at, as often as it likes.
- **A5.** One writer's records are in the order it wrote them, also when a write is retried.
- **A6.** No record is in the sequence twice.
- **A7.** A record written is not lost.

The clean series adds one axiom of its own:

- **S.** The bars are in date order, one bar for each date, each bar's `index` is its position, and each bar keeps market's rules. The market contract states what a valid bar is, and its records are the form the components exchange bars in. In the Lean: `CleanStream.Valid`, a well-formed k-line stream, with `CleanStream.Valid.date_inj` (one bar for each date). A well-formed stream says nothing of where its bars come from: the clean data is one, the semi-clean series another.

## The vendor's stream

How the vendor's stream behaves (`docs/designs/research/stream.md`, Part 2, which gives the evidence for each). In the Lean the vendor's feed is the log of its statements as read (`CleanStream.Feed`). Features 1, 2, 4 and 7 are stated of a feed (`Resent`, `OutOfOrder`, `Missing`, `RevisedAfter`), and two kinds of error besides: a bar that breaks market's rules (`Broken`), and a statement read before its window began (`NotYetBegun`), the reading error feature 9 warns of, which is no word of the vendor's (`Statement.begun`). Each is shown on a sample feed of invented bars (`CleanStream.sample`, `sample_resent`, …). Feature 6, a bar wrong in its values, keeps market's rules: it shows only when the vendor says the window again (`RevisedAfter`).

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

The vendor's stream holds none of the axioms. The one thing it gives is that the messages of one connection arrive in the order they were sent. Each row below is what acquisition has to do so that the published stream holds the axiom.

| Axiom | The vendor's stream | What acquisition has to do |
|---|---|---|
| A1 one sequence | each connection starts a new one; re-sent bars go back in time (1, 2, 5) | join every connection and the history into one sequence that outlives them, its order fixed by a rule |
| A2 never changed | the vendor tells clients to overwrite; the history changes later (1, 6, 7, 8) | publish a change of a bar as a further record, never as an edit; read unadjusted prices |
| A3 fixed positions | a bar has no number, only its start time, with holes where no trade counted (1, 4, 5) | give each bar its position by its own count; the date stays a field, never the position |
| A4 same for every reader | no replay; two clients see different things (5, 7, 8, 11) | read the vendor once, into one log; everything downstream reads that log, never the vendor |
| A5 the writer's order | no order of sending is stated (2) | rest the published order on nothing the vendor sends in |
| A6 no duplicate | the same bar is re-sent on purpose; the history repeats what the stream gave (1, 5, 12) | decide which version of a bar is the bar of the series, and where the other versions go |
| A7 nothing lost | nightly resets, nothing re-sent; a lost bar looks like a quiet minute (4, 5) | fill every gap of the connection from the history before going on |
| S date order, valid bars | out of date order, unnumbered, some bars wrong (2, 3, 6) | keep date order and number the bars itself; refuse and record a bar that breaks market's rules |

## What cannot be had

Three things are wanted of the clean series:

- **Live:** each bar is published within a fixed delay after its window closes.
- **Final:** each published bar is the vendor's last version of that bar.
- **Fixed:** a published bar is never changed, and the series keeps axiom S: one bar for each date, in date order.

All three at once cannot be had, and the Lean proves it on the raw topic of statements and watermarks (Route 2, below): no process gives, on every finite raw topic, only the vendor's last words, and, on every finite raw topic with no late word, each last word that keeps market's rules once a watermark due for its window has been read, whatever the delay (`CleanStream.no_live_final`); and a process that gives only last words gives nothing, on any finite feed or finite raw topic (`CleanStream.final_gives_nothing`, `final_gives_nothing_raw`). In the Lean, Fixed is being a process, Final is giving only last words, and Live is giving each such bar once a watermark due for its window has been read. Route 2's settling process is live and fixed (`CleanStream.settle_settled`): it is final that fails. The clean data of a feed is the clean stream holding, of each window whose last word keeps market's rules, that last word (`CleanStream.CleanOf`); a feed has one at most (`CleanOf.unique`), every finite feed has it (`cleanOf_construct`), and no process gives it for every feed (`CleanStream.no_process`). The reason is one: whatever a process gives as a window's bar, the vendor may say that window again, changed, and a process never takes back what it has given. A bar's life on the vendor's side has no moment at which it is final:

```mermaid
flowchart LR
  W["the window closes"] --> S1["first version on the stream<br/>per-second bar: 2 s after<br/>per-minute bar: not stated"]
  S1 --> S2["re-sent versions on the stream<br/>up to 15 min after"]
  S2 --> H1["the history takes in trades reported late<br/>at the end of the day"]
  H1 --> H2["the history drops cancelled trades<br/>a few days after"]
  H2 --> H3["corrections of an earlier day<br/>no limit stated"]
  H3 -.-> N["no message ever says the bar is final"]
```

The argument, in three steps:

1. **Final is never known.** The vendor can revise a bar within 15 minutes, at the end of the day and days later, states no last revision, and marks no bar final (features 1, 3, 7). So for any delay, a bar published at that delay may still be revised after it. Most bars are never revised after 15 minutes: that needs a trade reported more than 15 minutes late, or a trade cancelled or corrected, and the vendor counts a cancel in roughly one of 100,000 to 400,000 trades. What cannot be had is a guarantee that a bar is final, not a bar that is right.
2. **Live and Final exclude each other under Fixed.** A bar published within a fixed delay may be revised after it (step 1). Under Fixed the published bar cannot take the revision: changing it breaks A2, and a second bar of the same date breaks S. So the clean series holds the bar as known when it was published, not its last version.
3. **Without Fixed, the series is no stream.** A series whose bars are overwritten as revisions come breaks A2. A view that replaces a record already given is not a process (`Kafka.compaction_not_process`), so every reader of such a series has to check its bars again and take in corrections itself: the checking and re-checking all over the platform that the axioms are there to prevent.

So each way of building acquisition gives up one of the three:

```mermaid
flowchart TD
  L(("Live"))
  F(("Final"))
  X(("Fixed"))
  L ---|"A: publish soon and never change;<br/>later versions stay in the record"| X
  F ---|"B: publish from the history once it has settled;<br/>days late, and no moment is known final"| X
  L ---|"C: overwrite as versions come;<br/>no stream, and every reader checks again"| F
```

- **A, Live and Fixed.** The published series is each bar as known at its window's first due watermark, `d` and a watermark interval after the window, never changed: the raw topic's semi-clean series (below), which route 2's settling process gives, the period above 0 (`CleanStream.settleP_semiClean`). The versions after that delay, and the history's later revisions, are corrections: they stay in the raw topic, the history's among them once acquisition asks it again; no topic of their own carries them, and the cleaner outside the stream takes them from the record (The three topics of a series, below). The cost: a published bar can differ from the vendor's last version. By the vendor's account, a trade is cancelled in roughly one of 100,000 to 400,000 trades, and every settled session checked had at least one. The delay is a parameter: at the close, the stream's re-sends all become corrections; 15 minutes after the close, the stream's last word is taken and only the history's revisions are corrections, at the cost of every published bar being 15 minutes late.
- **B, Final and Fixed.** The clean series is read from the history once it has settled. It is not live, and even then no moment is known to be final (step 1), so it is final only as far as anyone can know. As a process it gives nothing (`CleanStream.final_gives_nothing`): it is made outside the stream, which is route 1.
- **C, Live and Final.** It breaks the axioms (step 3). It is listed to show why it is not taken.

Two more limits follow from the vendor's stream, whichever way is taken:

- **A lost bar and a quiet minute look the same on the stream** (features 4, 5). Only the history tells them apart, so completeness rests on reading the history for every gap of the connection, and on the history itself being whole, which is an assumption.
- **A bar first seen late cannot join the clean series in date order** (features 2, 4): a bar the history shows for a window the stream had nothing for, after later bars were published, would break S. Under A or B it is a correction too.

## The corollary: two routes

The theorem leaves two routes. On the first, the clean data is made outside the streaming system and the stream is fed from its store: the stream holds the clean data of a snapshot, and acquisition cleans nothing. On the second, acquisition works on the vendor's data in the stream: by the theorem, what the stream then holds is not the clean data but each bar as known at a fixed delay, the semi-clean series. The first is way B above, made again at each snapshot; the second is way A. Both give the components downstream a stream that never changes, so nothing downstream checks again.

## Route 1: the clean data made outside the stream

- **Recording.** The vendor's statements are appended, as read, to a raw store: each bar as the vendor gave it, on the stream or from the history, with the time it was read, prices unadjusted. Nothing in it is refused, merged or overwritten. In the working space the raw store is the raw topic (Route 2), pushed into the database by a consumer of its own.
- **Construction, outside the streaming system.** From a snapshot of the raw store, a finite list of statements taken as complete, a function makes the snapshot's clean data: its last words on each window, those that keep market's rules, in date order, each at its place (`CleanStream.construct`). What it makes is the snapshot's clean data (`CleanStream.cleanOf_construct`). It is a function, and no process gives what it makes of every snapshot (`CleanStream.construct_not_process`): run again on a later snapshot, it may give a series that does not extend the earlier one, which a process cannot. A statement read before its window began is no word of the vendor's, and is left out. It is written to the clean store, with the time of its snapshot. All the cleaning work in `docs/designs/research/acquisition.md` belongs here.
- **The clean topic is fed from the clean store,** and nothing in the stream cleans (`CleanStream.feed`, in the Lean the process that passes its input on). Fed whole, the topic holds the snapshot's clean data (`CleanStream.store_route`; on the sample feed, `CleanStream.sample_clean`; the bar read before its window began is not in it, `CleanStream.sample_clean_no_future`). In the working space it is fed up to a line, the windows confirmed, and holds the front part of that clean data (The three topics of a series): that step is the design's, not in the Lean.
- **Versions,** the design's, not in the Lean. While the clean store is only extended, the stream follows it, as a process does. A construction that changes bars already fed makes a new version of the clean topic: the topic is removed and made again under its name, and its readers read it from its start. A stream cannot follow a rewrite of its store.
- **The bar still forming** is not clean data, and is not in the clean store: a window's versions before it settles are in the raw topic alone, which the chart does not read (What is left).
- **What it gives:** the stream holds the clean data of its snapshot, in the working space up to the line. **What it costs:** the stream is as fresh as the last construction, and a construction that revises bars already fed costs a new version.
- **Its parameters:** how often the construction runs, on what snapshot; the confirmation horizon `H`, how long after a window's end the cleaner waits before it publishes the window; how far back a construction reaches.

## Route 2: the vendor's data in the stream

On this route the stream cannot hold the clean data of every raw topic (`CleanStream.no_process_raw`). What it holds is the raw topic's semi-clean series, defined below: of each window, the vendor's last word as of the moment the raw topic marks the window as settled. On a finite raw topic on time, the period above 0, it is the clean data; on a finite raw topic of which the vendor says nothing of a window, once begun, after a watermark due for it has been read, it is the clean data of the windows settled so far; and it is published as early as that allows. Earlier is measured by the watermarks, the model's one clock.

- **The raw topic** is the log of acquisition's records (`CleanStream.Record`): the vendor's statements as read, each bar with the time it was read, prices unadjusted, nothing refused, merged or overwritten; and watermarks, each a time up to which acquisition has read the vendor with no gap. At the start and after each disconnect, acquisition reads the history for the gap, and writes no watermark until it has. It also asks the history again for each window at set ages, and writes what it returns as statements like any other (The three topics of a series). That a watermark is true, everything up to it read, is acquisition's to make so: the Lean takes each watermark as written, a modelling choice.
- **The settled series** is computed from the raw topic by one rule (`CleanStream.settle`, as a process `CleanStream.settleP`). A window is due at its end plus `d` (`CleanStream.due`). At a watermark, each window due by it settles: its last version read so far enters the settled series if it keeps market's rules, in date order, each at its place. A statement of a window a due watermark has been read for is a correction: the settled series does not take it. A statement read before its window began is no word, and is left out. Before a window settles, its versions are its bar still forming: they are in the raw topic alone.
- **It is always a well-formed k-line stream,** whatever the raw topic holds, endless ones among them (`CleanStream.settleP_valid`): date order comes from settling, with no rule on dates.
- **It is the raw topic's semi-clean series,** the period above 0, on every raw topic, finite or endless, whatever is said late, and every process that gives it gives what the settling process gives (`CleanStream.settleP_semiClean`, `CleanStream.semiClean_iff`; The semi-clean series, below).
- **At each moment, with no late word, it is the clean data of the windows settled so far** (`CleanStream.settle_settled`): on a finite raw topic with no late word, nothing said of a window, once begun, after a watermark due for it has been read (`CleanStream.NoLateWord`), the settled series holds exactly the last words that keep market's rules on the windows a due watermark has been read for. This is the statement for the running stream. It needs a period above 0.
- **It is the clean data on a finite raw topic on time** (`CleanStream.settle_clean`, `CleanStream.settleP_clean`): with no late word, and every window spoken of settled (`CleanStream.OnTime`), the period above 0. It is then what route 1 makes of the same statements (`CleanStream.settle_eq_construct`).
- **No correct rule is earlier** (`CleanStream.settle_earliest`): the settling process gives the clean data of every finite raw topic on time, and whatever a rule that does so gives on a finite raw topic with no late word, the period above 0, the settled series gives too, the same k-line at the same place. Such a rule waits for a due watermark (`CleanStream.correct_waits`). A rule that took its time from the statements' reading times as well is outside this statement.
- **Past the horizon it differs** (`CleanStream.settle_late`): a window already in the settled series, said again changed, once begun, makes the settled series no longer the clean data. Those statements are corrections. On a finite raw topic, the period above 0, as bars, the two differ nowhere else but on windows not yet settled and on windows spoken of, once begun, after a watermark due for them (`CleanStream.SemiCleanOf.bar_iff`); as k-lines, the places after such a window may differ too.
- **Time is in the data:** a process sees only its input, so a rule that waits needs the time in the log, and the watermark is that time.
- **What the Lean does not yet cover:** whether an endless feed has clean data, and how it differs from the semi-clean series there.
- **Its parameters:** the settling delay `d`, the horizon assumed of the vendor: 15 minutes for this vendor's real-time stream, the time in which it re-sends a bar; the watermark interval; the ages at which acquisition asks the history again; the feed, real-time or delayed.

## The semi-clean series

Route 2's stream needs a definition of its own. No process gives the clean data, so a bar of a stream a process writes cannot be read as the vendor's last word. If the stream is only "what the settling rule gives", what a bar of it means is whatever that rule does, and every reader is back to checking it. The definition fixes the meaning from the data alone, apart from any rule, as `CleanStream.CleanOf` does for the clean data.

- **The moment a window settles is in the raw topic.** A process sees only its input, so the moment has to be a record of the log. A watermark `t` says that everything up to `t` has been read. A window of date `D` ends at `D + p` and is due at `D + p + d` (`CleanStream.due`). The first watermark at or after that is the first moment acquisition knows it has read everything the vendor said of the window up to its due time. Before it, a word on the window may still be on its way; after it, every word on the window is late (`CleanStream.LateWord`), and no settled word is taken from it (`CleanStream.LateWord.after_cut`).
- **A window's settled word** is the vendor's last word on it, among the statements read once their window had begun, before that first due watermark (`CleanStream.SettledWord`). It is fixed by the raw topic up to that watermark, so nothing read later changes it (`CleanStream.SettledWord.mono`). A window has one at most (`CleanStream.SettledWord.unique`). A window with no such statement before the watermark has none: a window first spoken of late.
- **The semi-clean series of a raw topic** is the well-formed k-line stream (axiom S) whose k-lines are settled words, holding each settled word that keeps market's rules (`CleanStream.SemiCleanOf`). A raw topic has one at most (`CleanStream.SemiCleanOf.unique`). It has the parameters of the raw topic's settling: the period `p`, above 0, and the delay `d`. A larger delay adds no late word: a window's first due watermark is no earlier (`CleanStream.cut_le`), and a late word under it is a late word under every delay at or below it (`CleanStream.LateWord.mono`).
- **A process gives it.** With the period above 0, the settling process gives the semi-clean series of every raw topic, finite or endless, whatever the vendor says late (`CleanStream.settleP_semiClean`), and every process that does gives, on every raw topic, what the settling process gives (`CleanStream.semiClean_iff`). So a requirement that acquisition's stream be the raw topic's semi-clean series is stated without the rule and fixes the stream exactly; a process meets it exactly when it gives what the settling rule gives.
- **It is live and fixed.** A window's settled word, if it keeps market's rules, is in the stream once its due watermark is read, and, the stream being a process's, it never changes. How late after the window's end that is: `d`, and then until acquisition writes a watermark past it. The definition bounds no such wait; acquisition writing a watermark at least once each watermark interval, as it reads, bounds it by `d` and that interval.
- **It is not final, and how far it is not is known.** On a finite raw topic on time, the period above 0, it is the clean data (`CleanStream.SemiCleanOf.clean`). On any finite raw topic, a window settled, with nothing said of it once begun after a watermark due for it, has its settled word as its last word (`CleanStream.settledWord_iff_lastWord`), and so the same bar in both (`CleanStream.SemiCleanOf.bar_iff`). So, as bars, the semi-clean series differs from the clean data only on the windows not yet settled, and on the windows the vendor speaks of, once begun, after their due watermark: those later statements are the corrections, a window first spoken of late among them. As k-lines they may differ after such a window too: a k-line's `index` is its place, and a window first spoken of late, its last word keeping market's rules, can move the places of the windows after it in the clean data. That is why the clean data, made again, is a new version of the clean topic, not an extension of it.
- **A window missing from it is one of three,** by the definitions: not yet settled, which the raw topic's watermarks tell; settled with a word that breaks market's rules, a refused bar; or with no word before its due watermark, either spoken of only late, and then among the corrections, or never spoken of at all. The raw topic tells which, to what reads it: no topic carries the refused bars or the corrections, and the consumers of the working space do not read the raw topic, so none of them is told (The three topics of a series, What it costs). A window dated before a k-line of the series is settled (`CleanStream.SemiCleanOf.mark_before`), so which bar, if any, is its settled word, and whether it has a k-line in the series, do not change as more is read (`CleanStream.SemiCleanOf.settled_before`, `CleanStream.SemiCleanOf.bar_before`): its absence does not change. After the series' last k-line, the series alone does not tell a window not yet settled from one settled with no k-line: a watermark that settles only windows with no settled word keeping market's rules adds no k-line.

## The three topics of a series

Both routes are taken. A series has three topics, each a log: the raw, the semi-clean and the clean. Acquisition writes the first two; the third is written from outside the working space.

- **The raw topic** is route 2's: the vendor's statements as read, and watermarks (`CleanStream.Record`). Acquisition is its one writer and computes nothing in it. Three things are asked of the writer. It writes statements in the order it receives them: "last" in a window's last word is by place in the log (`CleanStream.LastWord`), and the order of one connection is the one thing the vendor gives (The gap). It writes a watermark only once everything up to it is read, each gap filled from the history first. It asks the history again for each window at set ages, and writes what is returned as statements like any other: the raw topic is the one record of the vendor, and nothing else reads the vendor (The gap, A4). It has two readers: acquisition's settling process, which gives the semi-clean topic from it, and the consumer that pushes it into the database, where it is the record the cleaner reads. The other consumers do not read it.
- **The semi-clean topic** is the raw topic's semi-clean series (`CleanStream.SemiCleanOf`), which acquisition gives by the settling process, the period above 0 (`CleanStream.settleP_semiClean`). It is a well-formed k-line stream whatever the raw topic holds (`CleanStream.settleP_valid`), `d` and a watermark interval behind the market, and never changed. A statement of the history asked again, on a window already settled, is a late word (`CleanStream.LateWord`), and the topic does not take it. It is not final: it is the series to work on now.
- **The clean topic** is route 1's. The cleaner makes the clean data of a snapshot of the raw record, outside the stream (`CleanStream.construct`, `CleanStream.cleanOf_construct`) and publishes it on the clean topic up to a line: the windows it has confirmed. A snapshot's clean data is in date order, so its windows before the line are its front part, each k-line at its place. At each confirmation the line moves on, and the newly confirmed windows are appended. That the front part before a line is what the topic holds is the design's, not in the Lean.
- **A confirmation** is the cleaner's: a window is confirmed once the horizon `H` has passed since its end and the raw record holds what the vendor's history returned for it when acquisition asked again. The vendor confirms nothing: no message says a bar is final, the history takes in late trades at the end of the day and drops cancelled trades a few days later, and no last revision is stated (features 3 and 7). So `H` does not make the topic clean: whatever `H` is, each version holds its snapshot's clean data before the line, and a version may have to be replaced. A topic that only grew, each of its bars the vendor's last word however far the record is read, would hold nothing (`CleanStream.final_gives_nothing_raw`). `H` sets how often a version is replaced, and how late the clean topic is.
- **A version.** Within a version the topic only grows, and every record of it is fixed: it is the vendor's last word in every snapshot taken while the version stands, and not known to be final (What cannot be had). That holds while each later snapshot's clean data agrees, before the line, with what is published. When it does not, a published bar changed or gone, or a window before the line now with a k-line it had not, no log can take the change: a record written is never changed (A2), and a process never takes back what it has given, which is why no process gives what `construct` makes of every snapshot (`CleanStream.construct_not_process`). The topic is removed and made again under its name, a new version, read from its start. One name then stands for two logs, one after the other: the stream's axioms hold of each version, not across them, and a reader holding a place in the old one has to learn of the replacement (What is left). What was computed from the old version is the old version's.
- **The cleaner** is outside the working space, and no process. It is a function of the raw record in the database, its snapshot, and never reads the vendor: a version can be made again from the record alone. The corrections are its material and no topic's: each statement of the record read once begun after its window's cut (`CleanStream.LateWord`), the history's answers on settled windows among them. All the cleaning work in `docs/designs/research/acquisition.md` is the cleaner's.
- **The readers.** The other consumers, the engine and the chart, read the semi-clean topic and the clean topic. The two are two series, each with its own places: a window's place in one need not be its place in the other, and a result computed from one names places of that one alone. What a consumer builds from the two is its own design's.
- **How the two series differ.** As bars, on a finite raw topic, the clean data of the raw record differs from the semi-clean series only on the windows spoken of, once begun, after their due watermark, the history asked again among what is so spoken, and on those not yet settled (`CleanStream.SemiCleanOf.bar_iff`). The clean topic holds that clean data before the line only, so the two topics differ on one more kind of window: one settled and not yet confirmed is in the semi-clean topic and not yet in the clean one. On a finite raw topic on time, the period above 0, the semi-clean series and the record's clean data are the same (`CleanStream.settle_eq_construct`, `CleanStream.SemiCleanOf.clean`); they differ once a window already in the semi-clean series is said again, changed, once begun (`CleanStream.settle_late`).
- **What is no topic.** The corrections and the refused bars have none. A corrections topic was to tell a reader how the published series differs from the vendor's later word, and to show how well the horizon holds, and so how `d` is chosen: the clean topic gives the reader the bar itself, once its window is confirmed, and the cleaner counts the late words in the record and measures the change each makes. A refused-bars topic was to tell why a settled window is missing: the raw topic tells it, to what reads the raw record.
- **What it costs.** Three things no topic gives a consumer of the working space. One series: the semi-clean topic is never brought to the clean topic, so a consumer that wants a past that is clean and a present that is live joins the two itself, by date, the places of one not carrying over to the other. A correction when it arrives: a late word is in the raw topic as soon as it is read, but a consumer meets it only as the clean topic's bar, once the window is confirmed, and finds it by comparing the two series by date. Why a settled window is missing, how far settling has gone, and the bar still forming: these are in the raw topic alone, which the consumers do not read (What is left).

## Parameters of both routes

- **The series' signature:** the security, the market, the exchange, the source and the period (`Acquisition.Signature`). It sets which series the working space is, and the names of its streams.
- **The feed:** the vendor's real-time stream or its 15-minute delayed one (feature 11).

## What it means for the design so far

- The raw topic held the vendor's raw series of k-lines, and the corrections came from an input of their own. On either route the vendor's data is recorded as statements, with the time each was read.
- The cleaner's rule on dates, to keep a bar only if it is dated after every kept bar, goes. On route 1 there is no cleaner in the stream; on route 2 date order comes from settling, and a later version of a bar is a correction, not an error.
- The streams are logs, not Kafka topics: the implementation that carries them on Kafka shows that each reader reads the log written. The rest of the Lean still has Kafka's topic in it.
- What acquisition publishes live is the semi-clean series, not a clean series: no process gives the clean data. `docs/designs/spec.md` and the rest of the Lean follow: acquisition's topic of it is named for what it holds, and a requirement on it is `CleanStream.SemiCleanOf`.
- A series has three topics where it had the raw, the clean and the corrections. Acquisition writes the raw topic and the semi-clean topic; the clean topic is written from outside the working space, an input of it; no topic of their own carries the corrections. In the Lean, the comments on `CleanStream.feed` and `CleanStream.store_route` still have acquisition pass the clean series in.

## What is left

- The value of `H`, and the ages at which acquisition asks the vendor's history again, and how far back. The vendor announces no revision (feature 7), and gives one check, made on a 23 September: the sessions of the 4th to the 18th carried the marks of their cancelled trades, and those of the 21st and 22nd carried none. Only asking the history again at several ages measures it.
- How the record shows that the history was asked again for a window when the answer holds no bar for it, and what such an answer means for a window the record has a bar for: a statement is a bar, and the vendor does not describe a correction that removes a bar (`docs/designs/research/stream.md`, feature 7).
- Whether a difference the cleaner finds before the line may be left, a volume alone say: the clean topic is then no longer its snapshot's clean data there.
- How a reader of the clean topic learns that a new version has replaced it. It has to be answered: a place held in the old version says nothing of the new one. Were the version part of the name, each log would keep every axiom, and the name alone would tell.
- How a reader of the semi-clean topic learns how far settling has gone, and why a settled window is missing: only a mark in the series' own log can tell it, the consumers not reading the raw topic.
- Whether the chart shows a window before it settles: its versions are in the raw topic alone.
- On route 2: the value of `d` for the delayed stream, whose handling of re-sent bars the vendor does not state.
- Whether a statement records which feed it came from, the stream or the history.
- Whether a per-minute bar is first sent before its minute ends. Only watching the stream settles it.
