# The semi-clean series

The definition is two declarations in `lean/CleanStream.lean`: `SettledWord` (line 1424) and `SemiCleanOf` (line 1488). They rest on three smaller pieces: `due`, `feedOf` and `LastWord`.

The Lean is the home of the definition. Its reasoning is in `docs/designs/acquisition.md` (Route 2: the vendor's data in the stream; The semi-clean series), called "the design" below. The evidence on the vendor's stream is in `docs/designs/research/stream.md`, Part 2, cited below by feature number.

Two of the five compute something: `due` gives a time, `feedOf` gives a list. The other three, `LastWord`, `SettledWord` and `SemiCleanOf`, compute nothing: each is a test, which takes a candidate and answers yes or no. None of them finds the bar or the series. A separate theorem for each says that at most one candidate passes.

| Name | Kind | Takes | Gives |
|---|---|---|---|
| `due p d b` | function | the period, the delay, a bar | a time |
| `feedOf l` | function | a list of records | its statements, in order |
| `LastWord s b` | test | a feed, a candidate bar | yes or no |
| `SettledWord p d r b` | test | the period, the delay, a raw topic, a candidate bar | yes or no |
| `SemiCleanOf p d r c` | test | the period, the delay, a raw topic, a candidate series | yes or no |

## The data

- A bar (`Bar`): a window's start, its `date`, and five values (open, high, low, close, volume). It holds no place in a series, no version and no mark that it is final: the vendor's bar message has none (features 1 and 3).
- A window: the time span of one bar, from `date` to `date + p`, where `p` is the period. A window is named by its `date`: two bars of one `date` are two versions of one window. No test below takes a window as an argument. Each takes a bar, and the window meant is that bar's own.
- A statement (`Statement`): one bar, and the time it was read, `readAt`.
- A statement counts (`begun`) when `date ≤ readAt`: it was read once its window had begun. A statement read earlier is the reading's error, a timestamp in the wrong unit say (feature 9). A statement that does not count is ignored by every test below.
- A feed (`Feed`): a log of statements, in the order read. That every log of statements is a feed the vendor can give is a modelling choice.
- A record (`Record`): either `said st`, a statement, or `mark t`, a watermark. A watermark says that acquisition has read the vendor up to the time `t` with no gap. The Lean takes each watermark as written; making it true is acquisition's job. The stream has no sequence number and no replay (feature 5), so at the start and after each disconnect acquisition reads the history for the gap, and writes no watermark until it has (the design, Route 2, The raw topic).
- The raw topic `r`: a log of records, in the order written.

## The running example

The period `p` is 1 minute and the delay `d` is 1 minute. The raw topic holds seven records. Its five bars, v0 to v4, all have the date 09:30: they are five versions of one window.

| # | Record | Counts? |
|---|---|---|
| 1 | said v0, read 09:29 | no: read before 09:30 |
| 2 | said v1, read 09:30:40 | yes |
| 3 | said v2, read 09:31:05 | yes |
| 4 | mark 09:31:30 | |
| 5 | said v3, read 09:31:50 | yes |
| 6 | mark 09:32:00 | |
| 7 | said v4, read 09:45 | yes |

## `due p d b`: a time

```lean
def due (p d : Nat) (b : Bar) : Nat := b.date + p + d
```

- It reads the bar's `date` alone, and no log.
- It gives the time a watermark must reach for the bar's window to settle: the window's end, `date + p`, plus the delay `d`. For this vendor's real-time stream the design sets `d` at 15 minutes, the time in which the vendor re-sends a bar (Route 2, Its parameters; feature 1).
- It is only ever compared with a watermark. A watermark `mark t` is due for `b`'s window when `due p d b ≤ t`.
- In the example: `due` is 09:30 + 1 min + 1 min = 09:32, the same for v0 to v4. Record 4 (09:31:30) is not due for the window. Record 6 (09:32:00) is.

## `feedOf l`: the statements of a list of records

- It drops the watermarks and keeps the statements, in order.
- In the example: `feedOf` of records 1 to 5 is the statements 1, 2, 3 and 5.

## `LastWord s b`: is `b` the last thing said of its window?

```lean
def LastWord (s : Feed) (b : Bar) : Prop :=
  ∃ n st, s.get n = some st ∧ st.begun = true ∧ st.bar = b ∧
    ∀ m st', n < m → s.get m = some st' → st'.begun = true → st'.bar.date ≠ b.date
```

The answer is yes when both hold:

1. Some statement of `s`, at a position `n`, counts, and its bar is exactly `b`: the same date and the same five values.
2. No statement of `s` after position `n` that counts has `b`'s date.

- "After" means a later position in the log, not a later `readAt` (point 3 below).
- At most one bar of a window passes (`LastWord.unique`). None passes if no statement that counts is of the window.
- In the example, with `s` the statements 1, 2, 3 and 5:
  - v3 passes: statement 5 gives it, and nothing follows.
  - v2 fails clause 2: statement 5 follows it and has its date.
  - v0 fails clause 1: statement 1 does not count.
- With `s` all five statements, v4 passes and v3 fails.

## `SettledWord p d r b`: is `b` the last word when the raw topic first marks its window complete?

The test goes in three steps:

1. Find the cut: the first watermark of `r` that is due for `b`'s window. Call the records before it `l`.
2. Take the statements of `l`: `feedOf l`.
3. Ask `LastWord (feedOf l) b`.

- If `r` holds no due watermark yet, there is no cut, and no bar of the window passes.
- Everything after the cut is ignored. So a bar that passes keeps passing as `r` grows (`SettledWord.mono`), and at most one bar of a window passes (`SettledWord.unique`).

```lean
def SettledWord (p d : Nat) (r : Log Record) (b : Bar) : Prop :=
  ∃ l t, Log.ofList (l ++ [Record.mark t]) ≤ r ∧ due p d b ≤ t ∧
    (∀ t', Record.mark t' ∈ l → t' < due p d b) ∧ LastWord (Log.ofList (feedOf l)) b
```

| The Lean | What it says | Step |
|---|---|---|
| `∃ l t, Log.ofList (l ++ [Record.mark t]) ≤ r` | `r` begins with the records `l`, then a watermark `t`. On logs, `≤` means "is a beginning of". | 1 |
| `due p d b ≤ t` | That watermark is due for `b`'s window. | 1 |
| `∀ t', Record.mark t' ∈ l → t' < due p d b` | No watermark within `l` is due for it. So `t` is the first due one, and the cut is fixed. | 1 |
| `LastWord (Log.ofList (feedOf l)) b` | `b` is the last word among the statements before the cut. | 2, 3 |

In the example:

- For v3: `due` is 09:32. The first watermark at or past 09:32 is record 6, so `l` is records 1 to 5. Its statements are 1, 2, 3 and 5, among which v3 is the last word. v3 passes.
- For v4: it has the same date, so the same `due` and the same cut. Statement 7 is after the cut, so v4 is not among the statements tested. v4 fails.

## `SemiCleanOf p d r c`: is `c` the semi-clean series of `r`?

```lean
structure SemiCleanOf (p d : Nat) (r : Log Record) (c : Log KLine) : Prop where
  valid    : Valid c
  settled  : ∀ n k, c.get n = some k → SettledWord p d r (barOf k)
  complete : ∀ b, SettledWord p d r b → (b.kline 0).Keeps → ∃ n k, c.get n = some k ∧ barOf k = b
```

Two conversions appear in it:

- `barOf k`: the k-line `k` without its `index`, a bar.
- `b.kline 0`: the bar `b` as a k-line at place 0. It is used only to ask whether `b`'s values keep market's rules, which do not read the place.

The answer is yes when all three hold:

- `valid`: `c` is a well-formed stream. Each k-line's `index` is its place, the dates strictly ascend, and each k-line keeps market's rules.
- `settled`: every k-line of `c`, its `index` taken off, passes `SettledWord`. So nothing else is in `c`.
- `complete`: every bar that passes `SettledWord` and keeps market's rules is a k-line of `c`. So nothing is left out.

At most one series passes (`SemiCleanOf.unique`).

## What the example shows

- The semi-clean series holds v3, and it always will (SettledWord.mono).
- The clean data of this feed would hold v4.
- If v3 breaks market's rules, the window has no k-line, even though v2 kept them.

## What is proved about it

The design states the same in words: `docs/designs/acquisition.md`, The semi-clean series.

- At most one of each. A window has at most one settled word (`SettledWord.unique`), and a raw topic has at most one semi-clean series (`SemiCleanOf.unique`).
- A process gives it, with `p > 0`.
  - The settling process gives the semi-clean series of every raw topic, finite or endless, whatever comes late (`settleP_semiClean`).
  - Any process that gives it gives what the settling process gives (`semiClean_iff`). So `SemiCleanOf` alone pins down acquisition's output.
- How it relates to the clean data (`CleanOf`), which no process gives (`no_process_raw`).
  - On a finite raw topic that is on time, it is the clean data (`SemiCleanOf.clean`).
  - Otherwise, as bars, it differs from the clean data only on windows not yet settled and on windows spoken of late (`settledWord_iff_lastWord`, `SemiCleanOf.bar_iff`).
  - As k-lines it can also differ in the places after a late window.
- A late word comes after its window's cut, so no settled word is taken from it (`LateWord.after_cut`); a statement read once begun after the cut is one (`LateWord.of_cut`); a finite raw topic has none exactly when `NoLateWord` holds (`noLateWord_iff`).
- A larger delay adds no late word (`cut_le`, `LateWord.mono`).
- A window dated before a k-line of the series is settled, and whether it has a k-line in the series is final (`SemiCleanOf.mark_before`, `SemiCleanOf.settled_before`, `SemiCleanOf.bar_before`).

## Points for discussion

Each point gives what the definition does, the evidence, the reading, and what it leaves for the next task. The next task is acquisition's spec on the semi-clean series (`docs/opening.md`). "The design" is `docs/designs/acquisition.md`; a feature number is one of `docs/designs/research/stream.md`, Part 2.

### 1. The cut is a record, not a clock

- **What the definition does.** The cut is the first due watermark, by its position in the log. A statement read after 09:32 but written before that watermark still counts.
- **What is forced.** A process sees only its input, so the moment a window settles has to be a record of the log (the design, The semi-clean series, first bullet; Route 2, "Time is in the data").
- **What the theorems show, and what they do not.** A rule that gives the clean data of every raw topic on time gives a window's bar only once a due watermark is read (`correct_waits`), and no such rule is earlier than the settling rule (`settle_earliest`). Both take "on time" as the watermarks define it (`OnTime`, `NoLateWord`). So they do not rule out a cut on `readAt`, which is also in the input. The design says so: a rule that takes its time from the reading times is outside the statement (Route 2, "No correct rule is earlier").
- **Why a watermark and not `readAt`.** A `readAt` moves only when the vendor speaks, and a window with no bar is normal (feature 4): a quiet window would never settle. A `readAt` also says nothing of a gap: the stream has no sequence number and no replay (feature 5).
- **What a true watermark buys.** `CleanOf` and `SemiCleanOf` are both defined on the feed as read. A false watermark, written over an unfilled gap, breaks neither definition, nor `SemiCleanOf.bar_iff`: the statements that come after it are late words. What it breaks is the link between "as read" and "as the vendor said": a lost message looks like a quiet minute (feature 5). So the series is only as complete as what was read.
- **For the next task.** A true watermark is a requirement on the reader: fill each gap from the history before writing the next watermark (the design, Route 2, The raw topic). The Lean takes each watermark as written.

### 2. The delay `d`

- **What the definition does.** `d` is a parameter. Nothing in the Lean sets its value.
- **Where its value comes from.** The vendor re-sends a bar on the stream for 15 minutes (features 1 and 7), and the design sets `d` from this for the real-time stream (Route 2, Its parameters). With `d` at 15 minutes or more, every re-send comes before the cut. For the delayed stream the vendor does not state how re-sent bars are handled, so `d` is not set there (the design, What is left; feature 11).
- **What no `d` removes.** The vendor's revisions in the history have no limit: cancels days later, splits at any time, daily files replaced (features 6 to 8). They reach the raw topic only when acquisition reads the history again, and no `d` puts them before the cut. So `d` removes the stream's re-sends from the corrections; it never removes the history's.
- **The cost.** Every k-line is at least `d` late. Before a window settles, its versions are its bar still forming, which the chart reads (the design, Route 2, The settled series). Market's contract has `OngoingKLine` for those.
- **A problem this shows in the contract.** Before a window settles, the place its bar will take is not known, so `OngoingKLine.index` cannot be promised: `docs/notes/definition.market.md`, point 3.
- **What a larger `d` gives.** If `d ≤ d'`, each window's cut under `d'` is at or after its cut under `d` (`cut_le`), and every late word under `d'` is late under `d` (`LateWord`, `LateWord.mono`): a larger `d` adds no late word.

### 3. "Last" is by position in the log, not by `readAt`

- **What the definition does.** `LastWord` compares positions in the log. The two orders agree if acquisition writes statements in the order it reads them. The model does not require that.
- **The evidence favours the log's order.** A connection is one TCP stream, so messages arrive in the order the vendor sent them (feature 2). The vendor's rule is that a bar with a timestamp already seen replaces the earlier one (feature 1), so "latest" is the latest to arrive. `readAt` is acquisition's clock: two statements can share a millisecond, and a clock can step back.
- **What it requires.** The reader writes statements in the order it receives them. That is axiom A5 on the raw topic (the design, The axioms of the published stream; `stream.md`, Part 1).
- **Still open.** A gap is filled from the history, and the vendor gives no order between a history statement and a stream statement of one window. Within a cut, whichever is written later wins. The vendor's verdict is that the history is the version to trust where the two differ (feature 6), but it does not say whether the history, asked during the session, holds a complete bar for the minute now running (feature 3). Whether a statement records which feed it came from is open too (the design, What is left).
- **For the next task.** The order acquisition writes history and stream statements in.

### 4. No fallback when the settled word breaks market's rules

- **What the definition does.** The window has no k-line, even if an earlier version (v2 in the example) kept the rules.
- **Why.** By the vendor's own rule, a later version replaces the earlier one (feature 1). So v2 is a bar the vendor has taken back, and a series holding it would state what the vendor no longer says.
- **The `begun` rule is no precedent.** A statement read before its window began has a wrong date, a unit error (feature 9), so it is no word on that window at all. A bar that breaks the rules has the right date: it is the vendor's word on the window, and a wrong one.
- **It matches the clean data.** `CleanOf` drops such a window too, "whatever was said of it before". A fallback in one definition and not the other would make them differ on a raw topic on time, against `SemiCleanOf.clean`.
- **For the next task.** The refused bars, as a topic computed from the raw topic, tell a reader why the window is missing (the design, The semi-clean series, last bullet; What is left).

### 5. Places are dense, not derived from the date

- **What the definition does.** `Valid`, axiom S of the design, has each k-line's `index` its place, so a window with no k-line leaves no gap in the places.
- **What the index means.** Market's `KLine.index` is "its place in its series, from 0: a position" (`lean/Contract/Market.lean`). Chanlun's records name k-lines by that position (`lean/Contract/Chanlun.lean`, the module's comment).
- **A missing window is normal.** On one heavily traded stock, 885 of 960 minutes had a bar, and a closed market has none for hours (feature 4). The vendor warns against taking bar n + 1 to be one period after bar n. The definition does not: `date` names the window, and `index` is the place.
- **An index derived from the date would fail.** It would say again what `date` says, leave a gap at every quiet minute and every night, and the n-th k-line would no longer be at index n.
- **The cost stands.** A window first spoken of late moves every later place in the clean data. So a correction cannot be applied in place, and the clean data made again is a new version of the stream, not an extension of it (the design, How the two routes work together).

### 6. A window with no k-line

- **The three cases** (the design, The semi-clean series, last bullet):
  - no due watermark has been read yet;
  - a due watermark was read, but no word on the window came before it, so it has no settled word;
  - it has a settled word, which breaks the rules.
- **Which can change.** Only the first. The second becomes a late first word, a correction, if the vendor ever speaks of the window.
- **The second is the common one.** A quiet minute, a closed market and a lost message all look like it (features 4 and 5).
- **What a reader can tell from the series alone.** Any window dated before a k-line of the series is settled: its `due` is below that k-line's, so a watermark due for it has been read (`SemiCleanOf.mark_before`). Which bar, if any, is its settled word, and whether it has a k-line in the series, do not change as more is read (`SemiCleanOf.settled_before`, `SemiCleanOf.bar_before`): its absence is final in this version of the stream. After the last k-line, a reader cannot tell the first case from the others: a watermark that settles only windows with no settled word keeping market's rules adds no k-line, so a quiet hour and a stalled acquisition look the same.
- **For the next task.** The refused bars separate the third case, and the corrections a late first word. How far settling has gone is told by the watermarks, which are in the raw topic and not in the series: something must give it to a reader of the series.

### 7. The period above 0

- **What the definition does.** `p > 0` is a condition on the settling process, not on the series: `SemiCleanOf` does not need it. The settling process starts its watermark at 0 (`Settling.init`), which would count as due for a window dated 0 if `p = d = 0` (`Settling.Semi.mark_lt`).
- **The reading.** Keep it as a hypothesis. Every real period is above 0.
- **A separate point about `p`.** `due` takes every window to be `p` long. A daily bar starts at midnight Eastern, a different UTC instant in summer and in winter (feature 9). So twice a year a day is 23 or 25 hours long, and its window settles an hour late or early. For daily bars `p` is not one number.

### 8. A date in the wrong unit

- **The error.** A timestamp read in the wrong unit dates a bar in 1970, or far in the future (feature 9).
- **What `begun` catches.** The far-future date alone: it is after its `readAt`. A bar dated 1970 passes, as its date is before its `readAt`.
- **The semi-clean series, after the first watermark.** A window dated 1970 has a `due` long past, so its cut is the raw topic's first watermark. A statement of it written after that watermark is a late word, and no settled word is taken from it (`LateWord.after_cut`).
- **The semi-clean series, before the first watermark.** Acquisition reads the history for the start gap and writes no watermark until it has (the design, Route 2, The raw topic). So the whole first read of the history is before the first watermark. A bar dated 1970 in it settles at that watermark and, if it keeps market's rules, takes place 0.
- **The clean data.** `CleanOf` and `construct` put such a bar at place 0 wherever it is read, and move every place after it.
- **For the next task.** Nothing in the definitions catches a date too early. It is the reader's to get the unit right, on both routes.

## For the next task

- The raw topic's requirements: statements written in the order received (point 3); a watermark only after the gap is filled (point 1); an order between history and stream statements (point 3).
- The refused bars and the corrections, and something that says how far settling has gone (points 4 and 6).
- What `OngoingKLine.index` holds before its window settles (`docs/notes/definition.market.md`, point 3).
- A date too early (point 8).
