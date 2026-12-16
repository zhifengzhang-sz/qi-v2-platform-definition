# Market's contract

The definition is one module, `lean/Contract/Market.lean`, namespace `Market`. It imports nothing. It holds two records, `KLine` and `OngoingKLine`, the rules of each, and what it is for a record to keep its contract. Its records are field for field the messages of the contract's `.proto`, of whatever source gives them.

Four of its pieces compute something: `broken` gives a list of names, `OngoingKLine.kline` gives a k-line, and `KLine.rules` and `OngoingKLine.rules` are lists of rules. Two are tests, which take a record and answer yes or no: `KLine.Keeps` and `OngoingKLine.Keeps`. A theorem for each record says that the computed answer and the test agree.

| Name | Kind | Takes | Gives |
|---|---|---|---|
| `Rule α` | structure | | a name, and what holds of a record that keeps the rule |
| `broken rules x` | function | a list of rules, a record | the names of the rules it breaks, in their order |
| `KLine.rules` | list | | the k-line's three rules |
| `KLine.Keeps k` | test | a k-line | yes or no |
| `OngoingKLine.kline o` | function | an ongoing k-line | its fields as a k-line's, `asOf` left out |
| `OngoingKLine.rules` | list | | the k-line's three rules, read of `o.kline`, and one of its own |
| `OngoingKLine.Keeps o` | test | an ongoing k-line | yes or no |

## The data

- A k-line (`KLine`): a complete bar. Its `index` is its place in its series, from 0: a position. Its `date` is its window's begin time, in milliseconds since 1970-01-01 00:00:00 UTC. Its `open`, `high`, `low` and `close` are prices, and its `volume` a volume, each a `Float`.
- An ongoing k-line (`OngoingKLine`): a bar still going on. The same seven fields, its `index` the place it will take in its series when complete, and one more, `asOf`, when its values were last updated, in milliseconds since 1970-01-01 00:00:00 UTC.
- A field of type `Nat` is a uint64 on the wire. A value past 2⁶⁴ − 1 is no record there; the contract's reader refuses it, and the records here do not hold that bound.
- A price or a volume needs no more than 6 decimal places. More is not refused. This is said in the module's comment; no rule checks it.
- A record holds no period, no window's end, no series and no source. A k-line's series is known by its topic's signature (`docs/designs/spec.md`, The data).

## The running example

The first row is the bar `b₀` of `lean/CleanStream.lean`, as a k-line. The date `t₀` is 2026-09-10 09:30 Eastern.

| # | index | date | open | high | low | close | volume | `broken KLine.rules` |
|---|---|---|---|---|---|---|---|---|
| k1 | 0 | 09:30 | 100.00 | 100.50 | 99.80 | 100.20 | 12000 | none |
| k2 | 1 | 09:34 | 100.60 | 100.50 | 100.70 | 100.60 | 7000 | `range` |
| k3 | 2 | 09:35 | 100.60 | 100.90 | 100.50 | 100.80 | −5 | `volumeNotNegative` |
| k4 | 3 | 09:36 | 100.60 | +∞ | 100.50 | 100.80 | 6000 | `finite` |
| k5 | 4 | 09:37 | NaN | 100.90 | 100.50 | 100.80 | 6000 | `finite`, `range` |
| k6 | 5 | 1970-01-21 | 100.60 | 100.90 | 100.50 | 100.80 | 6000 | none |

- k2's low is above its high, and it breaks `range`.
- Every row was evaluated in Lean against this module: `broken` gives the names shown, by `#eval`, and by `decide` for k4, k5 and o2. That file is not kept.
- k5: a comparison with NaN is false, so a NaN price breaks `range` as well as `finite`.
- k4: +∞ is above every finite price, so it keeps `range`. Only `finite` catches it.
- k6: its date is `t₀` divided by 1000. A value divided as if it were seconds decodes to 1970 (`docs/designs/research/stream.md`, feature 9). No rule reads the date, so it keeps them all.

Two ongoing k-lines, with k1's seven fields:

| # | asOf | `broken OngoingKLine.rules` |
|---|---|---|
| o1 | 09:30:40 | none |
| o2 | 09:29:00 | `asOfNotBeforeDate` |

## `Rule α` and `broken`: a rule, and the names a record breaks

```lean
structure Rule (α : Type) where
  name : String
  holds : α → Prop
  [dec : DecidablePred holds]

def broken {α : Type} (rules : List (Rule α)) (x : α) : List String :=
  rules.filterMap fun r => if @decide _ (r.dec x) then none else some r.name
```

- A rule is a name and a `Prop` of records, with a way to decide it.
- `broken` goes through the rules in order and keeps the name of each one that does not hold of `x`.
- It is computable, so a program evaluates it on an example: the contract's check of its examples does so.
- `broken_eq_nil`: `broken rules x` is empty exactly when every rule of `rules` holds of `x`.

## `KLine.rules`: the k-line's three rules

```lean
abbrev KLine.finite (k : KLine) : Prop := ∀ x ∈ [k.open, k.high, k.low, k.close, k.volume], x.isFinite
abbrev KLine.range (k : KLine) : Prop := k.low ≤ k.open ∧ k.low ≤ k.close ∧ k.open ≤ k.high ∧ k.close ≤ k.high
abbrev KLine.volumeNotNegative (k : KLine) : Prop := 0 ≤ k.volume

def KLine.rules : List (Rule KLine) :=
  [⟨"finite", KLine.finite⟩, ⟨"range", KLine.range⟩, ⟨"volumeNotNegative", KLine.volumeNotNegative⟩]
```

| Rule | What it says | Breaks it, in the example |
|---|---|---|
| `finite` | each price and the volume is a finite number: not NaN, not ±∞ | k4, k5 |
| `range` | the open and the close are within the low and the high | k2, k5 |
| `volumeNotNegative` | the volume is 0 or more | k3 |

- Each rule reads one k-line's five values. None reads `index` or `date`.
- `range` does not say `low ≤ high` as a clause of its own. For doubles it follows from `range` alone (point 4).

## `KLine.Keeps`: does a k-line keep market's contract?

```lean
structure KLine.Keeps (k : KLine) : Prop where
  finite : k.finite
  range : k.range
  volumeNotNegative : k.volumeNotNegative
```

- One field for each rule, by the rule's name. The answer is yes when all three hold.
- `KLine.keeps_iff`: `broken KLine.rules k = []` exactly when `k.Keeps`. So the list of rules, which a program evaluates, and the structure, which a proof uses and the export shows, say the same.
- In the example: k1 and k6 keep it; k2 to k5 do not.

## `OngoingKLine`: a bar still going on

```lean
def OngoingKLine.kline (o : OngoingKLine) : KLine := ⟨o.index, o.date, o.open, o.high, o.low, o.close, o.volume⟩

abbrev OngoingKLine.asOfNotBeforeDate (o : OngoingKLine) : Prop := o.date ≤ o.asOf

def OngoingKLine.rules : List (Rule OngoingKLine) :=
  KLine.rules.map (fun r => @Rule.mk _ r.name (fun o => r.holds o.kline) (fun o => r.dec o.kline)) ++
    [⟨"asOfNotBeforeDate", OngoingKLine.asOfNotBeforeDate⟩]
```

- Its rules are the k-line's three, each read of `o.kline`, by the same names, then `asOfNotBeforeDate`: its values were not updated before its window began.
- `OngoingKLine.Keeps` has four fields, one for each rule; `OngoingKLine.keeps_iff` says it agrees with `broken OngoingKLine.rules`.
- In the example: o1 keeps it; o2 breaks `asOfNotBeforeDate`, its `asOf` before its `date`.
- No rule ties `asOf` to the window's end: the record has no period.

## Where it is used

- `lean/CleanStream.lean`: the vendor's `Bar` is a k-line without its `index` (`barOf`, `Bar.kline`); axiom S, a well-formed k-line stream (`Valid`), asks each k-line to keep market's rules; the clean data and the semi-clean series hold, of each window, a bar that keeps them.
- `lean/Acquisition.lean`: the semi-clean topic carries `KLine`, the clean topic `KLine` and the marks of its lines (`Acquisition.Published`), the raw topic acquisition's records (`CleanStream.Record`).
- `lean/Contract/Chanlun.lean`: a position is a k-line's place in its series, market's `KLine.index`.
- `OngoingKLine` is carried by no topic (`docs/designs/spec.md`, The data).

## What is proved about it

- `broken_eq_nil`: a record breaks none of a list of rules exactly when each of them holds of it.
- `KLine.keeps_iff` and `OngoingKLine.keeps_iff`: the computed rules and the test agree, for each record.
- Nothing else: the module defines records and their rules, and claims nothing of a series.

## Points for discussion

Each point gives what the definition does, the evidence, the reading, and what is left. A feature number is one of `docs/designs/research/stream.md`, Part 2.

### 1. The rules are of one record; the series' rules are elsewhere

- **What the definition does.** Each rule reads one record: `broken` takes one. That each `index` is its place, and that dates ascend, one k-line for each date, is axiom S (`CleanStream.Valid`), the platform's, not the contract's.
- **Who relies on it.** Chanlun's records name k-lines by their position, market's `KLine.index` (`lean/Contract/Chanlun.lean`, the module's comment). So a reader of chanlun's records relies on a property no contract states.
- **The reading.** It belongs where it is. A property of a series cannot be checked on one message; it is what a publisher of a series guarantees, as `SemiCleanOf.valid` does.
- **What is left.** The contract's `index` is "its place in its series", a series the contract does not define.

### 2. What the topics' records are

- **What the definition does.** `KLine` carries an `index`, its place in its series. The rules do not read it, so the same bar at two places is two k-lines. The semi-clean topic carries `KLine`; the clean topic `KLine` and the marks of its lines; the raw topic `Record`s, each a statement, a bar without an `index` and the time it was read, or a watermark. Neither a `Record` nor a mark is a record of market's contract: they are acquisition's own (`docs/designs/spec.md`, What it guarantees).
- **Left.** No topic carries the corrections or the refused bars: they are in the raw topic as statements.

### 3. An ongoing k-line's `index` before its window settles

- **What the definition does.** `OngoingKLine.index` is "the place it will take in its series when complete".
- **Why it cannot be promised.** On the semi-clean series, a window's place depends on the earlier windows still pending: each may still get its first word, or a new version that breaks market's rules. They settle no later than it does, as `due` rises with the date, but not before. With `p` of 1 minute and `d` of 15 minutes, about 16 windows are pending at once.
- **"Still going on" has two readings.** The window has not ended, or it has not settled. Under the semi-clean series, a window between its end and its due watermark is the second, not the first. No rule ties `asOf` to the window's end: the record has no period.
- **Open in the design.** Whether the chart shows a window before it settles (`docs/designs/acquisition.md`, What is left).
- **Left.** What `OngoingKLine.index` holds before its window settles, and which reading of "still going on" the record has.

### 4. Prices and the volume are `Float`

- **What the definition does.** Each price and the volume is a `Float`, a double. `finite` is there because a double can be NaN or ±∞. The module's comment says a price or a volume needs no more than 6 decimal places, and more is not refused: a price with more is carried as it is.
- **No law is at hand.** The core library states no law of `Float`'s order or of `isFinite`, which are defined through its model. The kernel does evaluate the model: the proof of `CleanStream.no_process_raw` shows that `b₀`, as a k-line, keeps market's rules by `decide`. So a law, the transitivity of `≤` say, would have to be proved from the model, and none is.
- **How a proof goes without one.** It takes a rule from a record the rule was given of, never from a law. A concrete k-line is shown to keep the rules by evaluation, `decide`.
- **`low ≤ high`.** For doubles it follows from `range` alone: a `≤` that holds has no NaN on either side, and `≤` is transitive on the rest, infinities included. `finite` plays no part.
- **A whole number of millionths instead.** A price as an integer count of millionths would have the laws of `Int`, and match the 6 places. What it costs:
  - A price with more than 6 places, carried as it is today, would have to be rounded or refused.
  - `finite` stays while the volume is a `Float`: `finite` and `volumeNotNegative` read it. The vendor's volume can be fractional (feature 10).
  - It changes the `.proto` and every implementation. It is a fundamental change, which goes to the other model first.

### 5. What no rule checks

- **What the definition does.** No rule reads the date, asks for a price above 0, or asks for a whole-number volume.
- **The date.** The record has no period and no clock, so no rule of it can check a date: k6, a unit error, keeps every rule. A check of the date against its window is acquisition's. It knows the period from the signature, but the signature's period is a string (`Acquisition.Signature.period`), while `due` takes the period as a number of milliseconds.
- **A price at or below 0.** A published cleaning procedure deletes zero prices, against "misrecording of prices (e.g. zero prices or misplaced decimal point)". The research lists a rule asking for a price above 0 as an option for the spec. It reads that rule as a series' rule, not market's, since it would refuse a series whose price can truly be 0 or below; that reading is the research's own inference, with no source (`docs/designs/research/acquisition.md`, 2.2, A bar's own rules). No source read shows whether a series the platform takes can have a price at or below 0.
- **The volume.** The vendor gives the volume with fractional shares (feature 10), so a whole-number rule would refuse true bars.
- **Left.** Tying the signature's period to the period `due` takes. Whether acquisition checks a date and a price at or below 0, and where.

### 6. The set of rules exists twice

- **What the definition does.** Each rule is stated once, as an `abbrev`: `KLine.finite`, `KLine.range`, `KLine.volumeNotNegative`, `OngoingKLine.asOfNotBeforeDate`. The list of rules, which `broken` reads, and `Keeps`, which proofs use and the export shows, both name it.
- **What exists twice.** The set of rules: once as the list, once as the fields of `Keeps`. `keeps_iff` proves the two sets are the same, so they cannot drift apart.
- **What is copied.** Only the doc comments: an `abbrev`'s and its `Keeps` field's say one sentence twice.
