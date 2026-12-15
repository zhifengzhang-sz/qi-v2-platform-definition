# Acquisition, in words

This explains `lean/Acquisition.lean`, part by part; its design is `docs/designs/acquisition.md`, and what its topics hold is defined and proved in `lean/CleanStream.lean`, which this file builds on. The base is in `lean/Kahn/`; a topic is a named log (`lean/Topic.lean`). A working space has one acquisition; several working spaces may work side by side, one for each (`Workspaces`, `lean/Wiring.lean`).

## Preamble

```lean
import Kahn
import Contract.Market
import CleanStream

noncomputable section

open Kahn Market CleanStream
```

### `import Kahn`, `import Contract.Market`, `import CleanStream`
The file builds on the base (`lean/Kahn/`: logs, processes, networks), on market's contract (`lean/Contract/Market.lean`), whose `KLine` is the k-line of the semi-clean and the clean topics, and on the clean stream (`lean/CleanStream.lean`): acquisition's records, the semi-clean series, the clean data and its front part.

### `noncomputable section`
`noncomputable section` tells Lean not to turn the definitions after it into runnable programs. They are still checked and can be used in proofs; they just can't be run, for example with `#eval`. The section lasts until the matching `end` at the bottom of the file.

1. Why it's needed:
   - Lean normally compiles every definition into code. It can't do that for a definition that uses classical choice, which says "some value exists, take it" without giving a way to compute it.
   - The base uses classical choice in one place: the limit of a growing log (`Log.lim` in `lean/Kahn/Log.lean`). That definition says position $n$ of the limit holds the message some stage holds there, if any stage does.
   - For a log that never ends, "does some stage ever fill position $n$?" can't be answered in finite time, because every stage would have to be looked at. So the limit, and with it the domain of logs (`Domain (Log α)`), is noncomputable; the order itself is a statement, not a computation.
   - Every process on logs uses that domain, so every definition that mentions one inherits the mark. The file marks them all at once instead of one by one.
2. What it costs: nothing for our purpose. These files define and prove things. They aren't the components' code, which is written in each project.
3. The alternative: Paulin-Mohring's Coq version builds the limit constructively, with no choice, so it can be computed. We could do the same, but the definitions would get more complex, and we gain nothing unless we want to run the Lean.

### `open Kahn Market CleanStream`
The names of the base, of market's contract and of the clean stream can be written without their prefix: `Log` for `Kahn.Log`, `KLine` for `Market.KLine`, `Record` for `CleanStream.Record`.

## The three topics

```lean
inductive Acquisition.Kind where
  | raw
  | semiClean
  | clean

inductive Acquisition.Published where
  | kline (k : KLine)
  | line (T : Nat)

@[reducible] def Acquisition.Kind.Msg : Acquisition.Kind → Type
  | .raw => Record
  | .semiClean => KLine
  | .clean => Acquisition.Published
```

### `inductive Acquisition.Kind`
An `inductive` lists every form a value can take, and nothing else is one. A series has three topics: the raw topic, the vendor's records as read; the semi-clean topic, the raw topic's semi-clean series, the series to work on now; and the clean topic, a version of the clean data, confirmed. No kind carries the vendor's corrections or the refused bars.

### `inductive Acquisition.Published`
What the clean topic carries: a k-line, or the mark of a line, a date, which ends each publication. Of a version the offline part makes, its publications agreeing, the k-lines the topic holds before a mark are its publication's clean data on the windows before the mark's date (`Offline.Spec.published_clean`). Its readers need the line, and the k-lines do not tell it, not even of a version that holds k-lines (`Offline.Spec.klines_not_line`): the mark is to the clean topic what a watermark is to the raw topic. `klinesOf` gives the k-lines of a list of its messages, the marks left out, and `lineOf` its line, its last mark's, 0 before any.

### `def Acquisition.Kind.Msg`
The type of a kind's messages. The raw topic carries acquisition's records (`CleanStream.Record`): each a statement, the bar the vendor gave and when it was read, or a watermark, a time up to which acquisition has read the vendor with no gap. The semi-clean topic carries market's k-lines, and the clean topic k-lines and the marks of its lines (`Acquisition.Published`). `@[reducible]` lets Lean see through it, so that a log of `Kind.Msg .semiClean` is a log of `KLine` wherever one is needed.

### `structure Acquisition.Signature`
What a series' topics' names carry: its security, its market, its exchange, its source and its k-line's period, each a string. The exchange is held even where the ticker carries it. No process of acquisition's depends on it: the wiring holds it and names the topics from it (`Wiring.Naming`).

## The online part

```lean
structure Online where
  raw : Process (Log Record) (Log Record)
  semiClean : Process (Log Record) (Log KLine)

structure Online.Spec (p d : Nat) (a : Online) : Prop where
  raw : ∀ r, a.raw r = r
  semiClean : ∀ r, SemiCleanOf p d (a.raw r) (a.semiClean (a.raw r))
```

### `structure Online`
The online part is two processes. `raw` writes the raw topic from the records read; `semiClean` gives the semi-clean topic from the raw topic. Its input is the vendor's records with the watermarks already in it, each one true: that is a modelling choice, not a theorem. What the design asks of the raw topic's writer, the order received, a watermark only once everything up to it is read, and the history asked again, is held by that input, not by the spec.

### `structure Online.Spec`
For a period `p` and a settling delay `d`. `raw`: the raw topic is the records read, nothing refused, merged, changed or added. `semiClean`: the semi-clean topic is the raw topic's semi-clean series (`CleanStream.SemiCleanOf`): of each window, its settled word, the vendor's last word as of the first watermark due for it.

### What it gives
- `Online.settling` passes the records on and settles them (`settleP`); with a period above 0 it meets the spec (`Online.settling_spec`).
- The spec fixes the semi-clean topic, the period above 0: it is what the settling process gives (`Online.Spec.semiClean_eq`).
- It asks of the semi-clean topic too: a bar that keeps market's rules, said once its window had begun and then settled, is in it (`Online.Spec.semiClean_has`). An online part that gives nothing meets no spec (`Online.nothing_no_spec`).

## The offline part

```lean
structure Offline where
  clean : List Record → List KLine

structure Offline.Spec (a : Offline) : Prop where
  clean : ∀ l, CleanOf (Log.ofList (feedOf l)) (Log.ofList (a.clean l))

def Offline.topic (a : Offline) (T : Nat) (l : List Record) : List KLine := front T (a.clean l)

def Offline.publication (a : Offline) (T₀ T : Nat) (l : List Record) : List Published :=
  ((a.topic T l).drop (a.topic T₀ l).length).map Published.kline ++ [Published.line T]

structure Offline.Schedule where
  line : Nat → Nat
  snapshot : Nat → List Record

def Offline.published (a : Offline) (s : Offline.Schedule) : Nat → List Published
  | 0 => []
  | n + 1 => a.published s n ++ a.publication (s.prev n) (s.line n) (s.snapshot n)
```

### `structure Offline`
The offline part is a function of a snapshot of the raw record, a finite list of records taken as complete, and no process. It gives the snapshot's clean data as one series of k-lines. The design keeps it in the clean store, rows stamped with their snapshot, in the database; the Lean does not model the store.

### `structure Offline.Spec`
What it makes of a snapshot is the clean data of the snapshot's statements (`CleanStream.CleanOf`): of each window, the vendor's last word, read once its window had begun, if it keeps market's rules, each k-line at its place, the dates rising; a window whose last word breaks them has no k-line. `Offline.construction`, by `construct`, meets it (`Offline.construction_spec`), and the spec fixes it (`Offline.Spec.clean_eq`). Of a snapshot of one statement it asks that a bar that keeps market's rules, said once its window had begun, be in the clean data (`Offline.Spec.clean_has`), so an offline part that gives nothing meets no spec (`Offline.nothing_no_spec`, on the sample's bar). No process does what an offline part that meets its spec does (`Offline.Spec.not_process`, from `CleanStream.no_process_raw`): that is why acquisition has two parts.

### `def Offline.topic`
The front part of the snapshot's clean data at the line `T`, a date, what the clean topic's k-lines are after a publication at `T` of the snapshot (`Offline.Spec.published_klines`): the k-lines before the first one dated at or after `T`. The line is free here; that it is behind the snapshot, at the windows confirmed, is the design's.

### What it gives
- The front part is the clean data of the snapshot's statements on the windows before the line (`Offline.Spec.topic_clean`).
- While no window before the line has its last word changed, a later snapshot and a later line only add to it (`Offline.Spec.topic_grows`); a bar said again unchanged changes no last word (`CleanStream.lastWord_said_again`).
- It grows only if each k-line it holds is still the vendor's last word, and no window before one of them has gained a k-line (`Offline.Spec.topic_grows_only`). Where either fails, the clean topic cannot be added to: the design makes a new version of it.

### `def Offline.publication`, `structure Offline.Schedule`, `def Offline.published`
The clean topic is published in turn, one publication after another, how often being the design's. A publication at the line `T`, after one at `T₀`, of a snapshot, is the k-lines of the snapshot's front part at `T` after as many as its front part at `T₀` holds, then the mark of `T`. A schedule gives each publication's line and snapshot, in turn (`Schedule.prev` the line before, 0 before the first); its publications agree when each line is at or after the one before and each snapshot has the same last word as the one before on each window before the line before (`Schedule.Agrees`). What a schedule's first `n` publications put on the clean topic, one after another, is a version of it while they agree (`Offline.published`). The lines and the snapshots are free here: that a line is behind its snapshot, at the windows confirmed, is the design's.

### What the publications give
- Each publication adds to the version: it grows as a log does (`Offline.published_le`).
- After each publication the version's line is that publication's (`Offline.published_line`).
- Of an offline part that meets its spec, the publications agreeing, after each publication the version's k-lines are that publication's clean topic (`Offline.Spec.published_klines`), and so the clean data of its snapshot's statements on the windows before its line (`Offline.Spec.published_clean`).
- Of an offline part that meets its spec, the k-lines do not tell the line, not even of a version that holds k-lines: no function of a version's k-lines gives its line after each publication that leaves some (`Offline.Spec.klines_not_line`). The snapshot of one statement of the sample's bar, published at the line one after its date and at the line two after, holds the same k-lines, the window between with none (`front_all`: a front part holds the whole series when every k-line of it is dated before the line).

## Acquisition

```lean
structure Acquisition where
  online : Online
  offline : Offline

structure Acquisition.Spec (p d : Nat) (a : Acquisition) : Prop where
  online : a.online.Spec p d
  offline : a.offline.Spec
```

### `structure Acquisition`, `structure Acquisition.Spec`
Acquisition is its two parts, and its spec each part's. Some acquisition meets it, the period above 0 (`Acquisition.exists_spec`). The two parts of one that does agree: on a finite raw topic on time, the period above 0, the semi-clean topic is the offline part's clean data of the same records (`Acquisition.Spec.semiClean_eq_clean`); on any raw topic, the two hold the same bar of a window settled and not said again after (`Acquisition.Spec.bar_iff`).

## Acquisition in a working space

```lean
abbrev In := Log Record × Log Published
abbrev Out := ∀ κ : Kind, Log κ.Msg

def run (a : Acquisition) : Process In Out :=
  Process.pi fun κ => match κ with
    | .raw => a.online.raw ⊚ Process.fst
    | .semiClean => a.online.semiClean ⊚ a.online.raw ⊚ Process.fst
    | .clean => Process.snd
```

### `In`, `Out`, `run`
A working space is a network of processes, and the offline part is none: so a version of the clean topic enters the network as an input log, beside the vendor's records, and acquisition passes it on. `run` is acquisition as one process of the two: the raw topic and the semi-clean topic from the vendor's records, the clean topic the version given. Each topic is what `run` writes of its own input alone (`raw_topic`, `semiClean_topic`, `clean_topic`). Of an acquisition that meets its spec, the raw topic is the vendor's records (`Spec.run_raw`); the semi-clean topic, the period above 0, what the settling process gives of them (`Spec.run_semiClean`); the clean topic, given the version the offline part makes of publications that agree, after one of them, a modelling choice of the working space, that version, its k-lines the clean data of the publication's snapshot's statements before its line, and its line that publication's (`Spec.run_clean`); and on a finite raw topic on time, the period above 0, the semi-clean topic is the offline part's clean data of it, whatever the clean topic (`Spec.run_agree`).

### `end`
`end` closes the `noncomputable section` the file opened.
