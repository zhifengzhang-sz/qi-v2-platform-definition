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

@[reducible] def Acquisition.Kind.Msg : Acquisition.Kind → Type
  | .raw => Record
  | .semiClean => KLine
  | .clean => KLine
```

### `inductive Acquisition.Kind`
An `inductive` lists every form a value can take, and nothing else is one. A series has three topics: the raw topic, the vendor's records as read; the semi-clean topic, the raw topic's semi-clean series, the series to work on now; and the clean topic, a version of the clean data, confirmed. No kind carries the vendor's corrections or the refused bars.

### `def Acquisition.Kind.Msg`
The type of a kind's messages. The raw topic carries acquisition's records (`CleanStream.Record`): each a statement, the bar the vendor gave and when it was read, or a watermark, a time up to which acquisition has read the vendor with no gap. The semi-clean and the clean topics carry market's k-lines. `@[reducible]` lets Lean see through it, so that a log of `Kind.Msg .clean` is a log of `KLine` wherever one is needed.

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
```

### `structure Offline`
The offline part is a function of a snapshot of the raw record, a finite list of records taken as complete, and no process. It gives the snapshot's clean data as one series of k-lines. The design keeps it in the clean store, rows stamped with their snapshot, in the database; the Lean does not model the store.

### `structure Offline.Spec`
What it makes of a snapshot is the clean data of the snapshot's statements (`CleanStream.CleanOf`): of each window, the vendor's last word, read once its window had begun, if it keeps market's rules, each k-line at its place, the dates rising; a window whose last word breaks them has no k-line. `Offline.construction`, by `construct`, meets it (`Offline.construction_spec`), and the spec fixes it (`Offline.Spec.clean_eq`). Of a snapshot of one statement it asks that a bar that keeps market's rules, said once its window had begun, be in the clean data (`Offline.Spec.clean_has`), so an offline part that gives nothing meets no spec (`Offline.nothing_no_spec`, on the sample's bar). No process does what an offline part that meets its spec does (`Offline.Spec.not_process`, from `CleanStream.no_process_raw`): that is why acquisition has two parts.

### `def Offline.topic`
The clean topic at the line `T`, a date: the front part of the snapshot's clean data, the k-lines before the first one dated at or after `T`. The line is free here; that it is behind the snapshot, at the windows confirmed, is the design's.

### What it gives
- The clean topic holds the clean data of the snapshot's statements on the windows before the line (`Offline.Spec.topic_clean`).
- While no window before the line has its last word changed, a later snapshot and a later line only add to it (`Offline.Spec.topic_grows`); a bar said again unchanged changes no last word (`CleanStream.lastWord_said_again`).
- It grows only if each k-line it holds is still the vendor's last word, and no window before one of them has gained a k-line (`Offline.Spec.topic_grows_only`). Where either fails, the topic cannot be added to: the design makes a new version of it.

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
abbrev In := Log Record × Log KLine
abbrev Out := ∀ κ : Kind, Log κ.Msg

def run (a : Acquisition) : Process In Out :=
  Process.pi fun κ => match κ with
    | .raw => a.online.raw ⊚ Process.fst
    | .semiClean => a.online.semiClean ⊚ a.online.raw ⊚ Process.fst
    | .clean => feed ⊚ Process.snd
```

### `In`, `Out`, `run`
A working space is a network of processes, and the offline part is none: so a version of the clean topic enters the network as an input log, beside the vendor's records, and acquisition passes it on (`CleanStream.feed`, the process that passes its input on). `run` is acquisition as one process of the two: the raw topic and the semi-clean topic from the vendor's records, the clean topic the version given. Each topic is what `run` writes of its own input alone (`raw_topic`, `semiClean_topic`, `clean_topic`). Of an acquisition that meets its spec, the raw topic is the vendor's records (`Spec.run_raw`); the semi-clean topic, the period above 0, what the settling process gives of them (`Spec.run_semiClean`); the clean topic, given the version the offline part makes of a snapshot at a line, a modelling choice of the working space, the clean data of the snapshot's statements before the line (`Spec.run_clean`); and given the offline part's clean data of a finite raw topic on time, the semi-clean and the clean topics are one (`Spec.run_agree`).

### `end`
`end` closes the `noncomputable section` the file opened.
