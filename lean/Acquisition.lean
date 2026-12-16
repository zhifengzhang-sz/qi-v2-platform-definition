import Kahn
import Contract.Market
import CleanStream

/-!
# Acquisition

Acquisition gives a working space its series from the vendor, on three topics: the raw topic, the
semi-clean topic and the clean topic (`Kind`), each named from the series' signature (`Signature`,
`lean/Wiring.lean`). Its design is `docs/designs/acquisition.md`.

It has two parts (`Acquisition`). The online part is two processes: one writes the raw topic, the
other gives the semi-clean topic from it (`Online`). Its input is the raw topic's records, the
vendor's statements as read and the watermarks acquisition writes as it reads: that the input holds
the watermarks already, each one true, is a modelling choice, not a theorem. The offline part is a
function of a snapshot of the raw record: it makes the snapshot's clean data (`Offline`). The clean
data is made offline because no process gives it (`CleanStream.no_process_raw`). How the offline part
cleans is not yet defined: its spec asks for the snapshot's clean data as `CleanStream.CleanOf`
states it.

The clean topic carries k-lines and the marks of lines (`Published`): a line is a date, up to which,
as the design has it, the clean data published so far goes. The Lean puts no condition on what a
version of the clean topic holds, nor ties it to the offline part's clean data: that is the design's
(`docs/designs/acquisition.md`).

In a working space, a network of processes, the online part's processes are acquisition's, and a
version of the clean topic enters the network as an input log, which acquisition passes on (`run`):
the offline part gives it from outside the network, a modelling choice.
-/

noncomputable section

open Kahn Market CleanStream

/-- The three topics of acquisition's series. -/
inductive Acquisition.Kind where
  /-- acquisition's records: the vendor's statements as read, and watermarks -/
  | raw
  /-- the raw topic's semi-clean series -/
  | semiClean
  /-- a version of the clean topic: k-lines and the marks of lines -/
  | clean

/-- What the clean topic carries: k-lines, and the marks of lines, each a date. -/
inductive Acquisition.Published where
  /-- a k-line -/
  | kline (k : KLine)
  /-- the mark of a line -/
  | line (T : Nat)

/-- The messages of a kind's topic: acquisition's records on the raw topic, market's k-lines on the
semi-clean topic, and k-lines and the marks of lines on the clean topic. -/
@[reducible] def Acquisition.Kind.Msg : Acquisition.Kind → Type
  | .raw => Record
  | .semiClean => KLine
  | .clean => Acquisition.Published

/-- A series' signature: what its topics' names carry. The exchange is held even where the ticker
carries it. -/
structure Acquisition.Signature where
  /-- the security: its ticker -/
  security : String
  /-- the market: a symbol -/
  market : String
  /-- the exchange: a symbol -/
  exchange : String
  /-- the source: an id (Massive, say, is a source) -/
  source : String
  /-- the k-line's period (1-minute or daily bars, say) -/
  period : String

namespace Acquisition

/-- Acquisition's online part: two processes. Its input is the raw topic's records, the vendor's
statements as read and acquisition's watermarks: a modelling choice, not a theorem. -/
structure Online where
  /-- the raw topic, from the records -/
  raw : Process (Log Record) (Log Record)
  /-- the semi-clean topic, from the raw topic -/
  semiClean : Process (Log Record) (Log KLine)

/-- The online part's spec, for a period `p` and a settling delay `d`. -/
structure Online.Spec (p d : Nat) (a : Online) : Prop where
  /-- the raw topic is the records: nothing refused, merged, changed or added -/
  raw : ∀ r, a.raw r = r
  /-- the semi-clean topic is the raw topic's semi-clean series -/
  semiClean : ∀ r, SemiCleanOf p d (a.raw r) (a.semiClean (a.raw r))

/-- Acquisition's offline part: a function of a snapshot of the raw record. -/
structure Offline where
  /-- the clean data of a snapshot of the raw record, one series of k-lines -/
  clean : List Record → List KLine

/-- The offline part's spec. -/
structure Offline.Spec (a : Offline) : Prop where
  /-- what it makes of a snapshot is the clean data of the snapshot's statements -/
  clean : ∀ l, CleanOf (Log.ofList (feedOf l)) (Log.ofList (a.clean l))

end Acquisition

open Acquisition

/-- Acquisition: its online part and its offline part. -/
structure Acquisition where
  /-- the online part, its processes -/
  online : Online
  /-- the offline part, a function of a snapshot -/
  offline : Offline

/-- Acquisition's spec, for a period `p` and a settling delay `d`: each part's. -/
structure Acquisition.Spec (p d : Nat) (a : Acquisition) : Prop where
  /-- the online part meets its spec -/
  online : a.online.Spec p d
  /-- the offline part meets its spec -/
  offline : a.offline.Spec

namespace Acquisition

/-- What acquisition reads in a working space: its records, and a version of the clean
topic, which the offline part gives from outside the network. -/
abbrev In := Log Record × Log Published

/-- What acquisition writes: each kind's topic. -/
abbrev Out := ∀ κ : Kind, Log κ.Msg

/-- Acquisition in a working space, as one process: the online part's two processes on the vendor's
records, and the version of the clean topic passed on. -/
def run (a : Acquisition) : Process In Out :=
  Process.pi fun κ => match κ with
    | .raw => a.online.raw ⊚ Process.fst
    | .semiClean => a.online.semiClean ⊚ a.online.raw ⊚ Process.fst
    | .clean => Process.snd

end Acquisition

end
