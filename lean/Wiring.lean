import Kahn
import Topic
import CleanStream
import Contract.Market
import Acquisition
import Warehousing
import Visualization
import MarketModelEngine
import Workspace

/-!
# The wiring

The components as one working space, of one series, wired by the topics:

* acquisition, one in a working space, reads its records and a version of the clean topic,
  which its offline part gives from outside the network, and writes its three topics, one of each
  kind: raw, semi-clean, clean (`Acquisition.run`);
* warehousing reads the raw topic and pushes it into the database, each record with its place. It
  pushes no other topic. In the design the offline part reads a snapshot of the raw record from the
  table and keeps the clean data in a clean store: neither is modelled here;
* the market model engine, when the working space has one, reads the semi-clean topic and the clean
  topic and writes its own topic, its series' chanlun results;
* visualization reads the semi-clean topic, the clean topic and the engine's, and gives one log for
  each, of the type of its messages, from which the chart in the HTML page is drawn.

Each topic is named by the naming (`Naming`) from the series' signature and the topic's kind: so no
two topics of the working space have one name (`names_distinct`, a theorem). The raw topic carries
acquisition's records (`CleanStream.Record`), the vendor's statements and watermarks; the semi-clean
topic carries market's `KLine`, the clean topic k-lines and the marks of its lines
(`Acquisition.Published`), and the engine's topic its results (`MarketModelEngine.Result`), each one
of chanlun's records.

What leaves the system: warehousing's push and visualization's logs. The engine may be missing: a
working space without it has acquisition, warehousing and visualization alone. Several working spaces
side by side are each one a wiring makes, of one naming, no two of one signature (`Workspaces`).
-/

noncomputable section

open Kahn

namespace Wiring

/-- The input logs: acquisition's records, and a version of the clean topic, which acquisition's
offline part gives from outside the network. -/
inductive Input where
  /-- acquisition's records: the vendor's statements as read, and watermarks -/
  | vendor
  /-- a version of the clean topic -/
  | clean

/-- The messages of each input log: acquisition's records, and the clean topic's messages. -/
@[reducible] def InputMsg : Input → Type
  | .vendor => CleanStream.Record
  | .clean => Acquisition.Published

/-- The input logs. -/
abbrev Inputs := ∀ i : Input, Log (InputMsg i)

/-- A topic's kind: one of acquisition's three, or the engine's results. -/
inductive TopicKind where
  | acquisition (κ : Acquisition.Kind)
  | results

/-- The naming: one function of a series' signature and a topic's kind to the topic's name, losing
neither. -/
structure Naming where
  /-- the name of the topic of kind `k` of the series of signature `s` -/
  name : Acquisition.Signature → TopicKind → String
  /-- two pairs of one name are one pair -/
  injective : ∀ s s' k k', name s k = name s' k' → s = s' ∧ k = k'

variable (N : Naming)

/-- Acquisition's topic of kind `κ`, of the series of signature `s`. -/
abbrev acqTopic (s : Acquisition.Signature) (κ : Acquisition.Kind) : _root_.Topic :=
  ⟨N.name s (.acquisition κ), κ.Msg⟩

/-- The engine's topic, of the series of signature `s`: its results. -/
abbrev engineTopic (s : Acquisition.Signature) : _root_.Topic :=
  ⟨N.name s .results, MarketModelEngine.Result⟩

/-- Warehousing reads the raw topic alone. -/
def warehousingData (s : Acquisition.Signature) : Warehousing.Data where
  Topic := Unit
  topic _ := acqTopic N s .raw

/-- The engine's topics: one with the engine, none without it. -/
def engineOut : Option MarketModelEngine → Type
  | none => Empty
  | some _ => Unit

/-- There is at most one of the engine's topics. -/
theorem engineOut_eq : ∀ (o : Option MarketModelEngine) (t t' : engineOut o), t = t'
  | none, t, _ => nomatch t
  | some _, (), () => rfl

instance (o : Option MarketModelEngine) : Subsingleton (engineOut o) := ⟨engineOut_eq o⟩

/-- Visualization's logs: one for the semi-clean topic, one for the clean topic, and one for each of
the engine's topics. -/
inductive Shown (o : Option MarketModelEngine) where
  /-- the semi-clean topic's -/
  | semiClean
  /-- the clean topic's -/
  | clean
  /-- the engine's topic's -/
  | results (t : engineOut o)

/-- Nothing to write: a family over no index. -/
def nothing {α ι : Type} [Domain α] {κ : ι → Type} [∀ i, Domain (κ i)] (h : ι → Empty) :
    Process α (∀ i, κ i) :=
  Process.pi fun i => nomatch h i

end Wiring

open Wiring

/-- The components and how they connect, of the naming `N`. -/
structure Wiring (N : Naming) where
  /-- the signature of the working space's one series -/
  signature : Acquisition.Signature
  /-- the working space's one acquisition, its two parts -/
  acquisition : Acquisition
  /-- warehousing, on the raw topic -/
  warehousing : Warehousing (warehousingData N signature)
  /-- the table of the database the raw topic is pushed into -/
  table : String
  /-- the market model engine, if the working space has one -/
  engine : Option MarketModelEngine
  /-- visualization, on the semi-clean topic, the clean topic and the engine's -/
  visualization : Visualization (engineOut engine)

namespace Wiring

variable {N : Naming} (S : Wiring N)

/-- The topics each component writes: acquisition's three and the engine's; the others write none. -/
def Topic : Workspace.Component → Type
  | .acquisition => Acquisition.Kind
  | .marketModelEngine => engineOut S.engine
  | .warehousing => Empty
  | .visualization => Empty

/-- Each topic's kind. -/
def kindOf : (c : Workspace.Component) → S.Topic c → TopicKind
  | .acquisition, κ => .acquisition κ
  | .marketModelEngine, _ => .results
  | .warehousing, t => nomatch t
  | .visualization, t => nomatch t

/-- Each one a topic, named from the series' signature and its kind. -/
def topic : (c : Workspace.Component) → S.Topic c → _root_.Topic
  | .acquisition, κ => acqTopic N S.signature κ
  | .marketModelEngine, _ => engineTopic N S.signature
  | .warehousing, t => nomatch t
  | .visualization, t => nomatch t

/-- Each topic's name is the naming's, of the series' signature and the topic's kind. -/
theorem topic_name :
    ∀ (c : Workspace.Component) (t : S.Topic c), (S.topic c t).name = N.name S.signature (S.kindOf c t)
  | .acquisition, _ => rfl
  | .marketModelEngine, _ => rfl
  | .warehousing, t => nomatch t
  | .visualization, t => nomatch t

/-- A topic of the working space is known by its kind. -/
theorem kindOf_inj : ∀ (c c' : Workspace.Component) (t : S.Topic c) (t' : S.Topic c'),
    S.kindOf c t = S.kindOf c' t' → (⟨c, t⟩ : Σ c, S.Topic c) = ⟨c', t'⟩
  | .acquisition, .acquisition, _, _, h => by cases h; rfl
  | .acquisition, .marketModelEngine, _, _, h => nomatch h
  | .marketModelEngine, .acquisition, _, _, h => nomatch h
  | .marketModelEngine, .marketModelEngine, t, t', _ => by
      obtain rfl := engineOut_eq S.engine t t'
      rfl
  | .warehousing, _, t, _, _ => nomatch t
  | .visualization, _, t, _, _ => nomatch t
  | _, .warehousing, _, t', _ => nomatch t'
  | _, .visualization, _, t', _ => nomatch t'

/-- No two topics of the working space have the same name: the naming loses no kind. -/
theorem names_distinct (c c' : Workspace.Component) (t : S.Topic c) (t' : S.Topic c')
    (h : (S.topic c t).name = (S.topic c' t').name) : (⟨c, t⟩ : Σ c, S.Topic c) = ⟨c', t'⟩ := by
  rw [S.topic_name, S.topic_name] at h
  exact S.kindOf_inj c c' t t' (N.injective _ _ _ _ h).2

/-- The logs that leave the system: warehousing's push, of the raw topic, and
visualization's logs, one for the semi-clean topic, one for the clean topic and one for the
engine's. -/
def Output : Workspace.Component → Type
  | .warehousing => Unit
  | .visualization => Shown S.engine
  | .acquisition => Empty
  | .marketModelEngine => Empty

/-- The messages of each of them, of the type of the messages of the topic it is from. -/
def OutputMsg : (c : Workspace.Component) → S.Output c → Type
  | .warehousing, _ => CleanStream.Record
  | .visualization, .semiClean => Market.KLine
  | .visualization, .clean => Acquisition.Published
  | .visualization, .results _ => MarketModelEngine.Result
  | .acquisition, o => nomatch o
  | .marketModelEngine, o => nomatch o

/-- All the topics. -/
abbrev Topics := ∀ (c : Workspace.Component) (t : S.Topic c), Log (S.topic c t).Msg

/-- Acquisition's three topics. -/
abbrev AcqTopics := ∀ κ : Acquisition.Kind, Log κ.Msg

/-- The input logs, side by side, as acquisition reads them. -/
def feeds : Process Inputs Acquisition.In :=
  Process.pair (Process.proj (κ := fun i => Log (InputMsg i)) .vendor)
    (Process.proj (κ := fun i => Log (InputMsg i)) .clean)

/-- Acquisition: from the inputs to its three topics. -/
def acquisitions : Process Inputs AcqTopics :=
  S.acquisition.run ⊚ feeds

/-- Acquisition's topics, from all the topics. -/
def acqPart : Process S.Topics AcqTopics :=
  Process.proj (κ := fun c => ∀ t : S.Topic c, Log (S.topic c t).Msg) .acquisition

/-- The engine's topic, from all the topics: none without the engine. -/
def enginePart : Process S.Topics (engineOut S.engine → Log MarketModelEngine.Result) :=
  Process.proj (κ := fun c => ∀ t : S.Topic c, Log (S.topic c t).Msg) .marketModelEngine

/-- The semi-clean topic and the clean topic, side by side, from acquisition's topics. -/
def seriesPart : Process AcqTopics (Log Market.KLine × Log Acquisition.Published) :=
  Process.pair (Process.proj (κ := fun κ : Acquisition.Kind => Log κ.Msg) .semiClean)
    (Process.proj (κ := fun κ : Acquisition.Kind => Log κ.Msg) .clean)

/-- What the engine writes, from acquisition's topics: nothing without the engine, and with it what
its publisher writes of the results its worker gives from the semi-clean topic and the clean
topic. -/
def engineRun :
    (o : Option MarketModelEngine) →
      Process AcqTopics (engineOut o → Log MarketModelEngine.Result)
  | none => nothing id
  | some e => Process.pi fun _ => e.publisher ⊚ e.worker ⊚ seriesPart

/-- What visualization reads: the semi-clean topic, the clean topic, and the engine's topic. -/
def visualizationIn : Process S.Topics (Visualization.In (engineOut S.engine)) :=
  Process.pair (Process.fst ⊚ seriesPart ⊚ S.acqPart)
    (Process.pair (Process.snd ⊚ seriesPart ⊚ S.acqPart) S.enginePart)

/-- Visualization's logs, one for each topic it reads, as logs that leave the system. -/
def visualizationOut :
    Process (Visualization.Out (engineOut S.engine))
      (∀ o : S.Output .visualization, Log (S.OutputMsg .visualization o)) :=
  Process.pi fun
    | .semiClean => Process.fst
    | .clean => Process.fst ⊚ Process.snd
    | .results t =>
      Process.proj (κ := fun _ : engineOut S.engine => Log MarketModelEngine.Result) t ⊚
        Process.snd ⊚ Process.snd

/-- Warehousing's push, from the raw topic. -/
def pushes : Process AcqTopics (∀ o : S.Output .warehousing, Log (S.OutputMsg .warehousing o)) :=
  S.warehousing.run ⊚ Process.pi fun _ => Process.proj (κ := fun κ : Acquisition.Kind => Log κ.Msg) .raw

/-- The working space the wiring makes. Acquisition reads the inputs; warehousing, the engine and
visualization read the topics. -/
def workspace : Workspace where
  Input := Input
  InputMsg := InputMsg
  Topic := S.Topic
  topic := S.topic
  names_distinct := S.names_distinct
  Output := S.Output
  OutputMsg := S.OutputMsg
  table _ := S.table
  acquisition := Process.pair S.acquisitions (nothing id)
  warehousing := Process.pair (nothing id) (S.pushes ⊚ S.acqPart)
  visualization :=
    Process.pair (nothing id) (S.visualizationOut ⊚ S.visualization.chart ⊚ S.visualizationIn)
  marketModelEngine := Process.pair (engineRun S.engine ⊚ S.acqPart) (nothing id)

end Wiring

/-- Several working spaces side by side, each one a wiring makes, of the one naming `N`, one for each
acquisition: no two of them have one signature, and no table of the database is written by two of
them. -/
structure Workspaces (N : Naming) (ι : Type) where
  /-- the wirings, each making one working space -/
  space : ι → Wiring N
  /-- no two working spaces of one signature -/
  signatures_distinct : ∀ i j : ι, (space i).signature = (space j).signature → i = j
  /-- no table is written by two working spaces: for working spaces `i` and `j` whose raw topics are
  pushed into one table, `i` and `j` are one -/
  tables_distinct : ∀ i j : ι, (space i).table = (space j).table → i = j

namespace Workspaces

variable {N : Naming} {ι : Type} (S : Workspaces N ι)

/-- The working spaces as one process: each one's system, on its own input logs. -/
def system :
    Process (ι → Wiring.Inputs)
      (∀ i, (S.space i).workspace.Topics × (S.space i).workspace.Outputs) :=
  Process.pi fun i => (S.space i).workspace.system ⊚ Process.proj (κ := fun _ : ι => Wiring.Inputs) i

end Workspaces

end
