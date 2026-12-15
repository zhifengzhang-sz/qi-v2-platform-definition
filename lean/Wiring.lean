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

* acquisition, one in a working space, reads the vendor's records and a version of the clean topic,
  which its offline part gives from outside the network, and writes its three topics, one of each
  kind: raw, semi-clean, clean (`Acquisition.run`);
* warehousing reads acquisition's three topics and pushes them all into the database: a topic's
  table holds what the consumer pushes for it, each message with its place, in no order
  (`table_rows`), so that a snapshot of the raw record is read back from the raw topic's table
  (`raw_snapshot`);
* the market model engine, when the working space has one, reads the semi-clean topic and the clean
  topic and writes its own topic, its series' chanlun results;
* visualization reads the semi-clean topic, the clean topic and the engine's, and gives one log for
  each, of the type of its messages, from which the chart in the HTML page is drawn.

Each topic is named by the naming (`Naming`) from the series' signature and the topic's kind: so no
two topics of the working space have one name (`names_distinct`, a theorem). The raw topic carries
acquisition's records (`CleanStream.Record`), the vendor's statements and watermarks; the semi-clean
and the clean topics carry market's `KLine`, and the engine's topic its results
(`MarketModelEngine.Result`), each one of chanlun's records. What warehousing pushes for a topic, and
each of visualization's logs, are of the type of the topic's messages.

Of an acquisition that meets its spec, the raw topic is the vendor's records (`raw_topic_spec`), the
semi-clean topic, the period above 0, what the settling process gives of them
(`semiClean_topic_spec`), and a version of the clean topic its offline part makes of a snapshot at a
line holds the clean data of the snapshot's statements on the windows before the line
(`clean_topic_version`). That the clean input log is a version the offline part makes, of a snapshot read from the raw topic's table, is a modelling choice, not a theorem: the network does not give it, and `clean_topic_version` takes it as a hypothesis.

What leaves the system: warehousing's pushes and visualization's logs. The engine may be missing: a
working space without it has acquisition, warehousing and visualization alone, and then
visualization's logs are given from acquisition's topics alone (`chart_without_engine`).

Several working spaces side by side are each one a wiring makes, of one naming, no two of one
signature (`Workspaces`): so no two topics of any of them have one name (`Workspaces.topics_distinct`,
a theorem).
-/

noncomputable section

open Kahn

namespace Wiring

/-- The input logs: the vendor's records, and a version of the clean topic, which acquisition's
offline part gives from outside the network. -/
inductive Input where
  /-- the vendor's records, statements and watermarks -/
  | vendor
  /-- a version of the clean topic -/
  | clean

/-- The messages of each input log: acquisition's records, and market's k-lines. -/
@[reducible] def InputMsg : Input → Type
  | .vendor => CleanStream.Record
  | .clean => Market.KLine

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

/-- Warehousing reads acquisition's three topics. -/
def warehousingData (s : Acquisition.Signature) : Warehousing.Data where
  Topic := Acquisition.Kind
  topic := acqTopic N s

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
  /-- warehousing, on acquisition's three topics -/
  warehousing : Warehousing (warehousingData N signature)
  /-- the table of the database each of acquisition's topics is pushed into; several topics may go
  into one table -/
  table : Acquisition.Kind → String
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

/-- The logs that leave the system: warehousing's pushes, one for each of acquisition's topics, and
visualization's logs, one for the semi-clean topic, one for the clean topic and one for the
engine's. -/
def Output : Workspace.Component → Type
  | .warehousing => Acquisition.Kind
  | .visualization => Shown S.engine
  | .acquisition => Empty
  | .marketModelEngine => Empty

/-- The messages of each of them, of the type of the messages of the topic it is from. -/
def OutputMsg : (c : Workspace.Component) → S.Output c → Type
  | .warehousing, κ => κ.Msg
  | .visualization, .semiClean => Market.KLine
  | .visualization, .clean => Market.KLine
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
def seriesPart : Process AcqTopics (Log Market.KLine × Log Market.KLine) :=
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

/-- Warehousing's pushes, one log for each of acquisition's topics. -/
def pushes : Process AcqTopics (∀ o : S.Output .warehousing, Log (S.OutputMsg .warehousing o)) :=
  S.warehousing.run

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
  table := S.table
  acquisition := Process.pair S.acquisitions (nothing id)
  warehousing := Process.pair (nothing id) (S.pushes ⊚ S.acqPart)
  visualization :=
    Process.pair (nothing id) (S.visualizationOut ⊚ S.visualization.chart ⊚ S.visualizationIn)
  marketModelEngine := Process.pair (engineRun S.engine ⊚ S.acqPart) (nothing id)

/-- Acquisition's topics hold what acquisition writes from the inputs alone. -/
theorem acquisition_topics (i : Inputs) :
    S.workspace.topics i .acquisition = S.acquisitions i :=
  S.workspace.acquisition_topics i

/-- The raw topic holds what acquisition's online part writes of the vendor's records. -/
theorem raw_topic (i : Inputs) :
    S.workspace.topics i .acquisition .raw = S.acquisition.online.raw (i .vendor) := by
  rw [S.acquisition_topics i]
  rfl

/-- The semi-clean topic holds what the online part gives of its raw topic. -/
theorem semiClean_topic (i : Inputs) :
    S.workspace.topics i .acquisition .semiClean =
      S.acquisition.online.semiClean (S.acquisition.online.raw (i .vendor)) := by
  rw [S.acquisition_topics i]
  rfl

/-- The clean topic holds the version given, passed on. -/
theorem clean_topic (i : Inputs) : S.workspace.topics i .acquisition .clean = i .clean := by
  rw [S.acquisition_topics i]
  rfl

/-- Of an acquisition that meets its spec, the raw topic is the vendor's records. -/
theorem raw_topic_spec {p d : Nat} (h : S.acquisition.Spec p d) (i : Inputs) :
    S.workspace.topics i .acquisition .raw = i .vendor := by
  rw [S.raw_topic i]
  exact h.online.raw _

/-- Of an acquisition that meets its spec, the period above 0, the semi-clean topic is what the
settling process gives of the vendor's records. -/
theorem semiClean_topic_spec {p d : Nat} (hp : 0 < p) (h : S.acquisition.Spec p d) (i : Inputs) :
    S.workspace.topics i .acquisition .semiClean = CleanStream.settleP p d (i .vendor) := by
  rw [S.acquisition_topics i]
  exact h.run_semiClean hp _ _

/-- Of an acquisition that meets its spec, a version of the clean topic its offline part makes of a
snapshot at a line holds the clean data of the snapshot's statements on the windows before the
line. -/
theorem clean_topic_version {p d : Nat} (h : S.acquisition.Spec p d) (i : Inputs) {T : Nat}
    {l : List CleanStream.Record} (hc : i .clean = Log.ofList (S.acquisition.offline.topic T l)) :
    CleanStream.CleanOf (Log.ofList (CleanStream.before T (CleanStream.feedOf l)))
      (S.workspace.topics i .acquisition .clean) := by
  rw [S.clean_topic i, hc]
  exact h.offline.topic_clean T l

/-- The engine's topic holds what the engine writes from acquisition's topics: nothing without the
engine, and with it what its publisher writes of the results its worker gives from the semi-clean
topic and the clean topic. -/
theorem engine_topics (i : Inputs) :
    S.workspace.topics i .marketModelEngine = engineRun S.engine (S.acquisitions i) := by
  rw [← S.workspace.topics_eq i .marketModelEngine]
  show engineRun S.engine (S.workspace.topics i .acquisition) = _
  rw [S.acquisition_topics i]

/-- Warehousing pushes, for acquisition's topic of kind `κ`, the consumer of its schema on that
topic. -/
theorem warehousing_pushes (i : Inputs) (κ : Acquisition.Kind) :
    (S.workspace.system i).2 .warehousing κ = S.warehousing.consumer κ.Msg (S.acquisitions i κ) := by
  show S.warehousing.consumer _ (S.workspace.topics i .acquisition κ) = _
  rw [S.acquisition_topics i]
  rfl

/-- The table named `name` holds, of the rows from acquisition's topic of kind `κ` pushed into it,
exactly the messages the consumer pushes for that topic, each at its place, in no order. -/
theorem table_rows (i : Inputs) (name : String) (κ : Acquisition.Kind) (h : S.table κ = name)
    (n : Nat) (m : κ.Msg) :
    (S.workspace.tableRows name i).has ⟨⟨κ, h⟩, n, m⟩ ↔
      (S.warehousing.consumer κ.Msg (S.acquisitions i κ)).get n = some m := by
  rw [← S.warehousing_pushes i κ]
  exact Iff.rfl

/-- A snapshot of the raw record read from the raw topic's table, each record at its place, is a
beginning of what the consumer pushes for the raw topic. -/
theorem raw_snapshot (i : Inputs) (name : String) (h : S.table .raw = name)
    (l : List CleanStream.Record)
    (hl : ∀ n m, l[n]? = some m → (S.workspace.tableRows name i).has ⟨⟨.raw, h⟩, n, m⟩) :
    Log.ofList l ≤ S.warehousing.consumer CleanStream.Record (S.acquisitions i .raw) :=
  fun n m hm => (S.table_rows i name .raw h n m).mp (hl n m hm)

/-- Visualization's logs are what it gives from the semi-clean topic, the clean topic and the
engine's. -/
theorem visualization_chart (i : Inputs) :
    (S.workspace.system i).2 .visualization =
      S.visualizationOut (S.visualization.chart
        (S.acquisitions i .semiClean, S.acquisitions i .clean,
          engineRun S.engine (S.acquisitions i))) := by
  show S.visualizationOut (S.visualization.chart
      (S.workspace.topics i .acquisition .semiClean, S.workspace.topics i .acquisition .clean,
        S.workspace.topics i .marketModelEngine)) = _
  rw [S.acquisition_topics i, S.engine_topics i]

/-- Without the engine, visualization's logs are given from acquisition's topics alone: they are the
same whatever stands for the engine's topic, of which there is none. -/
theorem chart_without_engine (h : S.engine = none) (i : Inputs)
    (x : engineOut S.engine → Log MarketModelEngine.Result) :
    (S.workspace.system i).2 .visualization =
      S.visualizationOut (S.visualization.chart
        (S.acquisitions i .semiClean, S.acquisitions i .clean, x)) := by
  have empty : engineOut S.engine → False := by
    rw [h]
    exact fun t => nomatch t
  rw [S.visualization_chart i]
  congr 4
  funext t
  exact (empty t).elim

end Wiring

/-- Several working spaces side by side, each one a wiring makes, of the one naming `N`, one for each
acquisition. Each topic has one writer and each table of the database one working space: no two
topics of any of them have the same name (`Workspaces.topics_distinct`), and no table is written by
two of them. -/
structure Workspaces (N : Naming) (ι : Type) where
  /-- the wirings, each making one working space -/
  space : ι → Wiring N
  /-- no two working spaces of one signature -/
  signatures_distinct : ∀ i j : ι, (space i).signature = (space j).signature → i = j
  /-- no table is written by two working spaces: for working spaces `i` and `j`, a topic of kind `κ`
  of `i`'s acquisition and one of kind `κ'` of `j`'s, pushed into one table, `i` and `j` are one -/
  tables_distinct :
    ∀ (i j : ι) (κ κ' : Acquisition.Kind), (space i).table κ = (space j).table κ' → i = j

namespace Workspaces

variable {N : Naming} {ι : Type} (S : Workspaces N ι)

/-- No two topics, of one working space or of two, have the same name: the naming loses neither the
signature nor the kind, and no two working spaces have one signature. -/
theorem topics_distinct (i j : ι) (c c' : Workspace.Component) (t : (S.space i).Topic c)
    (t' : (S.space j).Topic c') (h : ((S.space i).topic c t).name = ((S.space j).topic c' t').name) :
    (⟨i, c, t⟩ : Σ i, Σ c, (S.space i).Topic c) = ⟨j, c', t'⟩ := by
  rw [Wiring.topic_name, Wiring.topic_name] at h
  obtain ⟨hs, hk⟩ := N.injective _ _ _ _ h
  obtain rfl := S.signatures_distinct i j hs
  rw [(S.space i).kindOf_inj c c' t t' hk]

/-- The working spaces as one process: each one's system, on its own input logs. -/
def system :
    Process (ι → Wiring.Inputs)
      (∀ i, (S.space i).workspace.Topics × (S.space i).workspace.Outputs) :=
  Process.pi fun i => (S.space i).workspace.system ⊚ Process.proj (κ := fun _ : ι => Wiring.Inputs) i

/-- What each working space gives depends on its own input logs alone. -/
theorem system_apply (x : ι → Wiring.Inputs) (i : ι) :
    S.system x i = (S.space i).workspace.system (x i) :=
  rfl

end Workspaces

end
