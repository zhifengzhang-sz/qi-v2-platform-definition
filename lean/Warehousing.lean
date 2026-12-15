import Kahn
import Topic

/-!
# Warehousing

The warehouse consumer takes the topic's schema, reads the topic and pushes into the database by the
schema: what it pushes for a topic of messages `V` is a log of `V`, the rows of the topic's schema,
each with its place in the log, so that the log can be read back from the table (`Workspace.tableRows`,
`lean/Workspace.lean`). Its spec (`Spec`) asks that the consumer push a topic's messages, in order:
then a snapshot read back from the raw topic's table is a beginning of the raw topic, the raw record
acquisition's offline part reads (`Wiring.raw_snapshot_topic`).
Cleaning is acquisition's, not warehousing's: the consumer is given by the schema alone.

The consumer reads one topic's log at a time. Reading several topics into one log, as their messages
arrive, would be a merge by arrival, which is not a process (`Kahn.no_arrival_merge`).
-/

noncomputable section

open Kahn

/-- The topics warehousing reads. -/
structure Warehousing.Data where
  /-- the topics warehousing reads -/
  Topic : Type
  /-- each one a topic -/
  topic : Topic → _root_.Topic

namespace Warehousing

variable (D : Data)

/-- The topics warehousing reads. -/
abbrev Topics := ∀ t : D.Topic, Log (D.topic t).Msg

/-- What warehousing pushes into the database: for each topic, one log of the topic's messages. -/
abbrev Pushes := ∀ t : D.Topic, Log (D.topic t).Msg

end Warehousing

/-- Warehousing. -/
structure Warehousing (D : Warehousing.Data) where
  /-- the warehouse consumer: one for each schema, the same for every topic of it; what it pushes for
  a topic of messages `V` is a log of `V` -/
  consumer : (V : Type) → Process (Log V) (Log V)

namespace Warehousing

variable {D : Data}

/-- Warehousing as one process: the consumer of each topic's schema, on the topic. -/
def run (w : Warehousing D) : Process (Topics D) (Pushes D) :=
  Process.pi fun t => w.consumer (D.topic t).Msg ⊚ Process.proj (κ := fun t => Log (D.topic t).Msg) t

/-- What `run` comes to: topic `t` goes through the consumer of `t`'s schema. -/
theorem run_apply (w : Warehousing D) (x : Topics D) (t : D.Topic) :
    w.run x t = w.consumer (D.topic t).Msg (x t) :=
  rfl

/-- Warehousing's spec. -/
structure Spec (w : Warehousing D) : Prop where
  /-- for every schema and every log of messages, what the consumer pushes is the log's messages, in
  order -/
  consumer : ∀ (V : Type) (s : Log V), w.consumer V s = s

/-- The warehousing whose consumer passes each log on. -/
def passing : Warehousing D := ⟨fun _ => Process.id⟩

/-- It meets the spec. -/
theorem passing_spec : (passing : Warehousing D).Spec :=
  ⟨fun _ _ => rfl⟩

/-- Of a warehousing that meets its spec, what it pushes for each topic is the topic's log. -/
theorem Spec.run_eq {w : Warehousing D} (h : w.Spec) (x : Topics D) (t : D.Topic) : w.run x t = x t :=
  h.consumer _ _

/-- A warehousing that pushes nothing meets no spec. -/
theorem nothing_no_spec : ¬ (⟨fun _ => Process.const Log.empty⟩ : Warehousing D).Spec := by
  intro h
  have h0 := congrArg (fun s => s.get 0) (h.consumer Unit (Log.ofList [()]))
  cases h0

end Warehousing

end
