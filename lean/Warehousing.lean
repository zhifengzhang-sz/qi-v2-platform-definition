import Kahn
import Topic

/-!
# Warehousing

The warehouse consumer takes the topic's schema, reads the topic and pushes into the database by the
schema: what it pushes for a topic of messages `V` is a log of `V`, the rows of the topic's schema,
each with its place in the log, so that the log can be read back from the table (`Workspace.tableRows`,
`lean/Workspace.lean`). A snapshot read back so from the raw topic's table is a beginning of what was
pushed for it (`Wiring.raw_snapshot`): with a consumer that pushes a topic's messages in order, which
`docs/designs/spec.md` asks and this file does not yet state, a beginning of the raw topic, the raw
record acquisition's offline part reads.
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

end Warehousing

end
