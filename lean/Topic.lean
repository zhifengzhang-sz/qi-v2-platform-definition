import Kahn

/-!
# Topics

A topic is a named log: its name, and the type of its messages (`Topic`). What it holds is one log of
them, everything ever written to it, in order. How an implementation carries a topic (Kafka, say, a
topic of one partition, a message's position in it standing for its offset) is the implementation's.

What retention or compaction leave readable is a view of the log, not the log: no process gives that
view (`Kahn.compaction_not_process`). That a reader reads the whole log is assumed here, not proved:
it holds where nothing removes a message before the reader has read it. It is an assumption about
running, like the fair order of a network (`Kahn/Network.lean`).

Each topic of a working space the wiring makes is named from its series' signature and its kind
(`lean/Wiring.lean`); one writer writes its log, and any number of readers read it. Two writers into
one log would merge by arrival, which is not a process (`Kahn.no_arrival_merge`).
-/

/-- A topic: its name and the type of its messages. What it holds is one log of them. -/
structure Topic where
  /-- its name -/
  name : String
  /-- the type of its messages -/
  Msg : Type
