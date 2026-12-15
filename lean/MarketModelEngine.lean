import Kahn
import Topic
import Contract.Market
import Contract.Chanlun

/-!
# The market model engine

Optional. It reads acquisition's semi-clean topic and clean topic, two series of market's `KLine`,
each with its own places, and publishes one topic of its own, of its results (`Result`), each one of
chanlun's records (`lean/Contract/Chanlun.lean`). What it builds from the two series is its own
design's (`docs/designs/acquisition.md`, The readers); that a result computed from one names places of
that one alone is the design's, not stated here (`docs/designs/spec.md`, The market model engine). It
is a worker, which gives its results, and a publisher, which writes them to its topic. The worker
reads the two topics' logs side by side, as a pair, and the publisher writes one log. How the worker
computes its results is the implementation's.
-/

noncomputable section

open Kahn

/-- A result of the engine, of which its topic's values are: one of chanlun's six records, which one said
by its case. It is the platform's message, made of the chanlun contract's records, not the
contract's. -/
inductive MarketModelEngine.Result where
  /-- 包含's merged bar -/
  | mergedBar (r : Chanlun.MergedBar)
  /-- a 分型 -/
  | fractal (r : Chanlun.Fractal)
  /-- a line, a 笔 -/
  | line (r : Chanlun.Line)
  /-- a 线段 -/
  | segment (r : Chanlun.Segment)
  /-- a 走势 -/
  | move (r : Chanlun.Move)
  /-- a 中枢 -/
  | consolidation (r : Chanlun.Consolidation)

/-- A result keeps its rules: its record keeps chanlun's contract. -/
def MarketModelEngine.Result.Keeps : MarketModelEngine.Result → Prop
  | .mergedBar r => r.Keeps
  | .fractal r => r.Keeps
  | .line r => r.Keeps
  | .segment r => r.Keeps
  | .move r => r.Keeps
  | .consolidation r => r.Keeps

/-- The market model engine. -/
structure MarketModelEngine where
  /-- the worker: reads the semi-clean topic and the clean topic, its two series, and gives its
  results -/
  worker : Process (Log Market.KLine × Log Market.KLine) (Log MarketModelEngine.Result)
  /-- the publisher: writes the worker's results to its own topic -/
  publisher : Process (Log MarketModelEngine.Result) (Log MarketModelEngine.Result)

end
