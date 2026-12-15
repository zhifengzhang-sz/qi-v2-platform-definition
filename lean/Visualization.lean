import Kahn
import Topic
import Contract.Market
import Acquisition
import MarketModelEngine

/-!
# Visualization

A pure consumer: it reads acquisition's semi-clean topic, of market's `KLine`, its clean topic, of
k-lines and the marks of its lines (`Acquisition.Published`), and, when the market model engine is
there, the engine's topic, of its results (`MarketModelEngine.Result`). It writes no topic: it
displays the chart in the HTML page. Its output, which leaves the system, is one log for each topic
it reads, of the type of that topic's messages; the chart on the page at any moment is drawn from
what its logs hold so far, how being the page's.

The engine's topics it reads are those of `Model`, of which there is at most one (`Subsingleton`): one
in a working space with the engine, none without it. Putting the messages of two topics into one log
as they arrive would be a merge by arrival, which is not a process (`Kahn.no_arrival_merge`): it gives
a log for each topic it reads.
-/

noncomputable section

open Kahn

namespace Visualization

variable (Model : Type)

/-- What visualization reads: the semi-clean topic, the clean topic, and each of the engine's
topics. -/
abbrev In := Log Market.KLine × Log Acquisition.Published × (Model → Log MarketModelEngine.Result)

/-- What visualization gives: one log for each topic it reads, of the type of that topic's messages:
k-lines for the semi-clean topic, k-lines and marks for the clean topic, results for each of the
engine's. -/
abbrev Out := Log Market.KLine × Log Acquisition.Published × (Model → Log MarketModelEngine.Result)

end Visualization

/-- Visualization, reading the engine's topic of `Model`, if there is one. -/
structure Visualization (Model : Type) [Subsingleton Model] where
  /-- from the topics it reads to its logs, one for each of them -/
  chart : Process (Visualization.In Model) (Visualization.Out Model)

end
