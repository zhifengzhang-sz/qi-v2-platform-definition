import Kahn.Log

/-!
# Rows

A set of rows holds messages in no order: it says which rows are in it, and nothing of when each
came. A set is below another when the other holds every row it holds. The empty set is the least;
the limit of a growing set holds what any stage holds.

The rows of a log are its messages, each with its place (`Log.placedRows`). The rows of several logs together are the rows of each, each marked with the log
it is from (`Rows.ofPlacedLogs`). Both are processes. So several logs into one set of rows is a
process, where even two logs into one log, in the order their messages arrive, is not
(`Kahn.no_arrival_merge`): a set does not say which message came first.
-/

universe u v w

namespace Kahn

open Domain

/-- A set of rows of type `α`: `has a` says that the row `a` is in it. A row is in it or not: put
there twice, it is there once. -/
@[ext]
structure Rows (α : Type u) where
  has : α → Prop

namespace Rows

variable {α : Type u}

instance : Poset (Rows α) where
  le s t := ∀ a, s.has a → t.has a
  refl _ _ h := h
  trans h k a ha := k a (h a ha)
  antisymm h k := Rows.ext (funext fun a => propext ⟨h a, k a⟩)

instance : Domain (Rows α) where
  toPoset := inferInstance
  bot := ⟨fun _ => False⟩
  bot_le _ _ h := h.elim
  sup c := ⟨fun a => ∃ n, (c n).has a⟩
  le_sup c n a h := ⟨n, h⟩
  sup_le c x h a ha := by
    obtain ⟨n, hn⟩ := ha
    exact h n a hn

/-- The limit of a growing set holds a row once some stage holds it. -/
theorem has_sup (c : Chain (Rows α)) (a : α) : (sup c).has a ↔ ∃ n, (c n).has a :=
  Iff.rfl

variable {ι : Type w} {κ : ι → Type v}

/-- Several sets of rows as one: the rows of each, each marked with the set it is from. -/
def union : Process (∀ i, Rows (κ i)) (Rows (Σ i, κ i)) where
  fn s := ⟨fun r => (s r.1).has r.2⟩
  mono h r hr := h r.1 r.2 hr
  cont c r hr := by
    obtain ⟨n, hn⟩ := hr
    exact (has_sup _ _).mpr ⟨n, hn⟩

end Rows

/-- The rows of a log, each message with its place. -/
def Log.placedRows {α : Type u} : Process (Log α) (Rows (Nat × α)) where
  fn s := ⟨fun p => s.get p.1 = some p.2⟩
  mono h p hp := h p.1 p.2 hp
  cont c p hp := by
    obtain ⟨i, hi⟩ := (Log.get_sup c p.1 p.2).mp hp
    exact (Rows.has_sup _ _).mpr ⟨i, hi⟩

namespace Rows

variable {ι : Type w} {κ : ι → Type v}

/-- Several logs into one set of rows, each message with its place and marked with the log it is
from, in no order. -/
noncomputable def ofPlacedLogs : Process (∀ i, Log (κ i)) (Rows (Σ i, Nat × κ i)) :=
  union ⊚ Process.pi fun i => Log.placedRows ⊚ Process.proj (κ := fun i => Log (κ i)) i

end Rows

end Kahn
