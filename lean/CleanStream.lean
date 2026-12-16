import Kahn.Log
import Contract.Market

/-!
# The k-line stream, the vendor's feed, its clean data and its semi-clean series

A well-formed k-line stream is a log of market's k-lines, each holding its place as its `index`,
their dates rising, each keeping market's rules (`Valid`).

The vendor's feed is what the vendor says, as it is read: each statement one bar of one window, with
the time it was read (`Statement`, `Feed`). A statement read before its window began is no word of the
vendor's (`Statement.begun`). The vendor's last word on a window is the last statement of it read once
the window had begun (`LastWord`). A clean data of a feed is a well-formed k-line stream holding, of
each window whose last word keeps market's rules, that last word, and nothing else (`CleanOf`).

The raw topic is the log of acquisition's records: the vendor's statements as read, and watermarks
(`Record`). No process gives the clean data of every finite raw topic (`no_process_raw`). So the clean
data is made offline, from a snapshot of the raw record (`lean/Acquisition.lean`). What the online
part's spec asks for is a semi-clean series of the raw topic: of each window, the vendor's last word
as of the first watermark due for it (`SettledWord`, `SemiCleanOf`).
-/

namespace CleanStream

open Kahn Market

/-! ## The well-formed k-line stream -/

/-- A well-formed k-line stream, axiom S of `docs/designs/acquisition.md`: each k-line holds its place
in the stream as its `index`, a later k-line has a later date, and each k-line keeps market's rules.
It says nothing of where its k-lines come from: the clean data is one (`CleanOf`), the semi-clean
series another (`SemiCleanOf`). -/
structure Valid (c : Log KLine) : Prop where
  /-- each k-line's `index` is its place in the stream -/
  index : ∀ n k, c.get n = some k → k.index = n
  /-- a later k-line has a later date -/
  ascending : ∀ m n k k', m < n → c.get m = some k → c.get n = some k' → k.date < k'.date
  /-- each k-line keeps market's rules -/
  keeps : ∀ n k, c.get n = some k → k.Keeps

/-! ## The vendor's feed -/

/-- A bar as the vendor gives it: its window's start and its values. As the research reads the
vendor's documentation, a bar carries no place in a series, no version and no mark that it is final
(`docs/designs/research/stream.md`, Part 2). -/
structure Bar where
  /-- its window's start: milliseconds since 1970-01-01 00:00:00 UTC -/
  date : Nat
  /-- its open: a price -/
  «open» : Float
  /-- its high: a price -/
  high : Float
  /-- its low: a price -/
  low : Float
  /-- its close: a price -/
  close : Float
  /-- its volume -/
  volume : Float

/-- The bar as market's k-line at place `i`. -/
def Bar.kline (b : Bar) (i : Nat) : KLine :=
  ⟨i, b.date, b.open, b.high, b.low, b.close, b.volume⟩

/-- A k-line's bar: its date and its values, without its place. -/
def barOf (k : KLine) : Bar :=
  ⟨k.date, k.open, k.high, k.low, k.close, k.volume⟩

/-- One statement of the vendor, as it is read: one bar, and when it was read. -/
structure Statement where
  /-- the bar the vendor gave -/
  bar : Bar
  /-- when it was read: milliseconds since 1970-01-01 00:00:00 UTC -/
  readAt : Nat

/-- The vendor's feed: its statements, in the order they are read. That every log of statements is a
feed acquisition can read is a modelling choice, not a theorem: the vendor marks no bar final
(`docs/designs/research/stream.md`, Part 2), and states no bound on when a bar can change after the
stream has done with it. The stream re-sends a bar for 15 minutes from the minute it covers
(feature 1), or from the second for a per-second bar; after that, the history drops a cancelled trade
some days after the session, the vendor giving no exact number of days, and a published daily file
can be replaced, no limit on how late being stated (features 6 and 7). Those changes reach a feed
when the history, or the daily file, is read again. -/
abbrev Feed := Log Statement

/-- A statement read once its window had begun. One read before is no word of the vendor's: it is the
reading's error, a time in the wrong unit say (`docs/designs/research/stream.md`, feature 9). -/
def Statement.begun (st : Statement) : Bool := decide (st.bar.date ≤ st.readAt)

/-- `b` is the vendor's last word on its window in the feed `s`: a statement of `s` read once its
window had begun gives `b`, and no later statement of `s` so read is of `b`'s window. -/
def LastWord (s : Feed) (b : Bar) : Prop :=
  ∃ n st, s.get n = some st ∧ st.begun = true ∧ st.bar = b ∧
    ∀ m st', n < m → s.get m = some st' → st'.begun = true → st'.bar.date ≠ b.date

/-! ## The clean data of a feed -/

/-- A clean data of the feed `s`: a well-formed k-line stream each of whose k-lines is the vendor's
last word on its window in `s`, holding each last word that keeps market's rules. -/
structure CleanOf (s : Feed) (c : Log KLine) : Prop where
  /-- it is a well-formed k-line stream -/
  valid : Valid c
  /-- each of its k-lines is the vendor's last word on its window -/
  last : ∀ n k, c.get n = some k → LastWord s (barOf k)
  /-- each last word that keeps market's rules is one of its k-lines -/
  complete : ∀ b, LastWord s b → (b.kline 0).Keeps → ∃ n k, c.get n = some k ∧ barOf k = b

/-- The feed of the one statement `⟨b, t⟩`. -/
def one (b : Bar) (t : Nat) : Feed := Log.ofList [⟨b, t⟩]

/-- The last word of the feed of one statement, read once its window had begun, is its bar. -/
theorem lastWord_one (b : Bar) (t : Nat) (hb : (⟨b, t⟩ : Statement).begun = true) :
    LastWord (one b t) b :=
  ⟨0, _, rfl, hb, rfl, fun m st' hm h _ => by
    match m, h with
    | _ + 1, h => cases h⟩

/-- The last word after one more statement: that statement's bar, if it was read once its window had
begun; or an earlier last word, of another window if that statement was so read. -/
theorem lastWord_snoc_iff (F : List Statement) (st : Statement) (b : Bar) :
    LastWord (Log.ofList (F ++ [st])) b ↔
      (st.begun = true ∧ st.bar = b) ∨
        (LastWord (Log.ofList F) b ∧ (st.begun = true → st.bar.date ≠ b.date)) := by
  have gF : ∀ m, m < F.length → (Log.ofList (F ++ [st])).get m = (Log.ofList F).get m :=
    fun m hm => List.getElem?_append_left hm
  have gst : (Log.ofList (F ++ [st])).get F.length = some st := List.getElem?_concat_length
  have gpast : ∀ m, F.length < m → (Log.ofList (F ++ [st])).get m = none := fun m hm =>
    List.getElem?_eq_none_iff.mpr (by simp; omega)
  have gF' : ∀ m x, (Log.ofList F).get m = some x → m < F.length := fun m x h =>
    (List.getElem?_eq_some_iff.mp h).1
  constructor
  · rintro ⟨n, st₀, hn, hb, rfl, hl⟩
    rcases Nat.lt_trichotomy n F.length with hlt | heq | hgt
    · refine Or.inr ⟨⟨n, st₀, by rw [← gF n hlt]; exact hn, hb, rfl, fun m st' hm h hb' => ?_⟩,
        fun hb' => hl F.length st hlt gst hb'⟩
      exact hl m st' hm (by rw [gF m (gF' m st' h)]; exact h) hb'
    · subst heq; rw [gst] at hn; cases hn; exact Or.inl ⟨hb, rfl⟩
    · rw [gpast n hgt] at hn; cases hn
  · rintro (⟨hb, rfl⟩ | ⟨⟨n, st₀, hn, hb, rfl, hl⟩, hst⟩)
    · refine ⟨F.length, st, gst, hb, rfl, fun m st' hm h _ => ?_⟩
      rw [gpast m hm] at h; cases h
    · have hnl := gF' n st₀ hn
      refine ⟨n, st₀, by rw [gF n hnl]; exact hn, hb, rfl, fun m st' hm h hb' => ?_⟩
      rcases Nat.lt_trichotomy m F.length with hml | hme | hmg
      · rw [gF m hml] at h; exact hl m st' hm h hb'
      · subst hme; rw [gst] at h; cases h; exact hst hb'
      · rw [gpast m hmg] at h; cases h

/-- Every bar has a different bar of the same window. -/
theorem exists_other (b : Bar) : ∃ b' : Bar, b'.date = b.date ∧ b' ≠ b := by
  by_cases h0 : b.volume = 0
  · refine ⟨{ b with volume := 1 }, rfl, fun h => ?_⟩
    have hv : (1 : Float) = b.volume := congrArg Bar.volume h
    rw [h0] at hv
    have h1 : (0 : Float) < 1 := by decide
    rw [hv] at h1
    exact absurd h1 (by decide)
  · exact ⟨{ b with volume := 0 }, rfl, fun h => h0 (congrArg Bar.volume h).symm⟩

/-! ## The raw topic -/

/-- A record of the raw topic: a statement of the vendor, as read, or a watermark. -/
inductive Record where
  /-- a statement of the vendor, as read -/
  | said (st : Statement)
  /-- a watermark: a time up to which acquisition has read the vendor with no gap. That it is so is
  acquisition's to make true: the Lean takes each watermark as written, a modelling choice. -/
  | mark (t : Nat)

/-- The vendor's statements among the records, in order. -/
def feedOf (l : List Record) : List Statement :=
  l.filterMap fun r => match r with
    | .said st => some st
    | .mark _ => none

/-- The statements of the records after one more statement. -/
theorem feedOf_said (l : List Record) (st : Statement) : feedOf (l ++ [.said st]) = feedOf l ++ [st] := by
  simp [feedOf, List.filterMap_append]

/-- On the raw topic, a process each of whose k-lines is always the vendor's last word on its
window gives nothing on any finite raw topic. -/
theorem final_gives_nothing_raw (P : Process (Log Record) (Log KLine))
    (hP : ∀ l n k, (P (Log.ofList l)).get n = some k → LastWord (Log.ofList (feedOf l)) (barOf k))
    (l : List Record) (n : Nat) : (P (Log.ofList l)).get n = none := by
  cases hk : (P (Log.ofList l)).get n with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨b', hd, hne⟩ := exists_other (barOf k)
    have hk' := P.mono (Log.ofList_le_append l [Record.said ⟨b', b'.date⟩]) n k hk
    have hlw := hP _ n k hk'
    rw [feedOf_said, lastWord_snoc_iff] at hlw
    have hb : (⟨b', b'.date⟩ : Statement).begun = true := by simp [Statement.begun]
    rcases hlw with ⟨_, h⟩ | ⟨_, h⟩
    · exact hne h
    · exact h hb hd

/-- 2026-09-10 13:30:00 UTC, in milliseconds: a time for `b₀`. -/
def t₀ : Nat := 1789047000000

/-- A bar, for `no_process_raw`'s proof. -/
def b₀ : Bar := ⟨t₀, 100.00, 100.50, 99.80, 100.20, 12000⟩

/-- No process gives the clean data of every finite raw topic: it would give only last words, so
nothing (`final_gives_nothing_raw`), and the raw topic of one statement has a last word to give. -/
theorem no_process_raw (P : Process (Log Record) (Log KLine)) :
    ¬ ∀ l, CleanOf (Log.ofList (feedOf l)) (P (Log.ofList l)) := by
  intro hP
  have hnone := final_gives_nothing_raw P fun l n k hk => (hP l).last n k hk
  have hf : feedOf [Record.said ⟨b₀, t₀⟩] = [⟨b₀, t₀⟩] := rfl
  obtain ⟨n, k, hk, _⟩ := (hP [Record.said ⟨b₀, t₀⟩]).complete b₀
    (by rw [hf]; exact lastWord_one b₀ t₀ (by decide)) ⟨by decide, by decide, by decide⟩
  rw [hnone] at hk
  cases hk

/-! ## The semi-clean series

What the online part's spec asks for is each window's bar as known at a moment the raw topic itself
marks: the first watermark due for the window, at its end plus the settling delay `d`. The vendor's
last word on a window as of that moment is its settled word (`SettledWord`). A semi-clean series of a
raw topic is a well-formed k-line stream holding, of each window whose settled word keeps market's
rules, that word (`SemiCleanOf`). -/

/-- When a window settles: its date, plus the period `p` (its end), plus the settling delay `d`, each
in milliseconds. That a window's end is its date plus a fixed `p` is a modelling choice: a daily
window across a change of daylight saving time does not have a fixed length. -/
def due (p d : Nat) (b : Bar) : Nat := b.date + p + d

/-- `b` is the vendor's settled word on its window in the raw topic `r`: `r` begins with the records
`l` and then a watermark `t` due for `b`'s window, no watermark of `l` is due for it, and `b` is the
vendor's last word on its window in the statements of `l`. -/
def SettledWord (p d : Nat) (r : Log Record) (b : Bar) : Prop :=
  ∃ l t, Log.ofList (l ++ [Record.mark t]) ≤ r ∧ due p d b ≤ t ∧
    (∀ t', Record.mark t' ∈ l → t' < due p d b) ∧ LastWord (Log.ofList (feedOf l)) b

/-- A semi-clean series of the raw topic `r`, of period `p` and settling delay `d`: a well-formed
k-line stream each of whose k-lines is the vendor's settled word on its window, holding each settled
word that keeps market's rules. -/
structure SemiCleanOf (p d : Nat) (r : Log Record) (c : Log KLine) : Prop where
  /-- it is a well-formed k-line stream -/
  valid : Valid c
  /-- each of its k-lines is the vendor's settled word on its window -/
  settled : ∀ n k, c.get n = some k → SettledWord p d r (barOf k)
  /-- each settled word that keeps market's rules is one of its k-lines -/
  complete : ∀ b, SettledWord p d r b → (b.kline 0).Keeps → ∃ n k, c.get n = some k ∧ barOf k = b

end CleanStream
