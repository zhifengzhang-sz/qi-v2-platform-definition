import Kahn.Prefix
import Contract.Market

/-!
# The k-line stream, the vendor's feed, its clean data and its semi-clean series

A well-formed k-line stream is what the platform's components read: a log of market's k-lines, each
holding its place as its `index`, their dates rising, each keeping market's rules (`Valid`). A stream
here is a Kahn log, which only grows at its end and never changes what it holds (`Kahn.Log`); and
what reads a stream is a Kahn process, which never takes back what it has given (`Kahn.Process`).
How an implementation carries a log, Kafka say, is the implementation's: it shows that what each
reader reads is the log that was written.

The vendor's feed is the log of what the vendor says, as it is read: each statement one bar of one
window, with the time it was read (`Statement`, `Feed`); a statement read before its window began is
no word of the vendor's (`Statement.begun`). Four features of the vendor's data that the research
collected (`docs/designs/research/stream.md`, Part 2), and two kinds of error besides, are stated of
a feed, each shown on the sample feed (`sample`), whose bars are invented to show them.

The clean data of a feed is the well-formed k-line stream that holds, of each window whose last word
keeps market's rules, the vendor's last word on it (`CleanOf`); a feed has one at most
(`CleanOf.unique`).
Every finite feed has it (`cleanOf_construct`), but no process gives it (`no_process_finite`,
`no_process`): a process cannot tell a feed that has ended from one that goes on, the vendor can
always say a later word on a window, and a process never takes back what it has given. A process
whose every k-line is always a last word gives nothing (`final_gives_nothing`).

The design takes two routes from this (`docs/designs/acquisition.md`). Route 1: the clean data is made
outside the stream, from a snapshot, by a function that is no process (`construct`,
`construct_not_process`), and passed into the stream as it is (`feed`, `store_route`). Route 2: the
settling rule on the raw topic of statements and watermarks (`Record`, `settle`, `settleP`), which
gives no clean data but the raw topic's semi-clean series: of each window, the vendor's last word as of
the first watermark due for it, its settled word (`SettledWord`, `SemiCleanOf`). A raw topic has one
semi-clean series at most (`SemiCleanOf.unique`); with a period above 0, the settling process gives
it on every raw topic, and every process that does gives what the settling process gives
(`settleP_semiClean`, `semiClean_iff`).

Both routes are acquisition's, as its two parts (`Acquisition`): the online part, two processes,
which write the raw topic and give its semi-clean series (`Online`, `Online.Spec`); and the offline
part, a function of a snapshot of the raw record, which makes the snapshot's clean data, as no process
does (`Offline`, `Offline.Spec`, `Offline.Spec.not_process`). The clean topic holds the front part of
that clean data, before a line (`front`, `CleanOf.front`, `Offline.Spec.topic_clean`).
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

/-- A well-formed k-line stream has one k-line of each date it holds. -/
theorem Valid.date_inj {c : Log KLine} (h : Valid c) {m n : Nat} {k k' : KLine}
    (hm : c.get m = some k) (hn : c.get n = some k') (hd : k.date = k'.date) : m = n := by
  rcases Nat.lt_trichotomy m n with hl | he | hg
  · have := h.ascending m n k k' hl hm hn
    omega
  · exact he
  · have := h.ascending n m k' k hg hn hm
    omega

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

theorem barOf_kline (b : Bar) (i : Nat) : barOf (b.kline i) = b := rfl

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

/-- A window has one last word at most. -/
theorem LastWord.unique {s : Feed} {b b' : Bar} (h : LastWord s b) (h' : LastWord s b')
    (hd : b.date = b'.date) : b = b' := by
  obtain ⟨n, st, hn, hb, rfl, hl⟩ := h
  obtain ⟨n', st', hn', hb', rfl, hl'⟩ := h'
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd hd.symm (hl n' st' hlt hn' hb')
  · subst heq; rw [hn] at hn'; cases hn'; rfl
  · exact absurd hd (hl' n st hgt hn hb)

/-! ## The features of the vendor's data -/

/-- A bar is sent again, changed: two statements of one window give different bars. -/
def Resent (s : Feed) : Prop :=
  ∃ m n a b, m < n ∧ s.get m = some a ∧ s.get n = some b ∧ a.bar.date = b.bar.date ∧ a.bar ≠ b.bar

/-- Bars come out of date order: a later statement is of an earlier window. -/
def OutOfOrder (s : Feed) : Prop :=
  ∃ m n a b, m < n ∧ s.get m = some a ∧ s.get n = some b ∧ b.bar.date < a.bar.date

/-- A window of period `p` has no bar: the window after a statement's is one no statement is of,
though a statement of a later window comes. -/
def Missing (p : Nat) (s : Feed) : Prop :=
  ∃ m a, s.get m = some a ∧ (∃ n b, s.get n = some b ∧ a.bar.date + p < b.bar.date) ∧
    ∀ n b, s.get n = some b → b.bar.date ≠ a.bar.date + p

/-- A bar is revised late: a later statement of a window gives a different bar, read more than `δ`
milliseconds after the earlier one. -/
def RevisedAfter (δ : Nat) (s : Feed) : Prop :=
  ∃ m n a b, m < n ∧ s.get m = some a ∧ s.get n = some b ∧ a.bar.date = b.bar.date ∧
    a.bar ≠ b.bar ∧ a.readAt + δ < b.readAt

/-- A bar breaks market's rules: the vendor states no filter that keeps such a bar out
(`docs/designs/research/stream.md`, feature 6). -/
def Broken (s : Feed) : Prop :=
  ∃ n a, s.get n = some a ∧ ¬ (a.bar.kline 0).Keeps

/-- A statement read before its window began: what a reading error gives, a time in microseconds read
as milliseconds say (`docs/designs/research/stream.md`, feature 9). It is no word of the vendor's
(`Statement.begun`). -/
def NotYetBegun (s : Feed) : Prop :=
  ∃ n a, s.get n = some a ∧ a.readAt < a.bar.date

/-! ## The sample feed

Seven statements of one minute series, on 2026-09-10 from 09:30 Eastern (13:30 UTC). Its bars are
invented to show each feature. -/

/-- 2026-09-10 13:30:00 UTC, in milliseconds. -/
def t₀ : Nat := 1789047000000

/-- One minute, in milliseconds. -/
def minute : Nat := 60000

/-- One day, in milliseconds. -/
def day : Nat := 86400000

/-- The first minute's bar, as first sent. -/
def b₀ : Bar := ⟨t₀, 100.00, 100.50, 99.80, 100.20, 12000⟩

/-- The first minute's bar again, a late trade taken in: its high and its volume higher. -/
def b₀' : Bar := ⟨t₀, 100.00, 100.60, 99.80, 100.20, 12500⟩

/-- The first minute's bar a day later, a cancelled trade left out: its volume lower. -/
def b₀'' : Bar := ⟨t₀, 100.00, 100.60, 99.80, 100.20, 12400⟩

/-- The second minute's bar. -/
def b₁ : Bar := ⟨t₀ + minute, 100.20, 100.40, 100.00, 100.30, 8000⟩

/-- The fourth minute's bar: the third minute had no trade, and has none. -/
def b₃ : Bar := ⟨t₀ + 3 * minute, 100.30, 100.70, 100.10, 100.60, 9500⟩

/-- A bar whose low is above its high. -/
def bBroken : Bar := ⟨t₀ + 4 * minute, 100.60, 100.50, 100.70, 100.60, 7000⟩

/-- A bar whose date was read in the wrong unit, microseconds as milliseconds: far in the future. -/
def bFuture : Bar := ⟨t₀ * 1000, 100.60, 100.90, 100.50, 100.80, 6000⟩

/-- The sample feed's statements, in the order read. -/
def sampleList : List Statement :=
  [⟨b₀, t₀ + minute + 2000⟩, ⟨b₁, t₀ + 2 * minute + 2000⟩, ⟨b₀', t₀ + 2 * minute + 30000⟩,
    ⟨b₃, t₀ + 4 * minute + 2000⟩, ⟨bBroken, t₀ + 5 * minute + 2000⟩,
    ⟨bFuture, t₀ + 6 * minute + 2000⟩, ⟨b₀'', t₀ + day + 3600000⟩]

/-- The sample feed. -/
def sample : Feed := Log.ofList sampleList

theorem b₀_ne_b₀' : b₀ ≠ b₀' := by
  intro h
  have hv : (12000 : Float) = 12500 := congrArg Bar.volume h
  have hl : (12000 : Float) < 12500 := by decide
  rw [hv] at hl
  exact absurd hl (by decide)

theorem b₀'_ne_b₀'' : b₀' ≠ b₀'' := by
  intro h
  have hv : (12500 : Float) = 12400 := congrArg Bar.volume h
  have hl : (12400 : Float) < 12500 := by decide
  rw [hv] at hl
  exact absurd hl (by decide)

/-- The sample feed sends a bar again, changed: the first minute's, at positions 0 and 2. -/
theorem sample_resent : Resent sample :=
  ⟨0, 2, _, _, by decide, rfl, rfl, rfl, b₀_ne_b₀'⟩

/-- The sample feed is out of date order: the first minute's bar again, after the second's. -/
theorem sample_outOfOrder : OutOfOrder sample :=
  ⟨1, 2, _, _, by decide, rfl, rfl, by decide⟩

/-- The sample feed has a minute with no bar: the third. -/
theorem sample_missing : Missing minute sample := by
  refine ⟨1, _, rfl, ⟨3, _, rfl, by decide⟩, ?_⟩
  intro n b h
  match n, h with
  | 0, h => cases h; decide
  | 1, h => cases h; decide
  | 2, h => cases h; decide
  | 3, h => cases h; decide
  | 4, h => cases h; decide
  | 5, h => cases h; decide
  | 6, h => cases h; decide
  | _ + 7, h => cases h

/-- The sample feed revises a bar more than a day after: the first minute's, at positions 2 and 6. -/
theorem sample_revisedAfter : RevisedAfter day sample :=
  ⟨2, 6, _, _, by decide, rfl, rfl, rfl, b₀'_ne_b₀'', by decide⟩

/-- The sample feed has a bar that breaks market's rules: its low above its high. -/
theorem sample_broken : Broken sample :=
  ⟨4, _, rfl, fun h => absurd h.range (by decide)⟩

/-- The sample feed has a bar of a window not yet begun when read. -/
theorem sample_notYetBegun : NotYetBegun sample :=
  ⟨5, _, rfl, by decide⟩

/-! ## The clean data of a feed -/

/-- The clean data of the feed `s`: a well-formed k-line stream each of whose k-lines is the vendor's
last word on its window in `s`, holding each last word that keeps market's rules. A window whose last
word breaks them has no k-line in it, whatever was said of it before. -/
structure CleanOf (s : Feed) (c : Log KLine) : Prop where
  /-- it is a well-formed k-line stream -/
  valid : Valid c
  /-- each of its k-lines is the vendor's last word on its window -/
  last : ∀ n k, c.get n = some k → LastWord s (barOf k)
  /-- each last word that keeps market's rules is one of its k-lines -/
  complete : ∀ b, LastWord s b → (b.kline 0).Keeps → ∃ n k, c.get n = some k ∧ barOf k = b

theorem kline_ext {k k' : KLine} (h : barOf k = barOf k') (hi : k.index = k'.index) : k = k' := by
  cases k; cases k'
  simp only [barOf, Bar.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at hi
  subst h1 h2 h3 h4 h5 h6 hi
  rfl

theorem barOf_date (k : KLine) : (barOf k).date = k.date := rfl

theorem keeps_barOf {k : KLine} (h : k.Keeps) : ((barOf k).kline 0).Keeps :=
  ⟨h.finite, h.range, h.volumeNotNegative⟩

/-- Of two well-formed k-line streams, each of whose bars is one of the other's, that agree before
position `n`, the first's k-line at `n` is the second's at `n`. -/
theorem Valid.step {c c' : Log KLine} (h : Valid c) (h' : Valid c')
    (hc : ∀ n k, c.get n = some k → ∃ m k', c'.get m = some k' ∧ barOf k' = barOf k)
    (hc' : ∀ n k, c'.get n = some k → ∃ m k', c.get m = some k' ∧ barOf k' = barOf k) {n : Nat}
    (hagree : ∀ j, j < n → c.get j = c'.get j) {k : KLine} (hk : c.get n = some k) :
    c'.get n = some k := by
  obtain ⟨m, k', hm, hbk⟩ := hc n k hk
  have hdate : k'.date = k.date := by rw [← barOf_date, hbk, barOf_date]
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · rw [← hagree m hlt] at hm
    exact absurd (h.date_inj hm hk hdate) (Nat.ne_of_lt hlt)
  · subst heq
    have := kline_ext hbk (by rw [h'.index _ _ hm, h.index _ _ hk])
    rw [hm, this]
  · obtain ⟨k₁, hk₁⟩ : ∃ k₁, c'.get n = some k₁ :=
      Option.ne_none_iff_exists'.mp (Log.get_ne_none_of_le hm (Nat.le_of_lt hgt))
    obtain ⟨j, k₂, hj, hbk₂⟩ := hc' n k₁ hk₁
    have hdate₂ : k₂.date = k₁.date := by rw [← barOf_date, hbk₂, barOf_date]
    rcases Nat.lt_trichotomy j n with hjl | hje | hjg
    · rw [hagree j hjl] at hj
      exact absurd (h'.date_inj hj hk₁ hdate₂) (Nat.ne_of_lt hjl)
    · subst hje
      rw [hk] at hj
      cases hj
      exact absurd (h'.date_inj hm hk₁ (hdate.trans hdate₂)) (Nat.ne_of_gt hgt)
    · have h1 := h.ascending n j k k₂ hjg hk hj
      have h2 := h'.ascending n m k₁ k' hgt hk₁ hm
      omega

/-- Of two well-formed k-line streams, each of whose bars is one of the other's, the first is a prefix
of the second. -/
theorem Valid.le_of_bars {c c' : Log KLine} (h : Valid c) (h' : Valid c')
    (hc : ∀ n k, c.get n = some k → ∃ m k', c'.get m = some k' ∧ barOf k' = barOf k)
    (hc' : ∀ n k, c'.get n = some k → ∃ m k', c.get m = some k' ∧ barOf k' = barOf k) : c ≤ c' := by
  have hall : ∀ n, ∀ j, j < n → c.get j = c'.get j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      by_cases hjn : j < n
      · exact ih j hjn
      · have hjn' : j = n := by omega
        subst hjn'
        cases hk : c.get j with
        | some k => exact (h.step h' hc hc' ih hk).symm
        | none =>
          cases hk' : c'.get j with
          | none => rfl
          | some k' =>
            have := h'.step h hc' hc (fun i hi => (ih i hi).symm) hk'
            rw [hk] at this
            cases this
  intro n k hk
  rw [← hall (n + 1) n (by omega)]
  exact hk

/-- Two well-formed k-line streams of the same bars are one. -/
theorem Valid.eq_of_bars {c c' : Log KLine} (h : Valid c) (h' : Valid c')
    (hc : ∀ n k, c.get n = some k → ∃ m k', c'.get m = some k' ∧ barOf k' = barOf k)
    (hc' : ∀ n k, c'.get n = some k → ∃ m k', c.get m = some k' ∧ barOf k' = barOf k) : c = c' :=
  Poset.antisymm (h.le_of_bars h' hc hc') (h'.le_of_bars h hc' hc)

/-- A feed has one clean data at most. -/
theorem CleanOf.unique {s : Feed} {c c' : Log KLine} (h : CleanOf s c) (h' : CleanOf s c') : c = c' :=
  h.valid.eq_of_bars h'.valid
    (fun n k hk => h'.complete _ (h.last n k hk) (keeps_barOf (h.valid.keeps n k hk)))
    (fun n k hk => h.complete _ (h'.last n k hk) (keeps_barOf (h'.valid.keeps n k hk)))

/-- The feed of the one statement `⟨b, t⟩`. -/
def one (b : Bar) (t : Nat) : Feed := Log.ofList [⟨b, t⟩]

/-- The feed of the statement `⟨b, t⟩`, then the statement `⟨b', t'⟩`. -/
def two (b : Bar) (t : Nat) (b' : Bar) (t' : Nat) : Feed := Log.ofList [⟨b, t⟩, ⟨b', t'⟩]

/-- The feed of one statement extends to the feed with a second statement after it. -/
theorem one_le_two (b : Bar) (t : Nat) (b' : Bar) (t' : Nat) : one b t ≤ two b t b' t' :=
  Log.ofList_le_append (α := Statement) [⟨b, t⟩] [⟨b', t'⟩]

/-- A k-line that keeps market's rules keeps them at any place: its rules do not read its `index`. -/
theorem keeps_kline {b : Bar} (h : (b.kline 0).Keeps) (i : Nat) : (b.kline i).Keeps :=
  ⟨h.finite, h.range, h.volumeNotNegative⟩

/-- The one k-line `k`, as a stream. -/
def single (k : KLine) : Log KLine := Log.ofList [k]

theorem single_valid {b : Bar} (h : (b.kline 0).Keeps) : Valid (single (b.kline 0)) where
  index n k hk := by
    match n, hk with
    | 0, hk => cases hk; rfl
    | _ + 1, hk => cases hk
  ascending m n k k' hmn hm hn := by
    match m, n, hm, hn with
    | 0, 0, _, _ => omega
    | _ + 1, _, hm, _ => cases hm
    | _, _ + 1, _, hn => cases hn
  keeps n k hk := by
    match n, hk with
    | 0, hk => cases hk; exact h
    | _ + 1, hk => cases hk

/-- The last word of the feed of one statement, read once its window had begun, is its bar. -/
theorem lastWord_one (b : Bar) (t : Nat) (hb : (⟨b, t⟩ : Statement).begun = true) :
    LastWord (one b t) b :=
  ⟨0, _, rfl, hb, rfl, fun m st' hm h _ => by
    match m, h with
    | _ + 1, h => cases h⟩

/-- The feed of one statement, read once its window had begun, its bar keeping market's rules, has
that bar as its clean data. -/
theorem cleanOf_one {b : Bar} (t : Nat) (hb : (⟨b, t⟩ : Statement).begun = true)
    (h : (b.kline 0).Keeps) : CleanOf (one b t) (single (b.kline 0)) where
  valid := single_valid h
  last n k hk := by
    match n, hk with
    | 0, hk => cases hk; exact lastWord_one b t hb
    | _ + 1, hk => cases hk
  complete b' hb' _ := by
    obtain ⟨n, st, hst, _, rfl, _⟩ := hb'
    match n, hst with
    | 0, hst => cases hst; exact ⟨0, _, rfl, rfl⟩
    | _ + 1, hst => cases hst

/-- After a second statement of the same window, read once it had begun, with a different bar, the
first bar is no last word. -/
theorem not_lastWord_two {b b' : Bar} (t t' : Nat) (hd : b'.date = b.date) (hne : b' ≠ b)
    (hb' : (⟨b', t'⟩ : Statement).begun = true) : ¬ LastWord (two b t b' t') b := by
  rintro ⟨n, st, hst, _, hb, hlast⟩
  match n, hst with
  | 0, _ => exact hlast 1 ⟨b', t'⟩ (by omega) rfl hb' hd
  | 1, hst => cases hst; exact hne hb
  | _ + 2, hst => cases hst

/-- The last word of the feed of two statements of one window is the second's bar, read once its
window had begun. -/
theorem lastWord_two (b : Bar) (t : Nat) (b' : Bar) (t' : Nat)
    (hb' : (⟨b', t'⟩ : Statement).begun = true) : LastWord (two b t b' t') b' :=
  ⟨1, _, rfl, hb', rfl, fun m st' hm h _ => by
    match m, h with
    | _ + 2, h => cases h⟩

/-- The feed of two statements of one window, the second read once its window had begun and its bar
keeping market's rules, has the second bar as its clean data. -/
theorem cleanOf_two {b b' : Bar} (t t' : Nat) (hd : b'.date = b.date)
    (hb' : (⟨b', t'⟩ : Statement).begun = true) (h : (b'.kline 0).Keeps) :
    CleanOf (two b t b' t') (single (b'.kline 0)) where
  valid := single_valid h
  last n k hk := by
    match n, hk with
    | 0, hk => cases hk; exact lastWord_two b t b' t' hb'
    | _ + 1, hk => cases hk
  complete b'' hb'' _ := by
    obtain ⟨n, st, hst, _, hb, hlast⟩ := hb''
    match n, hst with
    | 0, hst =>
      cases hst
      exact absurd (hb ▸ hd) (hlast 1 ⟨b', t'⟩ (by omega) rfl hb')
    | 1, hst => cases hst; subst hb; exact ⟨0, _, rfl, rfl⟩
    | _ + 2, hst => cases hst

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

/-! ## No process gives the clean data -/

/-- No process gives the clean data of every finite feed. Take a bar `b` that keeps market's rules,
and a different bar `b'` of the same window, each read once the window had begun. The clean data of
the feed of `b` alone holds `b`, so a process that gives it gives `b`, at some place. The feed with
`b'` after `b` extends that feed, so the process gives `b` there too, at the same place: a process
never takes back what it has given. But there `b` is no last word on its window, `b'` is. -/
theorem no_process_finite {b b' : Bar} (t t' : Nat) (hd : b'.date = b.date) (hne : b' ≠ b)
    (hb : (⟨b, t⟩ : Statement).begun = true) (hb' : (⟨b', t'⟩ : Statement).begun = true)
    (h : (b.kline 0).Keeps) (P : Process Feed (Log KLine)) :
    ¬ ∀ l, CleanOf (Log.ofList l) (P (Log.ofList l)) := by
  intro hP
  obtain ⟨n, k, hk, hbk⟩ := (hP [⟨b, t⟩]).complete b (lastWord_one b t hb) h
  have hk' : (P (two b t b' t')).get n = some k := P.mono (one_le_two b t b' t') n k hk
  have := (hP [⟨b, t⟩, ⟨b', t'⟩]).last n k hk'
  rw [hbk] at this
  exact not_lastWord_two t t' hd hne hb' this

/-- No process gives the clean data of every feed (`no_process_finite`). -/
theorem no_process {b b' : Bar} (t t' : Nat) (hd : b'.date = b.date) (hne : b' ≠ b)
    (hb : (⟨b, t⟩ : Statement).begun = true) (hb' : (⟨b', t'⟩ : Statement).begun = true)
    (h : (b.kline 0).Keeps) (P : Process Feed (Log KLine)) : ¬ ∀ s, CleanOf s (P s) :=
  fun hP => no_process_finite t t' hd hne hb hb' h P fun _ => hP _

/-- The sample's bars: no process gives the clean data of every feed, as the first minute's bar, sent
again changed (`b₀`, `b₀'`), shows. -/
theorem no_process_sample (P : Process Feed (Log KLine)) : ¬ ∀ s, CleanOf s (P s) :=
  no_process (b := b₀) (b' := b₀') t₀ t₀ rfl (Ne.symm b₀_ne_b₀') (by decide) (by decide)
    ⟨by decide, by decide, by decide⟩ P

/-- A process each of whose k-lines is always the vendor's last word on its window gives nothing, on
any finite feed: whatever it gives, the vendor may say that window again, changed. -/
theorem final_gives_nothing (P : Process Feed (Log KLine))
    (hP : ∀ l n k, (P (Log.ofList l)).get n = some k → LastWord (Log.ofList l) (barOf k))
    (l : List Statement) (n : Nat) : (P (Log.ofList l)).get n = none := by
  cases hk : (P (Log.ofList l)).get n with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨b', hd, hne⟩ := exists_other (barOf k)
    have hk' := P.mono (Log.ofList_le_append l [⟨b', b'.date⟩]) n k hk
    have hlw := (lastWord_snoc_iff l ⟨b', b'.date⟩ (barOf k)).mp (hP _ n k hk')
    have hb : (⟨b', b'.date⟩ : Statement).begun = true := by simp [Statement.begun]
    rcases hlw with ⟨_, h⟩ | ⟨_, h⟩
    · exact hne h
    · exact h hb hd

/-! ## Route 1: the clean data, made outside the stream

The first route the design takes from `no_process` (`docs/designs/acquisition.md`): the clean data is
made outside the streaming system, from a snapshot of the feed, a finite list of statements taken as
complete, by a function (`construct`) that is no process (`construct_not_process`); it is stored, and
acquisition passes the stored clean series into the stream, cleaning nothing (`feed`). -/

/-- Whether a statement is a last word in a snapshot: read once its window had begun, and no later
statement so read is of its window. -/
def lastHere (st : Statement) (rest : List Statement) : Bool :=
  st.begun && !(rest.any fun st' => st'.begun && st'.bar.date == st.bar.date)

theorem lastHere_iff (st : Statement) (rest : List Statement) :
    lastHere st rest = true ↔
      st.begun = true ∧ ∀ st' ∈ rest, st'.begun = true → st'.bar.date ≠ st.bar.date := by
  unfold lastHere
  rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  simp only [Bool.and_eq_true, beq_iff_eq, not_and, ne_eq]

/-- The last words of a snapshot, in the order read. -/
def lastWords : List Statement → List Bar
  | [] => []
  | st :: rest => if lastHere st rest then st.bar :: lastWords rest else lastWords rest

theorem lastWords_cons (st : Statement) (rest : List Statement) :
    lastWords (st :: rest) = if lastHere st rest then st.bar :: lastWords rest else lastWords rest :=
  rfl

theorem lastWord_cons_iff (st : Statement) (rest : List Statement) (b : Bar) :
    LastWord (Log.ofList (st :: rest)) b ↔
      (st.begun = true ∧ st.bar = b ∧ ∀ st' ∈ rest, st'.begun = true → st'.bar.date ≠ b.date) ∨
        LastWord (Log.ofList rest) b := by
  constructor
  · rintro ⟨n, st₀, hst, hbg, hb, hlast⟩
    match n, hst with
    | 0, hst =>
      cases hst
      refine Or.inl ⟨hbg, hb, fun st' hmem hb' => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      exact hlast (i + 1) st' (by omega) hi hb'
    | n + 1, hst =>
      exact Or.inr ⟨n, st₀, hst, hbg, hb, fun m st' hm h hb' => hlast (m + 1) st' (by omega) h hb'⟩
  · rintro (⟨hbg, hb, hrest⟩ | ⟨n, st₀, hst, hbg, hb, hlast⟩)
    · refine ⟨0, st, rfl, hbg, hb, fun m st' hm h hb' => ?_⟩
      match m, h with
      | i + 1, h => exact hrest st' (List.mem_iff_getElem?.mpr ⟨i, h⟩) hb'
    · refine ⟨n + 1, st₀, hst, hbg, hb, fun m st' hm h hb' => ?_⟩
      match m, h with
      | i + 1, h => exact hlast i st' (by omega) h hb'

theorem mem_lastWords_bar {l : List Statement} {b : Bar} (h : b ∈ lastWords l) :
    ∃ st ∈ l, st.begun = true ∧ st.bar = b := by
  induction l with
  | nil => cases h
  | cons st rest ih =>
    rw [lastWords_cons] at h
    split at h
    · next hl =>
      cases h with
      | head => exact ⟨st, List.mem_cons_self, ((lastHere_iff st rest).mp hl).1, rfl⟩
      | tail _ h =>
        obtain ⟨st', hm, hb, hbb⟩ := ih h
        exact ⟨st', List.mem_cons_of_mem _ hm, hb, hbb⟩
    · obtain ⟨st', hm, hb, hbb⟩ := ih h
      exact ⟨st', List.mem_cons_of_mem _ hm, hb, hbb⟩

/-- A bar is among a snapshot's last words exactly when it is the vendor's last word on its window. -/
theorem mem_lastWords (l : List Statement) (b : Bar) :
    b ∈ lastWords l ↔ LastWord (Log.ofList l) b := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨n, st, hst, _⟩; cases hst
  | cons st rest ih =>
    rw [lastWord_cons_iff, ← ih, lastWords_cons]
    split
    · next hl =>
      rw [lastHere_iff] at hl
      constructor
      · intro h
        cases h with
        | head => exact Or.inl ⟨hl.1, rfl, hl.2⟩
        | tail _ h => exact Or.inr h
      · rintro (⟨_, rfl, _⟩ | h)
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
    · next hl =>
      constructor
      · exact Or.inr
      · rintro (⟨hb, rfl, hrest⟩ | h)
        · exact absurd ((lastHere_iff st rest).mpr ⟨hb, hrest⟩) hl
        · exact h

/-- The last words after one more statement, as `lastWord_snoc_iff` gives them. -/
theorem mem_lastWords_snoc (F : List Statement) (st : Statement) (b : Bar) :
    b ∈ lastWords (F ++ [st]) ↔
      (st.begun = true ∧ st.bar = b) ∨ (b ∈ lastWords F ∧ (st.begun = true → st.bar.date ≠ b.date)) := by
  rw [mem_lastWords, mem_lastWords, lastWord_snoc_iff]

/-- A snapshot's last words are of different windows. -/
theorem lastWords_dates (l : List Statement) :
    (lastWords l).Pairwise (fun a b => a.date ≠ b.date) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons st rest ih =>
    rw [lastWords_cons]
    split
    · next hl =>
      rw [lastHere_iff] at hl
      refine List.pairwise_cons.mpr ⟨fun b hb hd => ?_, ih⟩
      obtain ⟨st', hm, hb', rfl⟩ := mem_lastWords_bar hb
      exact hl.2 st' hm hb' hd.symm
    · exact ih

/-- Whether a bar keeps market's rules, computed. -/
def keepsB (b : Bar) : Bool := (broken KLine.rules (b.kline 0)).isEmpty

theorem keepsB_iff (b : Bar) : keepsB b = true ↔ (b.kline 0).Keeps := by
  rw [← KLine.keeps_iff]
  unfold keepsB
  cases broken KLine.rules (b.kline 0) <;> simp

/-- A snapshot's last words that keep market's rules, in date order. -/
def sorted (l : List Statement) : List Bar :=
  ((lastWords l).filter keepsB).mergeSort (fun a b => decide (a.date ≤ b.date))

theorem mem_sorted (l : List Statement) (b : Bar) :
    b ∈ sorted l ↔ LastWord (Log.ofList l) b ∧ (b.kline 0).Keeps := by
  unfold sorted
  rw [List.mem_mergeSort, List.mem_filter, mem_lastWords, keepsB_iff]

/-- Bars of different windows, sorted by date, are in strictly rising date order. -/
theorem mergeSort_ascending {L : List Bar} (h : L.Pairwise (fun a b => a.date ≠ b.date)) :
    (L.mergeSort (fun a b => decide (a.date ≤ b.date))).Pairwise (fun a b => a.date < b.date) := by
  have hle := List.pairwise_mergeSort (le := fun a b : Bar => decide (a.date ≤ b.date))
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) L
  have hne := h.perm (List.mergeSort_perm L (fun a b : Bar => decide (a.date ≤ b.date))).symm
    (fun h => Ne.symm h)
  exact (hle.and hne).imp fun ⟨h₁, h₂⟩ => Nat.lt_of_le_of_ne (of_decide_eq_true h₁) h₂

theorem sorted_ascending (l : List Statement) :
    (sorted l).Pairwise (fun a b => a.date < b.date) :=
  mergeSort_ascending ((lastWords_dates l).filter keepsB)

/-- The clean data of a snapshot, made outside the stream: its last words that keep market's rules,
in date order, each at its place. -/
def construct (l : List Statement) : List KLine :=
  (sorted l).mapIdx fun i b => b.kline i

theorem construct_get {l : List Statement} {n : Nat} {k : KLine}
    (h : (Log.ofList (construct l)).get n = some k) : ∃ b, (sorted l)[n]? = some b ∧ k = b.kline n := by
  change (construct l)[n]? = some k at h
  unfold construct at h
  rw [List.getElem?_mapIdx] at h
  cases hb : (sorted l)[n]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; exact ⟨b, rfl, (Option.some.inj h).symm⟩

/-- What `construct` makes of a snapshot is the snapshot's clean data. -/
theorem cleanOf_construct (l : List Statement) :
    CleanOf (Log.ofList l) (Log.ofList (construct l)) where
  valid := {
    index := fun n k h => by
      obtain ⟨b, _, rfl⟩ := construct_get h
      rfl
    ascending := fun m n k k' hmn hm hn => by
      obtain ⟨b, hb, rfl⟩ := construct_get hm
      obtain ⟨b', hb', rfl⟩ := construct_get hn
      obtain ⟨hm', hbm⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨hn', hbn⟩ := List.getElem?_eq_some_iff.mp hb'
      have := List.pairwise_iff_getElem.mp (sorted_ascending l) m n hm' hn' hmn
      rw [hbm, hbn] at this
      exact this
    keeps := fun n k h => by
      obtain ⟨b, hb, rfl⟩ := construct_get h
      exact keeps_kline ((mem_sorted l b).mp (List.mem_of_getElem? hb)).2 n }
  last n k h := by
    obtain ⟨b, hb, rfl⟩ := construct_get h
    exact ((mem_sorted l b).mp (List.mem_of_getElem? hb)).1
  complete b hb hk := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp ((mem_sorted l b).mpr ⟨hb, hk⟩)
    refine ⟨n, b.kline n, ?_, rfl⟩
    change (construct l)[n]? = some (b.kline n)
    unfold construct
    rw [List.getElem?_mapIdx, hn]
    rfl

/-- Acquisition on route 1: it passes the stored clean series into the stream as the store holds it,
cleaning nothing; in the Lean, the process that passes its input on. That a store made again is fed as
a new stream is the design's (`docs/designs/acquisition.md`, Route 1), not this definition's. -/
noncomputable def feed : Process (Log KLine) (Log KLine) := Process.id

/-- Route 1: the clean data of a snapshot, made outside the stream and stored, passed into the stream
by acquisition: the stream holds the snapshot's clean data (`cleanOf_construct`, as `feed` passes its
input on). -/
theorem store_route (l : List Statement) :
    CleanOf (Log.ofList l) (feed (Log.ofList (construct l))) :=
  cleanOf_construct l

/-- The sample's clean data, made outside the stream. -/
theorem sample_clean : CleanOf sample (feed (Log.ofList (construct sampleList))) :=
  store_route sampleList

/-- The far-future bar, read before its window began, is not in the sample's clean data. -/
theorem sample_clean_no_future (n : Nat) (k : KLine)
    (h : (Log.ofList (construct sampleList)).get n = some k) : barOf k ≠ bFuture := by
  intro hb
  obtain ⟨m, st, hst, hbg, hsb, _⟩ := (cleanOf_construct sampleList).last n k h
  have hall : ∀ st ∈ sampleList, st.bar.date = bFuture.date → st.begun = false := by decide
  rw [hb] at hsb
  have := hall st (List.mem_of_getElem? hst) (by rw [hsb])
  rw [hbg] at this
  cases this

/-- The construction is no process: no process gives, for every snapshot, what `construct` makes of
it (`no_process_finite`). -/
theorem construct_not_process :
    ¬ ∃ P : Process Feed (Log KLine), ∀ l, P (Log.ofList l) = Log.ofList (construct l) := by
  rintro ⟨P, hP⟩
  exact no_process_finite (b := b₀) (b' := b₀') t₀ t₀ rfl (Ne.symm b₀_ne_b₀') (by decide) (by decide)
    ⟨by decide, by decide, by decide⟩ P fun l => by rw [hP]; exact cleanOf_construct l

/-! ## Route 2: the vendor's data in the stream

The raw topic is the log of acquisition's records: the vendor's statements as read, and watermarks
(`Record`). The settling rule gives, of each window, its last version read by the first watermark at
or after the window's end plus the settling delay `d`, if it keeps market's rules (`settle`; as a
process, `settleP`). On any raw topic, endless ones among them, it gives a well-formed k-line stream
(`settleP_valid`); with a period above 0 that stream is the raw topic's semi-clean series
(`settleP_semiClean`, below), not its clean data. With a period above 0, too: of a finite raw topic
with no late word, it gives exactly the last
words that keep market's rules on the windows a due watermark has been read for (`settle_settled`); of
one on time, the clean data (`settle_clean`, `settleP_clean`), which is what `construct` makes
(`settle_eq_construct`); and, of a finite raw topic with no late word, it gives whatever a rule that
gives the clean data of every finite raw topic on time gives, the same k-line at the same place
(`settle_earliest`). A window already in the settled series, said again, changed, once
begun, makes it differ from the clean data (`settle_late`); no process gives the clean data of every finite raw topic (`no_process_raw`), and
none is both live and final (`no_live_final`). -/

/-- A record of the raw topic: a statement of the vendor, as read, or a watermark. -/
inductive Record where
  /-- a statement of the vendor, as read -/
  | said (st : Statement)
  /-- a watermark: a time up to which acquisition has read the vendor with no gap. That it is so is
  acquisition's to make true: the Lean takes each watermark as written, a modelling choice. -/
  | mark (t : Nat)

/-- When a window settles: its date, plus the period `p` (its end), plus the settling delay `d`. -/
def due (p d : Nat) (b : Bar) : Nat := b.date + p + d

/-- The settling rule's state, after what has been read so far. -/
structure Settling where
  /-- the greatest watermark read, 0 before any -/
  mark : Nat
  /-- the last version read of each window not yet settled -/
  pending : List Bar
  /-- the settled series so far -/
  out : List KLine

/-- The bars of `pending` that settle at the watermark `t` and keep market's rules, in date order. -/
def settling (p d t : Nat) (pending : List Bar) : List Bar :=
  ((pending.filter fun b => decide (due p d b ≤ t)).filter keepsB).mergeSort
    fun a b => decide (a.date ≤ b.date)

theorem mem_settling {p d t : Nat} {pending : List Bar} {b : Bar} :
    b ∈ settling p d t pending ↔ (b ∈ pending ∧ due p d b ≤ t) ∧ (b.kline 0).Keeps := by
  unfold settling
  rw [List.mem_mergeSort, List.mem_filter, List.mem_filter, keepsB_iff, decide_eq_true_eq]

/-- One record read. A statement read before its window began is no word, and is left out. A statement
of a window no due watermark has been read for replaces the window's version; one of a window a due
watermark has been read for is a correction, which the settled series does not take. A watermark
settles each window due by it: those that keep market's rules join the settled series, in date order,
each at its place. -/
def Settling.step (p d : Nat) (σ : Settling) : Record → Settling
  | .said st =>
    if st.begun = true ∧ σ.mark < due p d st.bar then
      { σ with pending := st.bar :: σ.pending.filter fun b => b.date != st.bar.date }
    else σ
  | .mark t =>
    { mark := max σ.mark t
      pending := σ.pending.filter fun b => !decide (due p d b ≤ t)
      out := σ.out ++ (settling p d t σ.pending).mapIdx fun i b => b.kline (σ.out.length + i) }

/-- Nothing read yet. -/
def Settling.init : Settling := ⟨0, [], []⟩

/-- The settled series of what has been read: the settling rule on a finite list of records. -/
def settle (p d : Nat) (l : List Record) : List KLine :=
  (l.foldl (Settling.step p d) Settling.init).out

theorem step_out (p d : Nat) (σ : Settling) (r : Record) :
    ∃ x, (σ.step p d r).out = σ.out ++ x := by
  cases r with
  | said st =>
    refine ⟨[], ?_⟩
    simp only [Settling.step]
    split <;> simp
  | mark t => exact ⟨_, rfl⟩

theorem foldl_out (p d : Nat) (r : List Record) (σ : Settling) :
    ∃ x, (r.foldl (Settling.step p d) σ).out = σ.out ++ x := by
  induction r generalizing σ with
  | nil => exact ⟨[], by simp⟩
  | cons x r ih =>
    obtain ⟨y, hy⟩ := step_out p d σ x
    obtain ⟨z, hz⟩ := ih (σ.step p d x)
    exact ⟨y ++ z, by simp only [List.foldl_cons]; rw [hz, hy, List.append_assoc]⟩

theorem eq_append_of_ofList_le {α : Type} {l l' : List α} (h : Log.ofList l ≤ Log.ofList l') :
    l' = l ++ l'.drop l.length := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < l.length
  · rw [List.getElem?_append_left hn]
    obtain ⟨a, ha⟩ : ∃ a, l[n]? = some a := ⟨l[n], List.getElem?_eq_getElem hn⟩
    rw [ha]
    exact h n a ha
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1
    omega

/-- The settling rule only adds to the settled series as more is read. -/
theorem settle_extends (p d : Nat) : Log.Extends (settle p d) := by
  intro l l' h
  rw [eq_append_of_ofList_le h]
  unfold settle
  rw [List.foldl_append]
  obtain ⟨x, hx⟩ := foldl_out p d (l'.drop l.length) (l.foldl (Settling.step p d) Settling.init)
  rw [hx]
  exact Log.ofList_le_append _ _

/-- The settling rule as a process on the raw topic: acquisition's part on route 2. -/
noncomputable def settleP (p d : Nat) : Process (Log Record) (Log KLine) :=
  Log.ofPrefix (settle p d) (settle_extends p d)

/-- What the settling rule keeps true of its state. -/
structure Settling.Good (p d : Nat) (σ : Settling) : Prop where
  index : ∀ (i : Nat) (k : KLine), σ.out[i]? = some k → k.index = i
  ascending : ∀ (i j : Nat) (k k' : KLine), i < j → σ.out[i]? = some k → σ.out[j]? = some k' →
    k.date < k'.date
  keeps : ∀ (i : Nat) (k : KLine), σ.out[i]? = some k → k.Keeps
  outDue : ∀ (i : Nat) (k : KLine), σ.out[i]? = some k → k.date + p + d ≤ σ.mark
  pendingDue : ∀ b ∈ σ.pending, σ.mark < due p d b
  pendingDates : σ.pending.Pairwise fun a b => a.date ≠ b.date

theorem good_init (p d : Nat) : Settling.init.Good p d where
  index _ _ h := by cases h
  ascending _ _ _ _ _ h := by cases h
  keeps _ _ h := by cases h
  outDue _ _ h := by cases h
  pendingDue _ h := by cases h
  pendingDates := List.Pairwise.nil

theorem get_out_mark {σ : Settling} {p d t i : Nat} {k : KLine}
    (h : (σ.out ++ (settling p d t σ.pending).mapIdx fun i b => b.kline (σ.out.length + i))[i]? = some k) :
    (i < σ.out.length ∧ σ.out[i]? = some k) ∨
      (σ.out.length ≤ i ∧ ∃ b, (settling p d t σ.pending)[i - σ.out.length]? = some b ∧ k = b.kline i) := by
  by_cases hi : i < σ.out.length
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (by omega), List.getElem?_mapIdx] at h
    cases hb : (settling p d t σ.pending)[i - σ.out.length]? with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      refine Or.inr ⟨by omega, b, rfl, ?_⟩
      have := (Option.some.inj h).symm
      rw [this, show σ.out.length + (i - σ.out.length) = i by omega]

theorem good_step {p d : Nat} {σ : Settling} (h : σ.Good p d) (r : Record) : (σ.step p d r).Good p d := by
  cases r with
  | said st =>
    simp only [Settling.step]
    split
    · next hlt =>
      exact {
        index := h.index, ascending := h.ascending, keeps := h.keeps, outDue := h.outDue
        pendingDue := fun b hb => by
          cases hb with
          | head => exact hlt.2
          | tail _ hb => exact h.pendingDue b (List.mem_filter.mp hb).1
        pendingDates := by
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, h.pendingDates.filter _⟩
          have := (List.mem_filter.mp hb).2
          simp only [bne_iff_ne, ne_eq] at this
          exact Ne.symm this }
    · exact h
  | mark t =>
    have hS := mergeSort_ascending (((h.pendingDates.filter (fun b => decide (due p d b ≤ t)))).filter keepsB)
    have hmemS : ∀ j b, (settling p d t σ.pending)[j]? = some b →
        (b ∈ σ.pending ∧ due p d b ≤ t) ∧ (b.kline 0).Keeps :=
      fun j b hb => mem_settling.mp (List.mem_of_getElem? hb)
    exact {
      index := fun i k hk => by
        rcases get_out_mark hk with ⟨_, hk⟩ | ⟨_, b, _, rfl⟩
        · exact h.index i k hk
        · rfl
      ascending := fun i j k k' hij hi hj => by
        rcases get_out_mark hi with ⟨_, hi⟩ | ⟨hi1, b, hb, rfl⟩
        · rcases get_out_mark hj with ⟨_, hj⟩ | ⟨_, b', hb', rfl⟩
          · exact h.ascending i j k k' hij hi hj
          · have h1 := h.outDue i k hi
            have h2 := h.pendingDue b' (hmemS _ b' hb').1.1
            unfold due at h2
            show k.date < b'.date
            omega
        · rcases get_out_mark hj with ⟨hj1, _⟩ | ⟨_, b', hb', rfl⟩
          · omega
          · obtain ⟨hl, hbb⟩ := List.getElem?_eq_some_iff.mp hb
            obtain ⟨hl', hbb'⟩ := List.getElem?_eq_some_iff.mp hb'
            have := List.pairwise_iff_getElem.mp hS (i - σ.out.length) (j - σ.out.length) hl hl' (by omega)
            unfold settling at hbb hbb'
            rw [hbb, hbb'] at this
            exact this
      keeps := fun i k hk => by
        rcases get_out_mark hk with ⟨_, hk⟩ | ⟨_, b, hb, rfl⟩
        · exact h.keeps i k hk
        · exact keeps_kline (hmemS _ b hb).2 i
      outDue := fun i k hk => by
        rcases get_out_mark hk with ⟨_, hk⟩ | ⟨_, b, hb, rfl⟩
        · exact Nat.le_trans (h.outDue i k hk) (Nat.le_max_left _ _)
        · have := (hmemS _ b hb).1.2
          unfold due at this
          exact Nat.le_trans this (Nat.le_max_right _ _)
      pendingDue := fun b hb => by
        obtain ⟨hb, hnot⟩ := List.mem_filter.mp hb
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at hnot
        exact Nat.max_lt.mpr ⟨h.pendingDue b hb, hnot⟩
      pendingDates := h.pendingDates.filter _ }

theorem good_foldl (p d : Nat) (r : List Record) {σ : Settling} (h : σ.Good p d) :
    (r.foldl (Settling.step p d) σ).Good p d := by
  induction r generalizing σ with
  | nil => exact h
  | cons x r ih => exact ih (good_step h x)

/-- The settled series of a finite list of records is a well-formed k-line stream. -/
theorem settle_valid (p d : Nat) (l : List Record) : Valid (Log.ofList (settle p d l)) :=
  let h := good_foldl p d l (good_init p d)
  { index := h.index, ascending := h.ascending, keeps := h.keeps }

/-- The limit of a chain of well-formed k-line streams is one. -/
theorem Valid.sup (c : Chain (Log KLine)) (h : ∀ i, Valid (c i)) : Valid (Domain.sup c) where
  index n k hk := by
    obtain ⟨i, hi⟩ := (Log.get_sup c n k).mp hk
    exact (h i).index n k hi
  ascending m n k k' hmn hm hn := by
    obtain ⟨i, hi⟩ := (Log.get_sup c m k).mp hm
    obtain ⟨j, hj⟩ := (Log.get_sup c n k').mp hn
    exact (h (max i j)).ascending m n k k' hmn (c.mono (Nat.le_max_left i j) m k hi)
      (c.mono (Nat.le_max_right i j) n k' hj)
  keeps n k hk := by
    obtain ⟨i, hi⟩ := (Log.get_sup c n k).mp hk
    exact (h i).keeps n k hi

/-- Whatever the raw topic holds, the settling rule gives a well-formed k-line stream. -/
theorem settleP_valid (p d : Nat) (s : Log Record) : Valid (settleP p d s) :=
  Valid.sup _ fun k => settle_valid p d (Log.toList s k)

/-! ### How the settled series relates to the clean data -/

/-- The vendor's statements among the records, in order. -/
def feedOf (l : List Record) : List Statement :=
  l.filterMap fun r => match r with
    | .said st => some st
    | .mark _ => none

theorem feedOf_said (l : List Record) (st : Statement) : feedOf (l ++ [.said st]) = feedOf l ++ [st] := by
  simp [feedOf, List.filterMap_append]

theorem feedOf_mark (l : List Record) (t : Nat) : feedOf (l ++ [.mark t]) = feedOf l := by
  simp [feedOf, List.filterMap_append]

theorem mem_feedOf {l : List Record} {st : Statement} : st ∈ feedOf l ↔ Record.said st ∈ l := by
  unfold feedOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | said st' => cases h; exact hr
    | mark _ => cases h
  · intro h
    exact ⟨_, h, rfl⟩

/-- The vendor says nothing of a window once a watermark due for it has been read: of no statement read
once its window had begun is a watermark read before it due. A statement read before its window began
is no word, so it is no late word either, as `LateWord` (below) has it too; the two agree
(`noLateWord_iff`). -/
def NoLateWord (p d : Nat) (l : List Record) : Prop :=
  ∀ (i j t : Nat) (st : Statement), i < j → l[i]? = some (Record.mark t) →
    l[j]? = some (Record.said st) → st.begun = true → t < due p d st.bar

/-- The raw topic is on time: the vendor says nothing of a window once it has settled, and every window
it speaks of settles. -/
structure OnTime (p d : Nat) (l : List Record) : Prop where
  /-- nothing is said of a window, once begun, after a watermark due for it has been read -/
  noLateWord : NoLateWord p d l
  /-- a watermark due for every window spoken of, by a statement read once it had begun, is read -/
  settles : ∀ st, Record.said st ∈ l → st.begun = true → ∃ t, Record.mark t ∈ l ∧ due p d st.bar ≤ t

/-- What the settled series of what has been read is, in terms of the vendor's last words. -/
structure Settling.Inv (p d : Nat) (pre : List Record) (σ : Settling) : Prop where
  markOf : σ.mark = 0 ∨ Record.mark σ.mark ∈ pre
  markGe : ∀ t, Record.mark t ∈ pre → t ≤ σ.mark
  pending : ∀ b, b ∈ σ.pending ↔ b ∈ lastWords (feedOf pre) ∧ σ.mark < due p d b
  out : ∀ b, (∃ (i : Nat) (k : KLine), σ.out[i]? = some k ∧ barOf k = b) ↔
    b ∈ lastWords (feedOf pre) ∧ (b.kline 0).Keeps ∧ due p d b ≤ σ.mark

theorem inv_init (p d : Nat) : Settling.init.Inv p d [] where
  markOf := Or.inl rfl
  markGe _ h := by cases h
  pending b := by simp [Settling.init, feedOf, lastWords]
  out b := by
    constructor
    · rintro ⟨i, k, h, _⟩; cases h
    · rintro ⟨h, _⟩; simp [feedOf, lastWords] at h

theorem due_ne_of_date {p d : Nat} {a b : Bar} (h : due p d a ≠ due p d b) : a.date ≠ b.date := by
  intro hd; unfold due at h; rw [hd] at h; exact h rfl

theorem inv_step_said {p d : Nat} (hp : 0 < p) {pre : List Record} {σ : Settling}
    (h : σ.Inv p d pre) (st : Statement)
    (hlate : st.begun = true → ∀ t, Record.mark t ∈ pre → t < due p d st.bar) :
    (σ.step p d (.said st)).Inv p d (pre ++ [.said st]) := by
  have hmarkOf : σ.mark = 0 ∨ Record.mark σ.mark ∈ pre ++ [.said st] := by
    rcases h.markOf with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (List.mem_append_left _ hm)
  have hmarkGe : ∀ t, Record.mark t ∈ pre ++ [.said st] → t ≤ σ.mark := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.markGe t ht
    · simp at ht
  by_cases hb : st.begun = true
  · have hlt : σ.mark < due p d st.bar := by
      rcases h.markOf with h0 | hm
      · rw [h0]; unfold due; omega
      · exact hlate hb _ hm
    simp only [Settling.step, hb, hlt, and_self, ↓reduceIte]
    refine ⟨hmarkOf, hmarkGe, fun b => ?_, fun b => ?_⟩
    · show b ∈ st.bar :: σ.pending.filter _ ↔ _
      rw [feedOf_said, mem_lastWords_snoc, List.mem_cons, List.mem_filter, h.pending]
      simp only [bne_iff_ne, ne_eq, hb, true_and, true_implies]
      constructor
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨Or.inl rfl, hlt⟩
        · exact ⟨Or.inr ⟨h1, fun hd => h3 hd.symm⟩, h2⟩
      · rintro ⟨h1 | ⟨h1, h3⟩, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr ⟨⟨h1, h2⟩, fun hd => h3 hd.symm⟩
    · show (∃ (i : Nat) (k : KLine), σ.out[i]? = some k ∧ barOf k = b) ↔ _
      rw [h.out, feedOf_said, mem_lastWords_snoc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hne : st.bar.date ≠ b.date :=
          Ne.symm (due_ne_of_date (p := p) (d := d) (by omega))
        exact ⟨Or.inr ⟨h1, fun _ => hne⟩, h2, h3⟩
      · rintro ⟨⟨_, h1⟩ | ⟨h1, _⟩, h2, h3⟩
        · subst h1; exact absurd (show due p d st.bar ≤ σ.mark from h3) (Nat.not_le.mpr hlt)
        · exact ⟨h1, h2, h3⟩
  · simp only [Settling.step, hb]
    have hsame : ∀ b, b ∈ lastWords (feedOf (pre ++ [.said st])) ↔ b ∈ lastWords (feedOf pre) := by
      intro b
      rw [feedOf_said, mem_lastWords_snoc]
      simp [hb]
    refine ⟨hmarkOf, hmarkGe, fun b => ?_, fun b => ?_⟩
    · rw [hsame]; exact h.pending b
    · rw [hsame]; exact h.out b

theorem inv_step_mark {p d : Nat} {pre : List Record} {σ : Settling} (h : σ.Inv p d pre) (t : Nat) :
    (σ.step p d (.mark t)).Inv p d (pre ++ [.mark t]) := by
  simp only [Settling.step]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show max σ.mark t = 0 ∨ Record.mark (max σ.mark t) ∈ pre ++ [.mark t]
    rcases Nat.le_total σ.mark t with hle | hle
    · rw [Nat.max_eq_right hle]; exact Or.inr (by simp)
    · rw [Nat.max_eq_left hle]
      rcases h.markOf with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_append_left _ hm)
  · intro t' ht'
    show t' ≤ max σ.mark t
    rcases List.mem_append.mp ht' with ht' | ht'
    · exact Nat.le_trans (h.markGe t' ht') (Nat.le_max_left _ _)
    · simp at ht'; rw [ht']; exact Nat.le_max_right _ _
  · intro b
    show b ∈ σ.pending.filter _ ↔ b ∈ lastWords (feedOf (pre ++ [.mark t])) ∧ max σ.mark t < due p d b
    rw [feedOf_mark, List.mem_filter, h.pending, Nat.max_lt]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · intro b
    show (∃ i k, (σ.out ++ (settling p d t σ.pending).mapIdx fun i b => b.kline (σ.out.length + i))[i]? =
        some k ∧ barOf k = b) ↔ b ∈ lastWords (feedOf (pre ++ [.mark t])) ∧ (b.kline 0).Keeps ∧
        due p d b ≤ max σ.mark t
    rw [feedOf_mark]
    constructor
    · rintro ⟨i, k, hk, rfl⟩
      rcases get_out_mark hk with ⟨_, hk⟩ | ⟨_, b', hb', rfl⟩
      · obtain ⟨h1, h2, h3⟩ := (h.out (barOf k)).mp ⟨i, k, hk, rfl⟩
        exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_max_left _ _)⟩
      · obtain ⟨⟨hp, hdue⟩, hkeeps⟩ := mem_settling.mp (List.mem_of_getElem? hb')
        exact ⟨((h.pending b').mp hp).1, hkeeps, Nat.le_trans hdue (Nat.le_max_right _ _)⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hm : due p d b ≤ σ.mark
      · obtain ⟨i, k, hk, hb⟩ := (h.out b).mpr ⟨h1, h2, hm⟩
        exact ⟨i, k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk, hb⟩
      · have hdt : due p d b ≤ t := by
          rcases Nat.le_total σ.mark t with hle | hle
          · rw [Nat.max_eq_right hle] at h3; exact h3
          · rw [Nat.max_eq_left hle] at h3; exact absurd h3 hm
        have hmem : b ∈ settling p d t σ.pending :=
          mem_settling.mpr ⟨⟨(h.pending b).mpr ⟨h1, by omega⟩, hdt⟩, h2⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
        refine ⟨σ.out.length + j, b.kline (σ.out.length + j), ?_, rfl⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_mapIdx,
          show σ.out.length + j - σ.out.length = j by omega, hj]
        rfl

theorem inv_foldl {p d : Nat} (hp : 0 < p) (r : List Record) (pre : List Record) (σ : Settling)
    (h : σ.Inv p d pre) (hl : NoLateWord p d (pre ++ r)) :
    (r.foldl (Settling.step p d) σ).Inv p d (pre ++ r) := by
  induction r generalizing pre σ with
  | nil => simpa using h
  | cons x r ih =>
    simp only [List.foldl_cons]
    have hx : (σ.step p d x).Inv p d (pre ++ [x]) := by
      cases x with
      | said st =>
        refine inv_step_said hp h st fun hb t ht => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
        have hil := (List.getElem?_eq_some_iff.mp hi).1
        apply hl i pre.length t st hil
        · rw [List.getElem?_append_left hil]; exact hi
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · exact hb
      | mark t => exact inv_step_mark h t
    have := ih (pre ++ [x]) _ hx (by simpa using hl)
    simpa using this

/-- On a finite raw topic with no late word, the period above 0, the settled series holds exactly the vendor's
last words that keep market's rules on the windows a due watermark has been read for: the clean data
of the windows settled so far. -/
theorem settle_settled {p d : Nat} (hp : 0 < p) {l : List Record} (hl : NoLateWord p d l) (b : Bar) :
    (∃ (i : Nat) (k : KLine), (settle p d l)[i]? = some k ∧ barOf k = b) ↔
      LastWord (Log.ofList (feedOf l)) b ∧ (b.kline 0).Keeps ∧
        ∃ t, Record.mark t ∈ l ∧ due p d b ≤ t := by
  have hinv := inv_foldl hp l [] Settling.init (inv_init p d) (by simpa using hl)
  simp only [List.nil_append] at hinv
  rw [show settle p d l = (l.foldl (Settling.step p d) Settling.init).out from rfl, hinv.out,
    mem_lastWords]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases hinv.markOf with h0 | hm
    · rw [h0] at h3; unfold due at h3; omega
    · exact ⟨_, hm, h3⟩
  · rintro ⟨h1, h2, t, ht, h3⟩
    exact ⟨h1, h2, Nat.le_trans h3 (hinv.markGe t ht)⟩

/-- On a finite raw topic on time, the period above 0, the settled series is the clean data of the
vendor's feed. -/
theorem settle_clean {p d : Nat} (hp : 0 < p) {l : List Record} (h : OnTime p d l) :
    CleanOf (Log.ofList (feedOf l)) (Log.ofList (settle p d l)) where
  valid := settle_valid p d l
  last n k hk := ((settle_settled hp h.noLateWord (barOf k)).mp ⟨n, k, hk, rfl⟩).1
  complete b hb hk := by
    obtain ⟨st, hst, hbg, rfl⟩ := mem_lastWords_bar ((mem_lastWords _ _).mpr hb)
    obtain ⟨t, ht, hdue⟩ := h.settles st (mem_feedOf.mp hst) hbg
    exact (settle_settled hp h.noLateWord st.bar).mpr ⟨hb, hk, t, ht, hdue⟩

/-- The settling process, on a finite raw topic, gives the settling rule's series. -/
theorem settleP_ofList (p d : Nat) (l : List Record) :
    settleP p d (Log.ofList l) = Log.ofList (settle p d l) :=
  Log.ofPrefix_ofList _ _ l

/-- On a finite raw topic on time, the period above 0, the settling process gives the clean data of the
vendor's feed. -/
theorem settleP_clean {p d : Nat} (hp : 0 < p) {l : List Record} (h : OnTime p d l) :
    CleanOf (Log.ofList (feedOf l)) (settleP p d (Log.ofList l)) := by
  rw [settleP_ofList]
  exact settle_clean hp h

/-- On a finite raw topic on time, the period above 0, the settled series is what `construct` makes of
the vendor's feed: route 2 then gives what route 1 makes. -/
theorem settle_eq_construct {p d : Nat} (hp : 0 < p) {l : List Record} (h : OnTime p d l) :
    Log.ofList (settle p d l) = Log.ofList (construct (feedOf l)) :=
  (settle_clean hp h).unique (cleanOf_construct (feedOf l))

/-- A bar of a window already in the settled series, said again changed, read once its window had
begun, makes the settled series no longer the clean data. -/
theorem settle_late {p d : Nat} {l : List Record} {b b' : Bar} (t : Nat)
    (hin : ∃ (i : Nat) (k : KLine), (settle p d l)[i]? = some k ∧ barOf k = b) (hd : b'.date = b.date)
    (hne : b' ≠ b) (hb' : (⟨b', t⟩ : Statement).begun = true) :
    ¬ CleanOf (Log.ofList (feedOf (l ++ [.said ⟨b', t⟩])))
      (Log.ofList (settle p d (l ++ [.said ⟨b', t⟩]))) := by
  intro hc
  obtain ⟨i, k, hk, rfl⟩ := hin
  have hle : Log.ofList (settle p d l) ≤ Log.ofList (settle p d (l ++ [.said ⟨b', t⟩])) :=
    settle_extends p d l _ (Log.ofList_le_append _ _)
  have hlw := (mem_lastWords _ _).mpr (hc.last i k (hle i k hk))
  rw [feedOf_said, mem_lastWords_snoc] at hlw
  rcases hlw with ⟨_, h⟩ | ⟨_, h⟩
  · exact hne h
  · exact h hb' hd

/-- A watermark, as late as every window of a list of statements is due. -/
def bound (p d : Nat) : List Statement → Nat
  | [] => 0
  | st :: L => max (due p d st.bar) (bound p d L)

theorem le_bound {p d : Nat} {L : List Statement} {st : Statement} (h : st ∈ L) :
    due p d st.bar ≤ bound p d L := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A rule that gives the clean data of every finite raw topic on time gives a window's bar, on a finite
raw topic with no late word, only once a watermark due for its window has been read: before that, the vendor may
still say the window again, changed, and stay on time. -/
theorem correct_waits {p d : Nat} (P : Process (Log Record) (Log KLine))
    (hP : ∀ l, OnTime p d l → CleanOf (Log.ofList (feedOf l)) (P (Log.ofList l)))
    {l : List Record} (hl : NoLateWord p d l) {n : Nat} {k : KLine}
    (hk : (P (Log.ofList l)).get n = some k) :
    ∃ t, Record.mark t ∈ l ∧ due p d (barOf k) ≤ t := by
  apply Classical.byContradiction
  intro hno
  have hlt : ∀ t, Record.mark t ∈ l → t < due p d (barOf k) := fun t ht =>
    Nat.lt_of_not_le fun hle => hno ⟨t, ht, hle⟩
  obtain ⟨b', hd, hne⟩ := exists_other (barOf k)
  have hb' : (⟨b', b'.date⟩ : Statement).begun = true := by simp [Statement.begun]
  let M := bound p d (feedOf l ++ [⟨b', b'.date⟩])
  let l' := l ++ [Record.said ⟨b', b'.date⟩, Record.mark M]
  have hon : OnTime p d l' := by
    refine ⟨fun i j t st hij hi hj hbg => ?_, fun st hst _ => ?_⟩
    · by_cases hjl : j < l.length
      · rw [List.getElem?_append_left hjl] at hj
        rw [List.getElem?_append_left (by omega)] at hi
        exact hl i j t st hij hi hj hbg
      · rw [List.getElem?_append_right (by omega)] at hj
        have hj' : j - l.length = 0 := by
          match h : j - l.length with
          | 0 => rfl
          | 1 => rw [h] at hj; simp at hj
          | _ + 2 => rw [h] at hj; simp at hj
        rw [hj'] at hj
        simp at hj
        subst hj
        have hil : i < l.length := by omega
        rw [List.getElem?_append_left hil] at hi
        have := hlt t (List.mem_of_getElem? hi)
        unfold due at this ⊢
        simpa [hd] using this
    · refine ⟨M, by simp [l'], le_bound ?_⟩
      rcases List.mem_append.mp hst with hst | hst
      · exact List.mem_append_left _ (mem_feedOf.mpr hst)
      · simp at hst
        subst hst
        simp
  have hc := hP l' hon
  have hle : Log.ofList l ≤ Log.ofList l' := Log.ofList_le_append _ _
  have hlw := (mem_lastWords _ _).mpr (hc.last n k (P.mono hle n k hk))
  have hfeed : feedOf l' = feedOf l ++ [⟨b', b'.date⟩] := by
    simp [l', feedOf, List.filterMap_append]
  rw [hfeed, mem_lastWords_snoc] at hlw
  rcases hlw with ⟨_, h⟩ | ⟨_, h⟩
  · exact hne h
  · exact h hb' hd

/-- No correct rule is earlier than the settling rule. The settling process gives the clean data of
every finite raw topic on time (`settleP_clean`); and whatever a rule that does so gives on a finite raw
topic with no late word, the period above 0, the settled series of it gives too, the same k-line at the
same place. -/
theorem settle_earliest {p d : Nat} (hp : 0 < p) (P : Process (Log Record) (Log KLine))
    (hP : ∀ l, OnTime p d l → CleanOf (Log.ofList (feedOf l)) (P (Log.ofList l)))
    {l : List Record} (hl : NoLateWord p d l) {n : Nat} {k : KLine}
    (hk : (P (Log.ofList l)).get n = some k) : (Log.ofList (settle p d l)).get n = some k := by
  obtain ⟨t, ht, hdue⟩ := correct_waits P hP hl hk
  let l'' := l ++ [Record.mark (bound p d (feedOf l))]
  have hon : OnTime p d l'' := by
    refine ⟨fun i j t' st hij hi hj hbg => ?_, fun st hst _ => ?_⟩
    · have hjl : j < l.length := by
        apply Classical.byContradiction
        intro hjl
        rw [List.getElem?_append_right (by omega)] at hj
        match h : j - l.length with
        | 0 => rw [h] at hj; simp at hj
        | _ + 1 => rw [h] at hj; simp at hj
      rw [List.getElem?_append_left hjl] at hj
      rw [List.getElem?_append_left (by omega)] at hi
      exact hl i j t' st hij hi hj hbg
    · refine ⟨bound p d (feedOf l), by simp [l''], le_bound ?_⟩
      rcases List.mem_append.mp hst with hst | hst
      · exact mem_feedOf.mpr hst
      · simp at hst
  have hc := hP l'' hon
  have hk'' := P.mono (Log.ofList_le_append l [Record.mark (bound p d (feedOf l))]) n k hk
  have hlw := hc.last n k hk''
  rw [show feedOf l'' = feedOf l from feedOf_mark l _] at hlw
  obtain ⟨i, k', hi, hbk'⟩ := (settle_settled hp hl (barOf k)).mpr
    ⟨hlw, keeps_barOf (hc.valid.keeps n k hk''), t, ht, hdue⟩
  have hsame : P (Log.ofList l'') = Log.ofList (settle p d l'') := hc.unique (settle_clean hp hon)
  rw [hsame] at hk''
  have hi'' : (Log.ofList (settle p d l'')).get i = some k' :=
    settle_extends p d l l'' (Log.ofList_le_append _ _) i k' hi
  have hin : i = n := (settle_valid p d l'').date_inj hi'' hk''
    (by rw [← barOf_date, hbk', barOf_date])
  subst hin
  rw [hi''] at hk''
  cases hk''
  exact hi

/-- On the raw topic too, a process each of whose k-lines is always the vendor's last word on its
window gives nothing. -/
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

/-- Live and final cannot both be had, whatever the delay `d`: no process gives, on every finite raw
topic, only the vendor's last words (final), and, on every finite raw topic with no late word, each
last word that keeps market's rules once a watermark due for its window has been read (live within
`d`). The settling process is live, with a period above 0 (`settle_settled`); it is final that fails. -/
theorem no_live_final (p d : Nat) (P : Process (Log Record) (Log KLine))
    (hfinal : ∀ l n k, (P (Log.ofList l)).get n = some k → LastWord (Log.ofList (feedOf l)) (barOf k))
    (hlive : ∀ l, NoLateWord p d l → ∀ b, LastWord (Log.ofList (feedOf l)) b → (b.kline 0).Keeps →
      (∃ t, Record.mark t ∈ l ∧ due p d b ≤ t) →
        ∃ n k, (P (Log.ofList l)).get n = some k ∧ barOf k = b) : False := by
  let l := [Record.said ⟨b₀, t₀⟩, Record.mark (due p d b₀)]
  have hnl : NoLateWord p d l := fun i j t st hij hi hj _ => by
    match j, hj with
    | 0, _ => omega
    | 1, hj => simp [l] at hj
    | _ + 2, hj => simp [l] at hj
  have hf : feedOf l = [⟨b₀, t₀⟩] := rfl
  have hlw : LastWord (Log.ofList (feedOf l)) b₀ := by
    rw [hf]
    exact lastWord_one b₀ t₀ (by decide)
  obtain ⟨n, k, hk, _⟩ :=
    hlive l hnl b₀ hlw ⟨by decide, by decide, by decide⟩ ⟨_, by simp [l], Nat.le_refl _⟩
  rw [final_gives_nothing_raw P hfinal l n] at hk
  cases hk

/-! ## The semi-clean series

No process gives the clean data (`no_process`, `no_process_raw`): whatever a process gives as a
window's bar, the vendor may say that window again, changed. What a process can give is each window's
bar as known at a moment the raw topic itself marks: the first watermark due for the window, at its
end plus the settling delay `d`, the first moment acquisition has read everything up to then. The
vendor's last word on a window as of that moment is its settled word (`SettledWord`); a window has one
at most (`SettledWord.unique`). The semi-clean series of a raw topic is the well-formed k-line stream
holding, of each window whose settled word keeps market's rules, that word (`SemiCleanOf`), defined, as
the clean data is, apart from any rule; a raw topic has one at most (`SemiCleanOf.unique`).

A settled word stays one as more is read (`SettledWord.mono`). With a period above 0: the settling
process gives the semi-clean series of every raw topic, finite or endless, whatever is said late
(`settleP_semiClean`), and every process that does gives what it gives (`semiClean_iff`). On a finite
raw topic on time, the semi-clean series is the clean data (`SemiCleanOf.clean`). On any finite raw
topic, a window a due watermark has been read for, of which nothing is said once begun after such a
watermark, has its settled word as its last word (`settledWord_iff_lastWord`), and so the same bar in
the semi-clean series as in the clean data (`SemiCleanOf.bar_iff`). As bars, the two differ only on
the windows not yet settled and on the windows spoken of, once begun, after a watermark due for them.
As k-lines they may differ after such a window too: a k-line's `index` is its place, and a window
first spoken of late, its last word keeping market's rules, can move the places of the windows after it
in the clean data. -/

theorem feedOf_append (a b : List Record) : feedOf (a ++ b) = feedOf a ++ feedOf b := by
  simp [feedOf, List.filterMap_append]

/-- `b` is the vendor's settled word on its window in the raw topic `r`: `r` begins with the records
`l` and then a watermark `t` due for `b`'s window, no watermark of `l` is due for it, and `b` is the
vendor's last word on its window in the statements of `l`. -/
def SettledWord (p d : Nat) (r : Log Record) (b : Bar) : Prop :=
  ∃ l t, Log.ofList (l ++ [Record.mark t]) ≤ r ∧ due p d b ≤ t ∧
    (∀ t', Record.mark t' ∈ l → t' < due p d b) ∧ LastWord (Log.ofList (feedOf l)) b

/-- Two prefixes of a raw topic, each ending at a watermark at or after `u`, with none at or after `u`
before it, are one. -/
theorem prefix_mark_unique {r : Log Record} {u t t' : Nat} {l l' : List Record}
    (h : Log.ofList (l ++ [Record.mark t]) ≤ r) (h' : Log.ofList (l' ++ [Record.mark t']) ≤ r)
    (ht : u ≤ t) (ht' : u ≤ t') (hl : ∀ s, Record.mark s ∈ l → s < u)
    (hl' : ∀ s, Record.mark s ∈ l' → s < u) : l = l' := by
  have key : ∀ {l l' : List Record} {t t' : Nat}, Log.ofList (l ++ [Record.mark t]) ≤ r →
      Log.ofList (l' ++ [Record.mark t']) ≤ r → u ≤ t → (∀ s, Record.mark s ∈ l' → s < u) →
      ¬ l.length < l'.length := by
    intro l l' t t' h h' ht hl' hlt
    have h1 : r.get l.length = some (Record.mark t) := h _ _ List.getElem?_concat_length
    have hx : (l' ++ [Record.mark t'])[l.length]? = some l'[l.length] := by
      rw [List.getElem?_append_left hlt]
      exact List.getElem?_eq_getElem hlt
    have h2 : r.get l.length = some l'[l.length] := h' _ _ hx
    rw [h1] at h2
    have hmem : Record.mark t ∈ l' := by
      rw [Option.some.inj h2]
      exact List.mem_of_getElem? (List.getElem?_eq_getElem hlt)
    exact absurd (hl' t hmem) (Nat.not_lt.mpr ht)
  have hlen : l.length = l'.length := by
    rcases Nat.lt_trichotomy l.length l'.length with hlt | heq | hgt
    · exact absurd hlt (key h h' ht hl')
    · exact heq
    · exact absurd hgt (key h' h ht' hl)
  apply List.ext_getElem?
  intro n
  by_cases hn : n < l.length
  · have hn' : n < l'.length := by omega
    have ha : (l ++ [Record.mark t])[n]? = some l[n] := by
      rw [List.getElem?_append_left hn]
      exact List.getElem?_eq_getElem hn
    have hb : (l' ++ [Record.mark t'])[n]? = some l'[n] := by
      rw [List.getElem?_append_left hn']
      exact List.getElem?_eq_getElem hn'
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn']
    exact (h _ _ ha).symm.trans (h' _ _ hb)
  · rw [List.getElem?_eq_none_iff.mpr (show l.length ≤ n by omega),
      List.getElem?_eq_none_iff.mpr (show l'.length ≤ n by omega)]

/-- A window has one settled word at most. -/
theorem SettledWord.unique {p d : Nat} {r : Log Record} {b b' : Bar} (h : SettledWord p d r b)
    (h' : SettledWord p d r b') (hd : b.date = b'.date) : b = b' := by
  obtain ⟨l, t, hle, ht, hl, hlw⟩ := h
  obtain ⟨l', t', hle', ht', hl', hlw'⟩ := h'
  have hu : due p d b' = due p d b := by unfold due; rw [hd]
  rw [hu] at ht' hl'
  obtain rfl := prefix_mark_unique hle hle' ht ht' hl hl'
  exact LastWord.unique hlw hlw' hd

/-- A settled word stays one as more is read: what is read after the first watermark due for its window
does not change it. -/
theorem SettledWord.mono {p d : Nat} {r r' : Log Record} {b : Bar} (h : SettledWord p d r b)
    (hr : r ≤ r') : SettledWord p d r' b := by
  obtain ⟨l, t, hle, ht, hl, hlw⟩ := h
  exact ⟨l, t, Poset.trans hle hr, ht, hl, hlw⟩

/-- The semi-clean series of the raw topic `r`, of period `p` and settling delay `d`: a well-formed
k-line stream each of whose k-lines is the vendor's settled word on its window, holding each settled
word that keeps market's rules. A window whose settled word breaks them has no k-line in it. -/
structure SemiCleanOf (p d : Nat) (r : Log Record) (c : Log KLine) : Prop where
  /-- it is a well-formed k-line stream -/
  valid : Valid c
  /-- each of its k-lines is the vendor's settled word on its window -/
  settled : ∀ n k, c.get n = some k → SettledWord p d r (barOf k)
  /-- each settled word that keeps market's rules is one of its k-lines -/
  complete : ∀ b, SettledWord p d r b → (b.kline 0).Keeps → ∃ n k, c.get n = some k ∧ barOf k = b

/-- A raw topic has one semi-clean series at most. -/
theorem SemiCleanOf.unique {p d : Nat} {r : Log Record} {c c' : Log KLine} (h : SemiCleanOf p d r c)
    (h' : SemiCleanOf p d r c') : c = c' :=
  h.valid.eq_of_bars h'.valid
    (fun n k hk => h'.complete _ (h.settled n k hk) (keeps_barOf (h.valid.keeps n k hk)))
    (fun n k hk => h.complete _ (h'.settled n k hk) (keeps_barOf (h'.valid.keeps n k hk)))

/-! ### The settling process gives the semi-clean series -/

theorem settledWord_said {p d : Nat} (pre : List Record) (st : Statement) (b : Bar) :
    SettledWord p d (Log.ofList (pre ++ [Record.said st])) b ↔ SettledWord p d (Log.ofList pre) b := by
  constructor
  · rintro ⟨l, t, hle, ht, hl, hlw⟩
    refine ⟨l, t, ?_, ht, hl, hlw⟩
    have he := eq_append_of_ofList_le hle
    rcases List.eq_nil_or_concat ((pre ++ [Record.said st]).drop (l ++ [Record.mark t]).length) with
      h0 | ⟨D, y, hD⟩
    · rw [h0, List.append_nil] at he
      have := (List.append_inj' he rfl).2
      cases this
    · rw [hD, List.concat_eq_append, ← List.append_assoc] at he
      rw [(List.append_inj' he rfl).1]
      exact Log.ofList_le_append _ _
  · rintro ⟨l, t, hle, ht, hl, hlw⟩
    exact ⟨l, t, Poset.trans hle (Log.ofList_le_append _ _), ht, hl, hlw⟩

theorem settledWord_mark {p d : Nat} (pre : List Record) (t : Nat) (b : Bar) :
    SettledWord p d (Log.ofList (pre ++ [Record.mark t])) b ↔
      SettledWord p d (Log.ofList pre) b ∨
        (due p d b ≤ t ∧ (∀ t', Record.mark t' ∈ pre → t' < due p d b) ∧
          LastWord (Log.ofList (feedOf pre)) b) := by
  constructor
  · rintro ⟨l, t₀, hle, ht, hl, hlw⟩
    have he := eq_append_of_ofList_le hle
    rcases List.eq_nil_or_concat ((pre ++ [Record.mark t]).drop (l ++ [Record.mark t₀]).length) with
      h0 | ⟨D, y, hD⟩
    · rw [h0, List.append_nil] at he
      obtain ⟨hpl, h2⟩ := List.append_inj' he rfl
      cases h2
      subst hpl
      exact Or.inr ⟨ht, hl, hlw⟩
    · rw [hD, List.concat_eq_append, ← List.append_assoc] at he
      refine Or.inl ⟨l, t₀, ?_, ht, hl, hlw⟩
      rw [(List.append_inj' he rfl).1]
      exact Log.ofList_le_append _ _
  · rintro (⟨l, t₀, hle, ht, hl, hlw⟩ | ⟨ht, hl, hlw⟩)
    · exact ⟨l, t₀, Poset.trans hle (Log.ofList_le_append _ _), ht, hl, hlw⟩
    · exact ⟨pre, t, Poset.refl _, ht, hl, hlw⟩

/-- What the settling rule's state is after the records `pre`, whatever is said late: its greatest
watermark; the last word so far on each window its greatest watermark is not due for; and the settled
words of `pre` that keep market's rules. -/
structure Settling.Semi (p d : Nat) (pre : List Record) (σ : Settling) : Prop where
  /-- its watermark is 0 or one of `pre`'s -/
  markOf : σ.mark = 0 ∨ Record.mark σ.mark ∈ pre
  /-- and no watermark of `pre` is above it -/
  markGe : ∀ t, Record.mark t ∈ pre → t ≤ σ.mark
  /-- its pending bars are the last words so far on the windows its watermark is not due for -/
  pending : ∀ b, b ∈ σ.pending ↔ σ.mark < due p d b ∧ LastWord (Log.ofList (feedOf pre)) b
  /-- its settled series holds the settled words of `pre` that keep market's rules -/
  out : ∀ b, (∃ (i : Nat) (k : KLine), σ.out[i]? = some k ∧ barOf k = b) ↔
    SettledWord p d (Log.ofList pre) b ∧ (b.kline 0).Keeps

theorem semi_init (p d : Nat) : Settling.init.Semi p d [] where
  markOf := Or.inl rfl
  markGe _ h := by cases h
  pending b := by
    constructor
    · intro h
      cases h
    · rintro ⟨_, n, st, hst, _⟩
      cases hst
  out b := by
    constructor
    · rintro ⟨i, k, h, _⟩
      cases h
    · rintro ⟨⟨l, t, hle, _⟩, _⟩
      have := hle l.length (Record.mark t) List.getElem?_concat_length
      cases this

theorem Settling.Semi.mark_lt {p d : Nat} (hp : 0 < p) {pre : List Record} {σ : Settling}
    (h : σ.Semi p d pre) (b : Bar) :
    σ.mark < due p d b ↔ ∀ t, Record.mark t ∈ pre → t < due p d b := by
  constructor
  · intro hlt t ht
    exact Nat.lt_of_le_of_lt (h.markGe t ht) hlt
  · intro hall
    rcases h.markOf with h0 | hm
    · rw [h0]; unfold due; omega
    · exact hall _ hm

theorem semi_step_said {p d : Nat} {pre : List Record} {σ : Settling} (h : σ.Semi p d pre)
    (st : Statement) : (σ.step p d (.said st)).Semi p d (pre ++ [.said st]) := by
  have hmarkOf : σ.mark = 0 ∨ Record.mark σ.mark ∈ pre ++ [.said st] := by
    rcases h.markOf with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (List.mem_append_left _ hm)
  have hmarkGe : ∀ t, Record.mark t ∈ pre ++ [.said st] → t ≤ σ.mark := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.markGe t ht
    · simp at ht
  by_cases hacc : st.begun = true ∧ σ.mark < due p d st.bar
  · have hσ : σ.step p d (.said st) =
        { σ with pending := st.bar :: σ.pending.filter fun b => b.date != st.bar.date } := by
      simp only [Settling.step]
      exact ite_eq_left hacc
    rw [hσ]
    refine ⟨hmarkOf, hmarkGe, fun b => ?_, fun b => ?_⟩
    · show b ∈ st.bar :: σ.pending.filter _ ↔
        σ.mark < due p d b ∧ LastWord (Log.ofList (feedOf (pre ++ [.said st]))) b
      rw [feedOf_said, lastWord_snoc_iff, List.mem_cons, List.mem_filter, h.pending]
      simp only [bne_iff_ne, ne_eq, hacc.1, true_and, true_implies]
      constructor
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨hacc.2, Or.inl rfl⟩
        · exact ⟨h1, Or.inr ⟨h2, fun hd => h3 hd.symm⟩⟩
      · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
        · exact Or.inl h2.symm
        · exact Or.inr ⟨⟨h1, h2⟩, fun hd => h3 hd.symm⟩
    · show (∃ (i : Nat) (k : KLine), σ.out[i]? = some k ∧ barOf k = b) ↔
        SettledWord p d (Log.ofList (pre ++ [.said st])) b ∧ (b.kline 0).Keeps
      rw [settledWord_said]
      exact h.out b
  · have hσ : σ.step p d (.said st) = σ := by
      simp only [Settling.step]
      exact ite_eq_right hacc
    rw [hσ]
    refine ⟨hmarkOf, hmarkGe, fun b => ?_, fun b => ?_⟩
    · rw [h.pending, feedOf_said, lastWord_snoc_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, Or.inr ⟨h2, fun hb hd => hacc ⟨hb, ?_⟩⟩⟩
        unfold due at h1 ⊢
        rw [hd]
        exact h1
      · rintro ⟨h1, ⟨hb, rfl⟩ | ⟨h2, _⟩⟩
        · exact (hacc ⟨hb, h1⟩).elim
        · exact ⟨h1, h2⟩
    · rw [settledWord_said]
      exact h.out b

theorem semi_step_mark {p d : Nat} (hp : 0 < p) {pre : List Record} {σ : Settling}
    (h : σ.Semi p d pre) (t : Nat) : (σ.step p d (.mark t)).Semi p d (pre ++ [.mark t]) := by
  simp only [Settling.step]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show max σ.mark t = 0 ∨ Record.mark (max σ.mark t) ∈ pre ++ [.mark t]
    rcases Nat.le_total σ.mark t with hle | hle
    · rw [Nat.max_eq_right hle]; exact Or.inr (by simp)
    · rw [Nat.max_eq_left hle]
      rcases h.markOf with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_append_left _ hm)
  · intro t' ht'
    show t' ≤ max σ.mark t
    rcases List.mem_append.mp ht' with ht' | ht'
    · exact Nat.le_trans (h.markGe t' ht') (Nat.le_max_left _ _)
    · simp at ht'; rw [ht']; exact Nat.le_max_right _ _
  · intro b
    show b ∈ σ.pending.filter _ ↔
      max σ.mark t < due p d b ∧ LastWord (Log.ofList (feedOf (pre ++ [.mark t]))) b
    rw [feedOf_mark, List.mem_filter, h.pending, Nat.max_lt]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · intro b
    show (∃ i k, (σ.out ++ (settling p d t σ.pending).mapIdx fun i b => b.kline (σ.out.length + i))[i]? =
        some k ∧ barOf k = b) ↔ SettledWord p d (Log.ofList (pre ++ [.mark t])) b ∧ (b.kline 0).Keeps
    rw [settledWord_mark]
    constructor
    · rintro ⟨i, k, hk, rfl⟩
      rcases get_out_mark hk with ⟨_, hk⟩ | ⟨_, b', hb', rfl⟩
      · obtain ⟨h1, h2⟩ := (h.out (barOf k)).mp ⟨i, k, hk, rfl⟩
        exact ⟨Or.inl h1, h2⟩
      · obtain ⟨⟨hpend, hdue⟩, hkeeps⟩ := mem_settling.mp (List.mem_of_getElem? hb')
        obtain ⟨hlt, hlw⟩ := (h.pending b').mp hpend
        exact ⟨Or.inr ⟨hdue, (h.mark_lt hp b').mp hlt, hlw⟩, hkeeps⟩
    · rintro ⟨h1 | ⟨hdue, hl, hlw⟩, h2⟩
      · obtain ⟨i, k, hk, hb⟩ := (h.out b).mpr ⟨h1, h2⟩
        exact ⟨i, k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk, hb⟩
      · have hmem : b ∈ settling p d t σ.pending :=
          mem_settling.mpr ⟨⟨(h.pending b).mpr ⟨(h.mark_lt hp b).mpr hl, hlw⟩, hdue⟩, h2⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
        refine ⟨σ.out.length + j, b.kline (σ.out.length + j), ?_, rfl⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_mapIdx,
          show σ.out.length + j - σ.out.length = j by omega, hj]
        rfl

theorem semi_foldl {p d : Nat} (hp : 0 < p) (r : List Record) (pre : List Record) (σ : Settling)
    (h : σ.Semi p d pre) : (r.foldl (Settling.step p d) σ).Semi p d (pre ++ r) := by
  induction r generalizing pre σ with
  | nil => simpa using h
  | cons x r ih =>
    simp only [List.foldl_cons]
    have hx : (σ.step p d x).Semi p d (pre ++ [x]) := by
      cases x with
      | said st => exact semi_step_said h st
      | mark t => exact semi_step_mark hp h t
    have := ih (pre ++ [x]) _ hx
    simpa using this

/-- On a finite raw topic, the period above 0, the settling rule gives its semi-clean series, whatever
is said late. -/
theorem settle_semiClean {p d : Nat} (hp : 0 < p) (l : List Record) :
    SemiCleanOf p d (Log.ofList l) (Log.ofList (settle p d l)) := by
  have hs := semi_foldl hp l [] Settling.init (semi_init p d)
  simp only [List.nil_append] at hs
  exact {
    valid := settle_valid p d l
    settled := fun n k hk => ((hs.out (barOf k)).mp ⟨n, k, hk, rfl⟩).1
    complete := fun b hb hk => (hs.out b).mpr ⟨hb, hk⟩ }

/-- A finite list that a log begins with is the log's first messages, as many as it has. -/
theorem toList_of_ofList_le {α : Type} {r : Log α} {P : List α} (h : Log.ofList P ≤ r) :
    Log.toList r P.length = P := by
  apply List.ext_getElem?
  intro n
  rw [Log.getElem?_toList]
  split
  · next hn =>
    have hP : P[n]? = some P[n] := List.getElem?_eq_getElem hn
    rw [hP]
    exact h n _ hP
  · next hn => exact (List.getElem?_eq_none_iff.mpr (by omega)).symm

/-- The settling process gives the semi-clean series of every raw topic, finite or endless, the period
above 0, whatever is said late. -/
theorem settleP_semiClean {p d : Nat} (hp : 0 < p) (r : Log Record) :
    SemiCleanOf p d r (settleP p d r) where
  valid := settleP_valid p d r
  settled n k hk := by
    obtain ⟨K, hK⟩ := (Log.ofPrefix_get (settle p d) (settle_extends p d) r n k).mp hk
    obtain ⟨l, t, hle, ht, hl, hlw⟩ := (settle_semiClean (d := d) hp (Log.toList r K)).settled n k hK
    exact ⟨l, t, Poset.trans hle (Log.ofList_toList_le r K), ht, hl, hlw⟩
  complete b hb hk := by
    obtain ⟨l, t, hle, ht, hl, hlw⟩ := hb
    have hsw : SettledWord p d (Log.ofList (l ++ [Record.mark t])) b :=
      ⟨l, t, Poset.refl _, ht, hl, hlw⟩
    obtain ⟨n, k, hk', hbk⟩ := (settle_semiClean (d := d) hp (l ++ [Record.mark t])).complete b hsw hk
    refine ⟨n, k, ?_, hbk⟩
    apply (Log.ofPrefix_get (settle p d) (settle_extends p d) r n k).mpr
    refine ⟨(l ++ [Record.mark t]).length, ?_⟩
    rw [toList_of_ofList_le hle]
    exact hk'

/-- The settling process is the one process that gives the semi-clean series of every raw topic, the
period above 0. -/
theorem semiClean_iff {p d : Nat} (hp : 0 < p) (P : Process (Log Record) (Log KLine)) :
    (∀ r, SemiCleanOf p d r (P r)) ↔ ∀ r, P r = settleP p d r :=
  ⟨fun h r => (h r).unique (settleP_semiClean hp r),
    fun h r => by rw [h r]; exact settleP_semiClean hp r⟩

/-! ### How the semi-clean series relates to the clean data -/

/-- On a finite raw topic on time, the period above 0, the semi-clean series is the clean data of the
vendor's feed. -/
theorem SemiCleanOf.clean {p d : Nat} (hp : 0 < p) {l : List Record} (h : OnTime p d l)
    {c : Log KLine} (hc : SemiCleanOf p d (Log.ofList l) c) : CleanOf (Log.ofList (feedOf l)) c := by
  rw [hc.unique (settle_semiClean hp l)]
  exact settle_clean hp h

/-- A list of records holding a watermark at or after `u` begins with records holding none, then such
a watermark. -/
theorem exists_first_mark (u : Nat) : ∀ (l : List Record), (∃ t, Record.mark t ∈ l ∧ u ≤ t) →
    ∃ l₀ t rest, l = l₀ ++ [Record.mark t] ++ rest ∧ u ≤ t ∧ ∀ t', Record.mark t' ∈ l₀ → t' < u
  | [], ⟨_, h, _⟩ => by cases h
  | x :: l, ⟨t, ht, hu⟩ => by
    by_cases hx : ∃ t₀, x = Record.mark t₀ ∧ u ≤ t₀
    · obtain ⟨t₀, rfl, hu₀⟩ := hx
      exact ⟨[], t₀, l, rfl, hu₀, fun _ h => by cases h⟩
    · have hl : ∃ t, Record.mark t ∈ l ∧ u ≤ t := by
        rcases List.mem_cons.mp ht with he | hm
        · exact (hx ⟨t, he.symm, hu⟩).elim
        · exact ⟨t, hm, hu⟩
      obtain ⟨l₀, t₁, rest, rfl, hu₁, hl₀⟩ := exists_first_mark u l hl
      refine ⟨x :: l₀, t₁, rest, rfl, hu₁, fun t' h' => ?_⟩
      rcases List.mem_cons.mp h' with he | hm
      · exact Nat.lt_of_not_le fun hle => hx ⟨t', he.symm, hle⟩
      · exact hl₀ t' hm

/-- Statements after `F`, none of them of `b`'s window and read once it had begun, leave the last word
on it as it was. -/
theorem lastWord_append_of (b : Bar) (G : List Statement) :
    ∀ (F : List Statement), (∀ st ∈ G, st.begun = true → st.bar.date ≠ b.date) →
      (LastWord (Log.ofList (F ++ G)) b ↔ LastWord (Log.ofList F) b) := by
  induction G with
  | nil => intro F _; rw [List.append_nil]
  | cons g G ih =>
    intro F hG
    have hg := hG g List.mem_cons_self
    rw [show F ++ g :: G = (F ++ [g]) ++ G by simp,
      ih (F ++ [g]) (fun st hst => hG st (List.mem_cons_of_mem _ hst)), lastWord_snoc_iff]
    constructor
    · rintro (⟨hb, hgb⟩ | ⟨h, _⟩)
      · exact (hg hb (by rw [hgb])).elim
      · exact h
    · intro h
      exact Or.inr ⟨h, hg⟩

/-- On a finite raw topic, a window a watermark due for it has been read for, of which nothing is said,
once begun, after such a watermark, has its settled word as its last word. -/
theorem settledWord_iff_lastWord {p d : Nat} {l : List Record} {b : Bar}
    (hset : ∃ t, Record.mark t ∈ l ∧ due p d b ≤ t)
    (hno : ∀ (i j t : Nat) (st : Statement), i < j → l[i]? = some (Record.mark t) → due p d b ≤ t →
      l[j]? = some (Record.said st) → st.begun = true → st.bar.date ≠ b.date) :
    SettledWord p d (Log.ofList l) b ↔ LastWord (Log.ofList (feedOf l)) b := by
  obtain ⟨l₀, t, rest, rfl, ht, hl₀⟩ := exists_first_mark (due p d b) l hset
  have hfeed : feedOf (l₀ ++ [Record.mark t] ++ rest) = feedOf l₀ ++ feedOf rest := by
    rw [feedOf_append, feedOf_append, show feedOf [Record.mark t] = [] from rfl, List.append_nil]
  have hrest : ∀ st ∈ feedOf rest, st.begun = true → st.bar.date ≠ b.date := by
    intro st hst hb
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (mem_feedOf.mp hst)
    have h1 : (l₀ ++ [Record.mark t] ++ rest)[l₀.length]? = some (Record.mark t) := by
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton]; omega)]
      exact List.getElem?_concat_length
    have h2 : (l₀ ++ [Record.mark t] ++ rest)[l₀.length + 1 + j]? = some (Record.said st) := by
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega),
        show l₀.length + 1 + j - (l₀ ++ [Record.mark t]).length = j by
          simp only [List.length_append, List.length_singleton]; omega]
      exact hj
    exact hno _ _ t st (by omega) h1 ht h2 hb
  rw [hfeed, lastWord_append_of b (feedOf rest) (feedOf l₀) hrest]
  constructor
  · rintro ⟨l₁, t₁, hle, ht₁, hl₁, hlw⟩
    have := prefix_mark_unique hle (Log.ofList_le_append (l₀ ++ [Record.mark t]) rest) ht₁ ht hl₁ hl₀
    rw [this] at hlw
    exact hlw
  · intro hlw
    exact ⟨l₀, t, Log.ofList_le_append _ _, ht, hl₀, hlw⟩

/-- On a finite raw topic, a window a watermark due for it has been read for, of which nothing is said,
once begun, after such a watermark, has the same bar in the semi-clean series as in the clean data: a
bar of that window is one of the semi-clean series' exactly when it is one of the clean data's. -/
theorem SemiCleanOf.bar_iff {p d : Nat} {l : List Record} {c c' : Log KLine} {b : Bar}
    (hc : SemiCleanOf p d (Log.ofList l) c) (hc' : CleanOf (Log.ofList (feedOf l)) c')
    (hset : ∃ t, Record.mark t ∈ l ∧ due p d b ≤ t)
    (hno : ∀ (i j t : Nat) (st : Statement), i < j → l[i]? = some (Record.mark t) → due p d b ≤ t →
      l[j]? = some (Record.said st) → st.begun = true → st.bar.date ≠ b.date) :
    (∃ n k, c.get n = some k ∧ barOf k = b) ↔ (∃ n k, c'.get n = some k ∧ barOf k = b) := by
  have hiff := settledWord_iff_lastWord hset hno
  constructor
  · rintro ⟨n, k, hk, rfl⟩
    exact hc'.complete _ (hiff.mp (hc.settled n k hk)) (keeps_barOf (hc.valid.keeps n k hk))
  · rintro ⟨n, k, hk, rfl⟩
    exact hc.complete _ (hiff.mpr (hc'.last n k hk)) (keeps_barOf (hc'.valid.keeps n k hk))

/-! ### What a larger delay gives, and what a reader of the series knows

A late word is a statement, read once its window had begun, written after a watermark due for its
window (`LateWord`). Its window has a cut, the first watermark due for it, a due watermark being read
before it, and it comes after that cut, so no settled word is taken from its record
(`LateWord.after_cut`); and a statement read once begun after its own window's cut is one
(`LateWord.of_cut`). A finite raw topic has none exactly when it has no late word as `NoLateWord`
says (`noLateWord_iff`). With a larger settling delay, a window's cut is no earlier (`cut_le`), and a
late word is a late word under every delay at or below it (`LateWord.mono`): a larger delay adds no
late word. A window dated before a k-line of the semi-clean series has had a watermark due for it
read (`SemiCleanOf.mark_before`). So which bar, if any, is its settled word does not change as more
is read (`SemiCleanOf.settled_before`), nor whether it has a k-line in the semi-clean series
(`SemiCleanOf.bar_before`). -/

/-- The record at position `j` of the raw topic `r` is a late word: a statement, read once its window
had begun, after a watermark due for its window. -/
def LateWord (p d : Nat) (r : Log Record) (j : Nat) : Prop :=
  ∃ i t st, i < j ∧ r.get i = some (Record.mark t) ∧ r.get j = some (Record.said st) ∧
    st.begun = true ∧ due p d st.bar ≤ t

/-- A late word comes after its window's cut, the first watermark due for its window: if `r` begins
with `l` and then a watermark, none of `l` due for the late word's window, the late word is after `l`.
A settled word is the last word among the statements of `l` (`SettledWord`), so none is taken from a
late word's record; its bar can still be the settled word, if the same bar was said before the cut. -/
theorem LateWord.after_cut {p d : Nat} {r : Log Record} {j : Nat} {st : Statement}
    (hj : r.get j = some (Record.said st)) (h : LateWord p d r j) {l : List Record} {t : Nat}
    (hle : Log.ofList (l ++ [Record.mark t]) ≤ r)
    (hl : ∀ s, Record.mark s ∈ l → s < due p d st.bar) : l.length < j := by
  obtain ⟨i, t', st', hij, hi, hj', _, ht'⟩ := h
  rw [hj] at hj'
  simp only [Option.some.injEq, Record.said.injEq] at hj'
  subst hj'
  apply Nat.lt_of_not_le
  intro hjl
  have hil : i < l.length := by omega
  have hx : (l ++ [Record.mark t])[i]? = some l[i] := by
    rw [List.getElem?_append_left hil]
    exact List.getElem?_eq_getElem hil
  have h2 : r.get i = some l[i] := hle _ _ hx
  rw [hi] at h2
  have hmem : Record.mark t' ∈ l := by
    rw [Option.some.inj h2]
    exact List.mem_of_getElem? (List.getElem?_eq_getElem hil)
  exact absurd (hl t' hmem) (Nat.not_lt.mpr ht')

/-- A statement read once its window had begun, after a watermark due for its window, its cut among
them, is a late word. -/
theorem LateWord.of_cut {p d : Nat} {r : Log Record} {j : Nat} {st : Statement}
    (hj : r.get j = some (Record.said st)) (hb : st.begun = true) {l : List Record} {t : Nat}
    (hle : Log.ofList (l ++ [Record.mark t]) ≤ r) (ht : due p d st.bar ≤ t) (hlj : l.length < j) :
    LateWord p d r j :=
  ⟨l.length, t, st, hlj, hle _ _ List.getElem?_concat_length, hj, hb, ht⟩

/-- A finite raw topic has no late word, as `NoLateWord` says, exactly when no record of it is a
late word. -/
theorem noLateWord_iff {p d : Nat} {l : List Record} :
    NoLateWord p d l ↔ ∀ j, ¬ LateWord p d (Log.ofList l) j := by
  constructor
  · rintro h j ⟨i, t, st, hij, hi, hj, hb, ht⟩
    exact absurd ht (Nat.not_le.mpr (h i j t st hij hi hj hb))
  · intro h i j t st hij hi hj hb
    apply Nat.lt_of_not_le
    intro ht
    exact h j ⟨i, t, st, hij, hi, hj, hb, ht⟩

/-- A late word under a settling delay is a late word under every delay at or below it. -/
theorem LateWord.mono {p d d' : Nat} (hd : d ≤ d') {r : Log Record} {j : Nat}
    (h : LateWord p d' r j) : LateWord p d r j := by
  obtain ⟨i, t, st, hij, hi, hj, hb, ht⟩ := h
  exact ⟨i, t, st, hij, hi, hj, hb, by unfold due at ht ⊢; omega⟩

/-- With a larger settling delay, a window's cut is no earlier: if `r` begins with `l` and then a
watermark, none of `l` due for `b`'s window under the delay `d`, then every watermark of `r` due for
it under a delay `d'` at or above `d` is at or after that position. -/
theorem cut_le {p d d' : Nat} (hd : d ≤ d') {r : Log Record} {b : Bar} {l l' : List Record}
    {t t' : Nat} (h : Log.ofList (l ++ [Record.mark t]) ≤ r)
    (hl : ∀ s, Record.mark s ∈ l → s < due p d b)
    (h' : Log.ofList (l' ++ [Record.mark t']) ≤ r) (ht' : due p d' b ≤ t') :
    l.length ≤ l'.length := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : r.get l'.length = some (Record.mark t') := h' _ _ List.getElem?_concat_length
  have hx : (l ++ [Record.mark t])[l'.length]? = some l[l'.length] := by
    rw [List.getElem?_append_left hlt]
    exact List.getElem?_eq_getElem hlt
  have h2 : r.get l'.length = some l[l'.length] := h _ _ hx
  rw [h1] at h2
  have hmem : Record.mark t' ∈ l := by
    rw [Option.some.inj h2]
    exact List.mem_of_getElem? (List.getElem?_eq_getElem hlt)
  have := hl t' hmem
  unfold due at this ht'
  omega

/-- A settled word in a raw topic that `r` begins is one in `r` already, once `r` holds a watermark due
for its window: the cut is no later than that watermark. -/
theorem SettledWord.of_mark {p d : Nat} {r r' : Log Record} {b : Bar} (hr : r ≤ r') {i t : Nat}
    (hi : r.get i = some (Record.mark t)) (ht : due p d b ≤ t) (h : SettledWord p d r' b) :
    SettledWord p d r b := by
  obtain ⟨l, t', hle, ht', hl, hlw⟩ := h
  have hlen : l.length ≤ i := by
    apply Nat.le_of_not_lt
    intro hlt
    have h1 : r'.get i = some (Record.mark t) := hr _ _ hi
    have hx : (l ++ [Record.mark t'])[i]? = some l[i] := by
      rw [List.getElem?_append_left hlt]
      exact List.getElem?_eq_getElem hlt
    have h2 : r'.get i = some l[i] := hle _ _ hx
    rw [h1] at h2
    have hmem : Record.mark t ∈ l := by
      rw [Option.some.inj h2]
      exact List.mem_of_getElem? (List.getElem?_eq_getElem hlt)
    exact absurd (hl t hmem) (Nat.not_lt.mpr ht)
  refine ⟨l, t', ?_, ht', hl, hlw⟩
  intro m x hm
  change (l ++ [Record.mark t'])[m]? = some x at hm
  have hm' : m < (l ++ [Record.mark t']).length := by
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none_iff.mpr hc] at hm
    cases hm
  simp only [List.length_append, List.length_singleton] at hm'
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (Log.get_ne_none_of_le hi (show m ≤ i by omega))
  have h1 : r'.get m = some y := hr _ _ hy
  have h2 : r'.get m = some x := hle _ _ hm
  rw [h1] at h2
  rw [hy, h2]

/-- A window dated before a k-line of the semi-clean series has had a watermark due for it read. -/
theorem SemiCleanOf.mark_before {p d : Nat} {r : Log Record} {c : Log KLine}
    (hc : SemiCleanOf p d r c) {n : Nat} {k : KLine} (hk : c.get n = some k) {b : Bar}
    (hb : b.date < k.date) : ∃ i t, r.get i = some (Record.mark t) ∧ due p d b ≤ t := by
  obtain ⟨l, t, hle, ht, _, _⟩ := hc.settled n k hk
  refine ⟨l.length, t, hle _ _ List.getElem?_concat_length, ?_⟩
  unfold due at ht ⊢
  rw [barOf_date] at ht
  omega

/-- Which bar, if any, is the settled word on a window dated before a k-line of the semi-clean series
does not change as more is read: a bar of that window is the settled word in a raw topic that `r`
begins exactly when it is in `r`. -/
theorem SemiCleanOf.settled_before {p d : Nat} {r r' : Log Record} {c : Log KLine}
    (hc : SemiCleanOf p d r c) {n : Nat} {k : KLine} (hk : c.get n = some k) {b : Bar}
    (hb : b.date < k.date) (hr : r ≤ r') : SettledWord p d r' b ↔ SettledWord p d r b := by
  obtain ⟨i, t, hi, ht⟩ := hc.mark_before hk hb
  exact ⟨SettledWord.of_mark hr hi ht, fun h => h.mono hr⟩

/-- Whether a window dated before a k-line of the semi-clean series has a k-line in it does not change
as more is read: a bar of that window is one of the semi-clean series' of a raw topic that `r` begins
exactly when it is one of `c`'s. -/
theorem SemiCleanOf.bar_before {p d : Nat} {r r' : Log Record} {c c' : Log KLine}
    (hc : SemiCleanOf p d r c) (hc' : SemiCleanOf p d r' c') (hr : r ≤ r') {n : Nat} {k : KLine}
    (hk : c.get n = some k) {b : Bar} (hb : b.date < k.date) :
    (∃ m k', c'.get m = some k' ∧ barOf k' = b) ↔ (∃ m k', c.get m = some k' ∧ barOf k' = b) := by
  have hiff := hc.settled_before hk hb hr
  constructor
  · rintro ⟨m, k', hk', rfl⟩
    exact hc.complete _ (hiff.mp (hc'.settled m k' hk')) (keeps_barOf (hc'.valid.keeps m k' hk'))
  · rintro ⟨m, k', hk', rfl⟩
    exact hc'.complete _ (hiff.mpr (hc.settled m k' hk')) (keeps_barOf (hc.valid.keeps m k' hk'))

/-! ## Acquisition's two parts

Acquisition has two parts, and both are acquisition's (`docs/designs/acquisition.md`, The corollary:
two routes). The online part is two processes: one writes the raw topic, the other gives the
semi-clean topic from it (`Online`). Its input is the raw topic's records, the vendor's statements as
read and the watermarks acquisition writes as it reads: that the input holds the watermarks already,
each one true, is a modelling choice, not a theorem. The offline part is a function of a snapshot of
the raw record: it makes the snapshot's clean data, one series of k-lines (`Offline`). No process does
what an offline part that meets its spec does (`Offline.Spec.not_process`), which is why acquisition
has two parts. The design's clean store keeps each snapshot's series under its snapshot; it is not
modelled here.

The clean topic is fed from a snapshot's clean data up to a line, a date: it holds the front part,
the k-lines before the first one dated at or after the line (`front`, `Offline.topic`). That front
part is the clean data of the snapshot's statements on the windows before the line
(`CleanOf.front`). The clean data reads the record by each window's last word alone
(`CleanOf.of_lastWord`): while no window before the line has its last word changed, a later snapshot
and a later line only add to the topic (`Offline.Spec.topic_grows`), a bar said again unchanged
changing nothing (`lastWord_said_again`); and the topic grows only if each k-line it holds is still
the vendor's last word and no window before one of them has gained a k-line
(`Offline.Spec.topic_grows_only`). That the topic is then made again, as a new version, is the
design's, not this definition's.

Of an acquisition that meets its spec, the two parts agree: on a raw topic on time the semi-clean
topic is the offline part's clean data (`Acquisition.Spec.semiClean_eq_clean`), and on any raw topic
they hold the same bar of a window settled and not said again after (`Acquisition.Spec.bar_iff`). -/

/-- A beginning of a well-formed k-line stream is one. -/
theorem Valid.of_le {c c' : Log KLine} (h : c ≤ c') (hv : Valid c') : Valid c where
  index n k hk := hv.index n k (h n k hk)
  ascending m n k k' hmn hm hn := hv.ascending m n k k' hmn (h m k hm) (h n k' hn)
  keeps n k hk := hv.keeps n k (h n k hk)

/-- A finite well-formed k-line stream's dates rise along its list. -/
theorem Valid.pairwise {c : List KLine} (hv : Valid (Log.ofList c)) :
    c.Pairwise (fun a b => a.date < b.date) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    hv.ascending i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- The statements of a snapshot on the windows dated before the line `T`. -/
def before (T : Nat) (l : List Statement) : List Statement :=
  l.filter fun st => decide (st.bar.date < T)

theorem mem_before {T : Nat} {l : List Statement} {st : Statement} :
    st ∈ before T l ↔ st ∈ l ∧ st.bar.date < T := by
  unfold before
  rw [List.mem_filter, decide_eq_true_eq]

/-- A bar is the vendor's last word among the statements before the line exactly when it is the
vendor's last word and its window is dated before the line. -/
theorem lastWord_before (T : Nat) (l : List Statement) (b : Bar) :
    LastWord (Log.ofList (before T l)) b ↔ LastWord (Log.ofList l) b ∧ b.date < T := by
  induction l with
  | nil =>
    constructor
    · rintro ⟨n, st, hst, _⟩; cases hst
    · rintro ⟨⟨n, st, hst, _⟩, _⟩; cases hst
  | cons st rest ih =>
    by_cases h : st.bar.date < T
    · have hb : before T (st :: rest) = st :: before T rest := by simp [before, h]
      rw [hb, lastWord_cons_iff, lastWord_cons_iff, ih]
      constructor
      · rintro (⟨hbg, rfl, hall⟩ | ⟨hl, hT⟩)
        · refine ⟨Or.inl ⟨hbg, rfl, fun st' hm hb' hd => ?_⟩, h⟩
          by_cases h' : st'.bar.date < T
          · exact hall st' (mem_before.mpr ⟨hm, h'⟩) hb' hd
          · omega
        · exact ⟨Or.inr hl, hT⟩
      · rintro ⟨⟨hbg, rfl, hall⟩ | hl, hT⟩
        · exact Or.inl ⟨hbg, rfl, fun st' hm hb' => hall st' (mem_before.mp hm).1 hb'⟩
        · exact Or.inr ⟨hl, hT⟩
    · have hb : before T (st :: rest) = before T rest := by simp [before, h]
      rw [hb, ih, lastWord_cons_iff]
      constructor
      · rintro ⟨hl, hT⟩; exact ⟨Or.inr hl, hT⟩
      · rintro ⟨⟨_, rfl, _⟩ | hl, hT⟩
        · exact absurd hT h
        · exact ⟨hl, hT⟩

/-- Statements on windows at or after the line leave the last word on each window before the line as
it was. -/
theorem lastWord_append_after {T : Nat} (l m : List Statement) (hm : ∀ st ∈ m, T ≤ st.bar.date)
    {b : Bar} (hb : b.date < T) :
    LastWord (Log.ofList (l ++ m)) b ↔ LastWord (Log.ofList l) b :=
  lastWord_append_of b m l fun st hst _ hd => by
    have := hm st hst
    omega

/-- A bar said again unchanged, the vendor's last word on its window already, leaves every last word
as it was. -/
theorem lastWord_said_again {l : List Statement} {st : Statement}
    (hst : LastWord (Log.ofList l) st.bar) (b : Bar) :
    LastWord (Log.ofList (l ++ [st])) b ↔ LastWord (Log.ofList l) b := by
  rw [lastWord_snoc_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
    · exact hst
    · exact h
  · intro h
    by_cases hb : st.begun = true
    · by_cases hd : st.bar.date = b.date
      · exact Or.inl ⟨hb, hst.unique h hd⟩
      · exact Or.inr ⟨h, fun _ => hd⟩
    · exact Or.inr ⟨h, fun hb' => absurd hb' hb⟩

/-- The clean data reads a feed by its last words alone: a feed with the same last words has the same
clean data. -/
theorem CleanOf.of_lastWord {s s' : Feed} {c : Log KLine} (hs : ∀ b, LastWord s b ↔ LastWord s' b)
    (h : CleanOf s c) : CleanOf s' c where
  valid := h.valid
  last n k hk := (hs _).mp (h.last n k hk)
  complete b hb hk := h.complete b ((hs b).mpr hb) hk

/-- The front part of a k-line series at the line `T`: its k-lines before the first one dated at or
after `T`. -/
def front (T : Nat) : List KLine → List KLine
  | [] => []
  | k :: c => if k.date < T then k :: front T c else []

/-- A series is its front part and what comes after it. -/
theorem front_append (T : Nat) (c : List KLine) : ∃ rest, c = front T c ++ rest := by
  induction c with
  | nil => exact ⟨[], rfl⟩
  | cons k c ih =>
    by_cases h : k.date < T
    · obtain ⟨rest, hr⟩ := ih
      refine ⟨rest, ?_⟩
      rw [front, ite_eq_left h, List.cons_append, ← hr]
    · refine ⟨k :: c, ?_⟩
      rw [front, ite_eq_right h, List.nil_append]

/-- The front part begins the series: each k-line of it is at its place. -/
theorem front_le (T : Nat) (c : List KLine) : Log.ofList (front T c) ≤ Log.ofList c := by
  obtain ⟨rest, hr⟩ := front_append T c
  have h := Log.ofList_le_append (front T c) rest
  rwa [← hr] at h

/-- Each k-line of the front part is dated before the line. -/
theorem front_date {T : Nat} {c : List KLine} {k : KLine} (h : k ∈ front T c) : k.date < T := by
  induction c with
  | nil => cases h
  | cons a c ih =>
    by_cases ha : a.date < T
    · rw [front, ite_eq_left ha] at h
      cases h with
      | head => exact ha
      | tail _ h => exact ih h
    · rw [front, ite_eq_right ha] at h
      cases h

/-- Of a series whose dates rise, the front part holds each k-line dated before the line, at its
place. -/
theorem front_get {T : Nat} : ∀ {c : List KLine}, c.Pairwise (fun a b => a.date < b.date) →
    ∀ {n : Nat} {k : KLine}, c[n]? = some k → k.date < T → (front T c)[n]? = some k
  | [], _, n, k, hk, _ => by cases hk
  | a :: c, hp, n, k, hk, hT => by
    obtain ⟨ha, hc⟩ := List.pairwise_cons.mp hp
    cases n with
    | zero =>
      have hak : a = k := by simpa using hk
      rw [front, ite_eq_left (hak ▸ hT)]
      exact hk
    | succ m =>
      have hm : c[m]? = some k := by simpa using hk
      rw [front, ite_eq_left (Nat.lt_trans (ha k (List.mem_of_getElem? hm)) hT)]
      simpa using front_get hc hm hT

/-- A later line's front part begins with an earlier line's. -/
theorem front_mono {T T' : Nat} (hT : T ≤ T') (c : List KLine) :
    ∃ rest, front T' c = front T c ++ rest := by
  induction c with
  | nil => exact ⟨[], rfl⟩
  | cons a c ih =>
    by_cases h : a.date < T
    · obtain ⟨rest, hr⟩ := ih
      refine ⟨rest, ?_⟩
      rw [front, ite_eq_left (Nat.lt_of_lt_of_le h hT), front, ite_eq_left h, hr, List.cons_append]
    · refine ⟨front T' (a :: c), ?_⟩
      have h0 : front T (a :: c) = [] := by rw [front, ite_eq_right h]
      rw [h0, List.nil_append]

/-- The front part of a snapshot's clean data is the clean data of the snapshot's statements on the
windows before the line. -/
theorem CleanOf.front {l : List Statement} {c : List KLine}
    (h : CleanOf (Log.ofList l) (Log.ofList c)) (T : Nat) :
    CleanOf (Log.ofList (before T l)) (Log.ofList (front T c)) where
  valid := Valid.of_le (front_le T c) h.valid
  last n k hk :=
    (lastWord_before T l (barOf k)).mpr
      ⟨h.last n k (front_le T c n k hk), front_date (List.mem_of_getElem? hk)⟩
  complete b hb hkeeps := by
    obtain ⟨hl, hT⟩ := (lastWord_before T l b).mp hb
    obtain ⟨n, k, hk, rfl⟩ := h.complete b hl hkeeps
    exact ⟨n, k, front_get h.valid.pairwise hk hT, rfl⟩

/-- Of two snapshots with the same last word on each window before the line, the clean data has the
same front part: what else the later one holds, a bar said again unchanged among it, changes
nothing. -/
theorem CleanOf.front_stands {l l' : List Statement} {c c' : List KLine} {T : Nat}
    (h : CleanOf (Log.ofList l) (Log.ofList c)) (h' : CleanOf (Log.ofList l') (Log.ofList c'))
    (hs : ∀ b, b.date < T → (LastWord (Log.ofList l') b ↔ LastWord (Log.ofList l) b)) :
    Log.ofList (CleanStream.front T c') = Log.ofList (CleanStream.front T c) :=
  (CleanOf.of_lastWord (fun b => by
    rw [lastWord_before, lastWord_before]
    exact ⟨fun ⟨hb, hT⟩ => ⟨(hs b hT).mp hb, hT⟩, fun ⟨hb, hT⟩ => ⟨(hs b hT).mpr hb, hT⟩⟩)
    (h'.front T)).unique (h.front T)

/-- Of two snapshots with the same last word on each window before the line `T`, the second's front
part at a later line `T'` only adds to the first's at `T`: it grows as a log does. -/
theorem CleanOf.front_grows {l l' : List Statement} {c c' : List KLine} {T T' : Nat}
    (h : CleanOf (Log.ofList l) (Log.ofList c)) (h' : CleanOf (Log.ofList l') (Log.ofList c'))
    (hs : ∀ b, b.date < T → (LastWord (Log.ofList l') b ↔ LastWord (Log.ofList l) b))
    (hT : T ≤ T') :
    Log.ofList (CleanStream.front T c) ≤ Log.ofList (CleanStream.front T' c') := by
  rw [← h.front_stands h' hs]
  obtain ⟨rest, hr⟩ := front_mono hT c'
  rw [hr]
  exact Log.ofList_le_append _ _

/-- If one snapshot's front part grows into another's, each k-line it holds is still the vendor's last
word in the other snapshot. -/
theorem CleanOf.front_grows_last {l' : List Statement} {c c' : List KLine} {T T' : Nat}
    (h' : CleanOf (Log.ofList l') (Log.ofList c'))
    (hle : Log.ofList (CleanStream.front T c) ≤ Log.ofList (CleanStream.front T' c'))
    {n : Nat} {k : KLine} (hk : (CleanStream.front T c)[n]? = some k) :
    LastWord (Log.ofList l') (barOf k) :=
  h'.last n k (front_le T' c' n k (hle n k hk))

/-- If one snapshot's front part grows into another's, no window before one of its k-lines has gained
a k-line: a last word of the other snapshot that keeps market's rules, dated before a k-line the front
part holds, is a last word of the first. -/
theorem CleanOf.front_grows_before {l l' : List Statement} {c c' : List KLine} {T T' : Nat}
    (h : CleanOf (Log.ofList l) (Log.ofList c)) (h' : CleanOf (Log.ofList l') (Log.ofList c'))
    (hle : Log.ofList (CleanStream.front T c) ≤ Log.ofList (CleanStream.front T' c'))
    {n : Nat} {k : KLine} (hk : (CleanStream.front T c)[n]? = some k)
    {b : Bar} (hb : LastWord (Log.ofList l') b) (hkeeps : (b.kline 0).Keeps) (hd : b.date < k.date) :
    LastWord (Log.ofList l) b := by
  obtain ⟨n', k', hk', rfl⟩ := h'.complete b hb hkeeps
  have hkc' : (Log.ofList c').get n = some k := front_le T' c' n k (hle n k hk)
  have hlt : n' < n := by
    apply Nat.lt_of_not_le
    intro hnn
    rcases Nat.lt_or_eq_of_le hnn with hlt | heq
    · have := h'.valid.ascending n n' k k' hlt hkc' hk'
      rw [barOf_date] at hd
      omega
    · subst heq
      have hkk : k = k' := Option.some.inj (hkc'.symm.trans hk')
      rw [hkk, barOf_date] at hd
      omega
  have hlen : n < (CleanStream.front T c).length := by
    apply Nat.lt_of_not_le
    intro hge
    rw [List.getElem?_eq_none hge] at hk
    cases hk
  have hk'' : (CleanStream.front T c)[n']? = some ((CleanStream.front T c)[n']'(Nat.lt_trans hlt hlen)) :=
    List.getElem?_eq_getElem _
  have hsame : (CleanStream.front T c)[n']'(Nat.lt_trans hlt hlen) = k' :=
    Option.some.inj ((front_le T' c' n' _ (hle n' _ hk'')).symm.trans hk')
  rw [hsame] at hk''
  exact h.last n' k' (front_le T c n' k' hk'')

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

/-- The online part that passes the records on and settles them. -/
noncomputable def Online.settling (p d : Nat) : Online := ⟨Process.id, settleP p d⟩

/-- Some online part meets its spec, the period above 0. -/
theorem Online.settling_spec {p d : Nat} (hp : 0 < p) : (Online.settling p d).Spec p d where
  raw _ := rfl
  semiClean r := settleP_semiClean hp r

/-- The spec fixes the semi-clean topic, the period above 0: it is what the settling process gives. -/
theorem Online.Spec.semiClean_eq {p d : Nat} (hp : 0 < p) {a : Online} (h : a.Spec p d)
    (r : Log Record) : a.semiClean r = settleP p d r := by
  have hs := h.semiClean r
  rw [h.raw r] at hs
  exact hs.unique (settleP_semiClean hp r)

/-- The spec asks of the semi-clean topic too: a bar that keeps market's rules, said once, once its
window had begun, and then settled, is in it. An online part whose semi-clean topic is empty there
meets no spec. -/
theorem Online.Spec.semiClean_has {p d : Nat} {a : Online} (h : a.Spec p d) {b : Bar}
    (hkeeps : (b.kline 0).Keeps) {t : Nat} (hb : b.date ≤ t) :
    ∃ n k, (a.semiClean (Log.ofList [Record.said ⟨b, t⟩, Record.mark (due p d b)])).get n = some k ∧
      barOf k = b := by
  have hs := h.semiClean (Log.ofList [Record.said ⟨b, t⟩, Record.mark (due p d b)])
  rw [h.raw] at hs
  refine hs.complete b ⟨[Record.said ⟨b, t⟩], due p d b, Poset.refl _, Nat.le_refl _, ?_, ?_⟩ hkeeps
  · intro t' ht'
    simp at ht'
  · exact lastWord_one b t (by simp [Statement.begun, hb])

/-- An online part that gives nothing meets no spec: its raw topic is not the records. -/
theorem Online.nothing_no_spec (p d : Nat) :
    ¬ (⟨Process.const Log.empty, Process.const Log.empty⟩ : Online).Spec p d := by
  intro h
  have h0 := congrArg (fun s => s.get 0) (h.raw (Log.ofList [Record.mark 0]))
  cases h0

/-- Acquisition's offline part: a function of a snapshot of the raw record. -/
structure Offline where
  /-- the clean data of a snapshot of the raw record, one series of k-lines -/
  clean : List Record → List KLine

/-- The offline part's spec. -/
structure Offline.Spec (a : Offline) : Prop where
  /-- what it makes of a snapshot is the clean data of the snapshot's statements -/
  clean : ∀ l, CleanOf (Log.ofList (feedOf l)) (Log.ofList (a.clean l))

/-- The offline part that makes a snapshot's clean data by `construct`. -/
def Offline.construction : Offline := ⟨fun l => construct (feedOf l)⟩

/-- Some offline part meets its spec. -/
theorem Offline.construction_spec : Offline.construction.Spec :=
  ⟨fun l => cleanOf_construct (feedOf l)⟩

/-- The spec fixes a snapshot's clean data: it is what `construct` makes of the snapshot's statements. -/
theorem Offline.Spec.clean_eq {a : Offline} (h : a.Spec) (l : List Record) :
    Log.ofList (a.clean l) = Log.ofList (construct (feedOf l)) :=
  (h.clean l).unique (cleanOf_construct (feedOf l))

/-- No process does what an offline part that meets its spec does: none gives, for every snapshot of
the raw record, the snapshot's clean data as one series of k-lines (`no_process_raw`). Nothing is said
here of a store that keeps every snapshot's series, each under its snapshot, and only grows. -/
theorem Offline.Spec.not_process {a : Offline} (h : a.Spec) :
    ¬ ∃ P : Process (Log Record) (Log KLine), ∀ l, P (Log.ofList l) = Log.ofList (a.clean l) := by
  rintro ⟨P, hP⟩
  exact no_process_raw P fun l => by rw [hP]; exact h.clean l

/-- The clean topic at the line `T`, fed from the clean data of the snapshot `l`: its front part. The
line is free here: that it is behind the snapshot, at the windows confirmed, is the design's. -/
def Offline.topic (a : Offline) (T : Nat) (l : List Record) : List KLine := front T (a.clean l)

/-- The clean topic holds the clean data of the snapshot's statements on the windows before the
line. -/
theorem Offline.Spec.topic_clean {a : Offline} (h : a.Spec) (T : Nat) (l : List Record) :
    CleanOf (Log.ofList (before T (feedOf l))) (Log.ofList (a.topic T l)) :=
  (h.clean l).front T

/-- Of two snapshots with the same last word on each window before the line `T`, the second's clean
topic at a later line `T'` only adds to the first's at `T`. -/
theorem Offline.Spec.topic_grows {a : Offline} (h : a.Spec) {T T' : Nat} (hT : T ≤ T')
    {l l' : List Record}
    (hs : ∀ b, b.date < T →
      (LastWord (Log.ofList (feedOf l')) b ↔ LastWord (Log.ofList (feedOf l)) b)) :
    Log.ofList (a.topic T l) ≤ Log.ofList (a.topic T' l') :=
  (h.clean l).front_grows (h.clean l') hs hT

/-- The clean topic grows from one snapshot to another only if each k-line it holds is still the
vendor's last word, and no window before one of its k-lines has gained a k-line. Where either fails
the topic cannot be added to: the reason a new version is made. -/
theorem Offline.Spec.topic_grows_only {a : Offline} (h : a.Spec) {T T' : Nat} {l l' : List Record}
    (hle : Log.ofList (a.topic T l) ≤ Log.ofList (a.topic T' l'))
    {n : Nat} {k : KLine} (hk : (a.topic T l)[n]? = some k) :
    LastWord (Log.ofList (feedOf l')) (barOf k) ∧
      ∀ b, LastWord (Log.ofList (feedOf l')) b → (b.kline 0).Keeps → b.date < k.date →
        LastWord (Log.ofList (feedOf l)) b :=
  ⟨(h.clean l').front_grows_last hle hk,
    fun _ hb hkeeps hd => (h.clean l).front_grows_before (h.clean l') hle hk hb hkeeps hd⟩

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

/-- Some acquisition meets its spec, the period above 0. -/
theorem Acquisition.exists_spec {p d : Nat} (hp : 0 < p) : ∃ a : Acquisition, a.Spec p d :=
  ⟨⟨Online.settling p d, Offline.construction⟩, Online.settling_spec hp, Offline.construction_spec⟩

/-- The two parts of an acquisition that meets its spec agree on a raw topic on time, the period above
0: the semi-clean topic is the clean data the offline part makes of the raw topic's records. -/
theorem Acquisition.Spec.semiClean_eq_clean {p d : Nat} (hp : 0 < p) {a : Acquisition}
    (h : a.Spec p d) {l : List Record} (hl : OnTime p d l) :
    a.online.semiClean (a.online.raw (Log.ofList l)) = Log.ofList (a.offline.clean l) := by
  have hs := h.online.semiClean (Log.ofList l)
  rw [h.online.raw] at hs ⊢
  exact (hs.clean hp hl).unique (h.offline.clean l)

/-- On any raw topic, the two parts of an acquisition that meets its spec agree on a window settled
and not said again, once begun, after a watermark due for it: the semi-clean topic holds a bar of it
exactly when the clean data the offline part makes of the raw topic's records does. -/
theorem Acquisition.Spec.bar_iff {p d : Nat} {a : Acquisition} (h : a.Spec p d) {l : List Record}
    {b : Bar} (hset : ∃ t, Record.mark t ∈ l ∧ due p d b ≤ t)
    (hno : ∀ (i j t : Nat) (st : Statement), i < j → l[i]? = some (Record.mark t) → due p d b ≤ t →
      l[j]? = some (Record.said st) → st.begun = true → st.bar.date ≠ b.date) :
    (∃ n k, (a.online.semiClean (a.online.raw (Log.ofList l))).get n = some k ∧ barOf k = b) ↔
      (∃ n k, (Log.ofList (a.offline.clean l)).get n = some k ∧ barOf k = b) := by
  have hs := h.online.semiClean (Log.ofList l)
  rw [h.online.raw] at hs ⊢
  exact hs.bar_iff (h.offline.clean l) hset hno

end CleanStream
