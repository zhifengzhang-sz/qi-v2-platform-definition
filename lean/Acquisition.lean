import Kahn
import Contract.Market
import CleanStream

/-!
# Acquisition

Acquisition gives a working space its series from the vendor, on three topics: the raw topic, the
semi-clean topic and the clean topic (`Kind`), each named from the series' signature (`Signature`),
which the wiring holds (`lean/Wiring.lean`). Its design is `docs/designs/acquisition.md`; what its
topics hold is defined and proved in `lean/CleanStream.lean`. A working space has one acquisition, of
one series; several working spaces may work side by side, one for each (`Workspaces`,
`lean/Wiring.lean`).

Acquisition has two parts (`Acquisition`). The online part is two processes: one writes the raw
topic, the other gives the semi-clean topic from it (`Online`). Its input is the raw topic's records,
the vendor's statements as read and the watermarks acquisition writes as it reads: that the input
holds the watermarks already, each one true, is a modelling choice, not a theorem, and so is the
reading of the vendor's own form into statements before it. The offline part is a function of a
snapshot of the raw record: it makes the snapshot's clean data, one series of k-lines (`Offline`). No
process does what an offline part that meets its spec does (`Offline.Spec.not_process`), which is why
acquisition has two parts. The design's clean store keeps each snapshot's series under its snapshot,
in the database; it is not modelled here.

The clean topic is fed from a snapshot's clean data up to a line, a date: it holds the front part
(`Offline.topic`), the clean data of the snapshot's statements on the windows before the line
(`Offline.Spec.topic_clean`). While no window before the line has its last word changed, a later
snapshot and a later line only add to the topic (`Offline.Spec.topic_grows`); and the topic grows
only if each k-line it holds is still the vendor's last word and no window before one of them has
gained a k-line (`Offline.Spec.topic_grows_only`). The line is free here: that it is behind the
snapshot, at the windows confirmed, is the design's, and so is a new version of the topic, made when
what it holds has to change.

In a working space, a network of processes, the online part's processes are acquisition's, and a
version of the clean topic enters the network as an input log, which acquisition passes on (`run`,
`CleanStream.feed`): the offline part gives it from outside the network. That the clean input log is
a version the offline part makes, of a snapshot of the raw record, is a modelling choice, not a
theorem: the network does not give it. `Spec.run_clean` states what the clean topic holds given such
a version, and `Wiring.clean_topic_of_table`, given a snapshot read from the raw topic's table, that
it is a beginning of the vendor's records. Of an acquisition that meets its spec, the two parts
agree: on a raw topic on time, the period above 0, the semi-clean topic is the offline part's clean
data (`Spec.semiClean_eq_clean`), and on any raw topic they hold the same bar of a window settled
and not said again after (`Spec.bar_iff`).
-/

noncomputable section

open Kahn Market CleanStream

/-- The three topics of acquisition's series. -/
inductive Acquisition.Kind where
  /-- the vendor's records as read, statements and watermarks -/
  | raw
  /-- the raw topic's semi-clean series -/
  | semiClean
  /-- a version of the clean topic, the front part of a snapshot's clean data -/
  | clean

/-- The messages of a kind's topic: acquisition's records on the raw topic, market's k-lines on the
semi-clean and the clean topics. -/
@[reducible] def Acquisition.Kind.Msg : Acquisition.Kind → Type
  | .raw => Record
  | .semiClean => KLine
  | .clean => KLine

/-- A series' signature: what its topics' names carry. The exchange is held even where the ticker
carries it. -/
structure Acquisition.Signature where
  /-- the security: its ticker -/
  security : String
  /-- the market: a symbol -/
  market : String
  /-- the exchange: a symbol -/
  exchange : String
  /-- the source: an id (Massive, say, is a source) -/
  source : String
  /-- the k-line's period (1-minute or daily bars, say) -/
  period : String

namespace Acquisition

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

/-- What the spec asks of a snapshot of one statement: a bar that keeps market's rules, said once its
window had begun, is in the clean data of that snapshot. -/
theorem Offline.Spec.clean_has {a : Offline} (h : a.Spec) {b : Bar} (hkeeps : (b.kline 0).Keeps)
    {t : Nat} (hb : b.date ≤ t) :
    ∃ n k, (Log.ofList (a.clean [Record.said ⟨b, t⟩])).get n = some k ∧ barOf k = b :=
  (h.clean [Record.said ⟨b, t⟩]).complete b
    (lastWord_one b t (by simp [Statement.begun, hb])) hkeeps

/-- An offline part that gives nothing meets no spec: the snapshot of one statement of the sample's
bar `b₀`, which keeps market's rules, has it in its clean data. -/
theorem Offline.nothing_no_spec : ¬ (⟨fun _ => []⟩ : Offline).Spec := by
  intro h
  obtain ⟨n, k, hk, _⟩ := h.clean_has (b := b₀) ⟨by decide, by decide, by decide⟩ (Nat.le_refl t₀)
  cases hk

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

end Acquisition

open Acquisition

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

namespace Acquisition

/-- What acquisition reads in a working space: the vendor's records, and a version of the clean
topic, which the offline part gives from outside the network. -/
abbrev In := Log Record × Log KLine

/-- What acquisition writes: each kind's topic. -/
abbrev Out := ∀ κ : Kind, Log κ.Msg

/-- Acquisition in a working space, as one process: the online part's two processes on the vendor's
records, and the version of the clean topic passed on. -/
def run (a : Acquisition) : Process In Out :=
  Process.pi fun κ => match κ with
    | .raw => a.online.raw ⊚ Process.fst
    | .semiClean => a.online.semiClean ⊚ a.online.raw ⊚ Process.fst
    | .clean => feed ⊚ Process.snd

/-- The raw topic holds what the online part writes of the vendor's records. -/
theorem raw_topic (a : Acquisition) (r : Log Record) (c : Log KLine) :
    a.run (r, c) .raw = a.online.raw r :=
  rfl

/-- The semi-clean topic holds what the online part gives of its raw topic. -/
theorem semiClean_topic (a : Acquisition) (r : Log Record) (c : Log KLine) :
    a.run (r, c) .semiClean = a.online.semiClean (a.online.raw r) :=
  rfl

/-- The clean topic holds the version given, passed on. -/
theorem clean_topic (a : Acquisition) (r : Log Record) (c : Log KLine) :
    a.run (r, c) .clean = c :=
  rfl

/-- Of an acquisition that meets its spec, the raw topic is the vendor's records. -/
theorem Spec.run_raw {p d : Nat} {a : Acquisition} (h : a.Spec p d) (r : Log Record)
    (c : Log KLine) : a.run (r, c) .raw = r :=
  h.online.raw r

/-- Of an acquisition that meets its spec, the period above 0, the semi-clean topic is what the
settling process gives of the vendor's records. -/
theorem Spec.run_semiClean {p d : Nat} (hp : 0 < p) {a : Acquisition} (h : a.Spec p d)
    (r : Log Record) (c : Log KLine) : a.run (r, c) .semiClean = settleP p d r := by
  rw [semiClean_topic, h.online.raw]
  exact h.online.semiClean_eq hp r

/-- Given the version the offline part makes of a snapshot at a line, the clean topic holds the clean
data of the snapshot's statements on the windows before the line. -/
theorem Spec.run_clean {p d : Nat} {a : Acquisition} (h : a.Spec p d) (r : Log Record) {T : Nat}
    {l : List Record} : CleanOf (Log.ofList (before T (feedOf l)))
      (a.run (r, Log.ofList (a.offline.topic T l)) .clean) :=
  h.offline.topic_clean T l

/-- Given the offline part's clean data of the vendor's records, a finite raw topic on time, the
period above 0, the semi-clean topic and the clean topic are one. -/
theorem Spec.run_agree {p d : Nat} (hp : 0 < p) {a : Acquisition} (h : a.Spec p d)
    {l : List Record} (hl : OnTime p d l) :
    a.run (Log.ofList l, Log.ofList (a.offline.clean l)) .semiClean =
      a.run (Log.ofList l, Log.ofList (a.offline.clean l)) .clean :=
  h.semiClean_eq_clean hp hl

end Acquisition

end
