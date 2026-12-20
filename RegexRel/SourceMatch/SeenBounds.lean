module

public import RegexRel.SourceMatch.Seen
public import RegexRel.SourceMatch.TimedBody

/-!
# Allocation requests at the seen-table call sites

The supplied per-slot stride must cover the chosen table service's storage.
The hypothesis concerns each single allocation. It does not promise that
the allocator has sufficient free space, or bound all simultaneous storage.
The service witness uses a doubling policy. The worker checks its state cap
only on later misses, while the first key is always installed.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Seen

open MatchRelC3Timed (Invocation)
open MatchRelA4Matches (Methods)
open MatchRelC3Seen (LiveRunning)
open RustNfaMatch (Key)
open RustParserStream (currentOffset)
open RustPublicParsedMatch (sourceWord)
open Timed (drive attempt retainKey run)

def limit (x : Invocation) : Nat := min (max 1 x.cap) (x.subject.length + 1)

def Fits (stride : Nat) (x : Invocation) : Prop :=
  0 < stride ∧ stride * max 4 (2 * limit x) < 2^63

abbrev Failure := Table → Key → Bool × Table

def guarded (hash : Hash) (stride : Nat) (fail : Failure) : MatchRelC3Seen.Calls Table :=
  {calls hash with
    insert := fun t k =>
      if stride * (reserveOne hash t).capacity < 2^63 then add hash t k
      else fail t k}

/-- The guarded service is observationally identical for every choice of
oversize handler, including at seed installation. -/
def GrowthSafe (hash : Hash) (m : Methods) (x : Invocation) (stride : Nat) : Prop :=
  ∀ fail, run (guarded hash stride fail) m x = run (calls hash) m x

variable {x : Invocation} {t : Table} {stride i : Nat} {hash : Hash}

theorem insertion_bounds (fits : Fits stride x) (valid : Valid hash t)
    (room : t.rows.length + 1 ≤ limit x) (key : Key) :
    let u := (add hash t key).2
    Valid hash u ∧ u.rows.length ≤ t.rows.length + 1 ∧
    stride * t.capacity < 2^63 ∧ stride * (reserveOne hash t).capacity < 2^63 ∧
    stride * u.capacity < 2^63 ∧ (2 * t.capacity < 2^64) ∧
    ∀ fail, (guarded hash stride fail).insert t key = add hash t key := by
  have old := Nat.le_of_succ_le room
  obtain ⟨before, reserved⟩ := reserve_layout valid old fits.2
  have cap := Nat.le_mul_of_pos_left t.capacity fits.1
  have eq (fail) : (guarded hash stride fail).insert t key = add hash t key :=
    ite_eq_left reserved
  by_cases present : key ∈ project t
  · rw [add_hit valid present] at eq ⊢
    exact ⟨valid, Nat.le_succ _, before, reserved, before, by omega, eq⟩
  · obtain ⟨newValid, _, _, len, capacity⟩ := add_fresh valid present
    exact ⟨newValid, len.le, before, reserved, by rw [capacity]; exact reserved, by omega, eq⟩

theorem seed_bounds (hash : Hash) (fits : Fits stride x) (key : Key) :
    let t := (calls hash).new
    Valid hash (add hash t key).2 ∧ (add hash t key).2.rows.length ≤ 1 ∧
    ∀ fail, (guarded hash stride fail).insert t key = add hash t key := by
  have room : (calls hash).new.rows.length + 1 ≤ limit x := by
    change 1 ≤ limit x
    unfold limit
    omega
  obtain ⟨valid, count, _, _, _, _, eq⟩ :=
    insertion_bounds fits (show Valid hash (calls hash).new from (laws hash).newValid) room key
  exact ⟨valid, count, eq⟩

variable {s : LiveRunning Table} {m : Methods}

theorem admit_guard (fail : Failure) (fits : Fits stride x)
    (valid : Valid hash s.seen) (count : s.seen.rows.length ≤ i + 1)
    (live : i < x.subject.length) (ch : Scalar) (poll : Nat) (next : Key) (fuel : Nat)
    (cont : ∀ u : LiveRunning Table, Valid hash u.seen → u.seen.rows.length ≤ i + 2 →
      drive (guarded hash stride fail) m x fuel (currentOffset x.subject (i+1)) u =
      drive (calls hash) m x fuel (currentOffset x.subject (i+1)) u) :
    let off := currentOffset x.subject (i+1)
    retainKey (guarded hash stride fail) x off s ch poll next
      (drive (guarded hash stride fail) m x fuel off) =
    retainKey (calls hash) x off s ch poll next (drive (calls hash) m x fuel off) := by
  dsimp only
  unfold retainKey
  by_cases hit : has hash s.seen next = true
  · have test : (guarded hash stride fail).contains s.seen next = true := hit
    have same : (calls hash).contains s.seen next = true := hit
    rw [ite_eq_left test, ite_eq_left same]
    exact congrArg _ (cont {s with subset := next, cursor := s.cursor + 1} valid
      (count.trans (Nat.le_succ _)))
  · have test : ¬ (guarded hash stride fail).contains s.seen next = true := hit
    have same : ¬ (calls hash).contains s.seen next = true := hit
    rw [ite_eq_right test, ite_eq_right same]
    by_cases full : x.cap ≤ s.seen.rows.length
    · have a : (guarded hash stride fail).len s.seen ≥ x.cap := full
      have b : (calls hash).len s.seen ≥ x.cap := full
      rw [ite_eq_left a, ite_eq_left b]
      rfl
    · have a : ¬ (guarded hash stride fail).len s.seen ≥ x.cap := full
      have b : ¬ (calls hash).len s.seen ≥ x.cap := full
      rw [ite_eq_right a, ite_eq_right b]
      have room : s.seen.rows.length + 1 ≤ limit x := by unfold limit; omega
      obtain ⟨safe, len, _, _, _, _, eq⟩ := insertion_bounds fits valid room (copyVec next)
      dsimp only
      rw [show (guarded hash stride fail).cloneKey next = copyVec next from rfl, eq fail]
      let u := {s with subset := next, seen := (add hash s.seen (copyVec next)).2, cursor := s.cursor + 1}
      exact congrArg _ (cont u safe (len.trans (Nat.succ_le_succ count)))

theorem drive_guard (fail : Failure) (fits : Fits stride x)
    (valid : Valid hash s.seen) (count : s.seen.rows.length ≤ i + 1) (fuel : Nat) :
    drive (guarded hash stride fail) m x fuel (currentOffset x.subject i) s =
    drive (calls hash) m x fuel (currentOffset x.subject i) s := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    rw [drive, drive]
    cases word : (sourceWord x.subject).drop i with
    | nil =>
      rw [Subject.read_nil word]
      rfl
    | cons ch tail =>
      have live : i < x.subject.length := by
        have len := congrArg List.length word
        rw [List.length_drop, MatchSubjectIdentity.source_length, List.length_cons] at len
        omega
      rw [Subject.read_cons word]
      dsimp only
      unfold attempt
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact admit_guard fail fits
              (s := {s with reads := s.reads + 1, generated := (Timed.addOne s.generated).1})
              valid count live ch _ _ fuel
              (fun u safe bound => ih safe bound)

theorem growth_safe (hash : Hash) (m : Methods) (x : Invocation) (stride : Nat)
    (fits : Fits stride x) : GrowthSafe hash m x stride := by
  intro fail
  unfold run
  cases m.start x.graph x.slots with
  | none => rfl
  | some first =>
    dsimp only
    obtain ⟨safe, count, eq⟩ := seed_bounds hash fits (copyVec first)
    rw [show (guarded hash stride fail).cloneKey first = copyVec first from rfl,
      show (guarded hash stride fail).new = (calls hash).new from rfl, eq fail]
    have guardedRun := drive_guard (m := m) (i := 0)
      (s := ⟨first, (add hash (calls hash).new (copyVec first)).2, 0, 0, 0⟩)
      fail fits safe count (x.subject.length + 1)
    rw [(MatchRelA3ValidatorCalls.chars_start x.subject).1] at guardedRun
    exact guardedRun

/-- With zero cap and no input the service still needs an initial slot.
At exactly the layout ceiling the guard diverts the seed insertion. -/
theorem seed_layout_control :
    let x : Invocation := ⟨RustNfaMatch.Controls.one, 1, 0, 0, "",
      ⟨0, fun _ => 0, by intro _ _ _; exact le_refl _, fun _ => le_refl _⟩⟩
    let h : Hash := fun _ => 0
    let fail : Failure := fun t _ => (false, t)
    let inserted := fun (bytes : Nat) =>
      ((guarded h bytes fail).insert (calls h).new [0]).2.rows.length
    limit x = 1 ∧ Fits 32 x ∧ inserted 32 = 1 ∧ inserted (2^61) = 0 := by
  dsimp only [Fits]
  decide +kernel

end RegexRel.SourceMatch.Seen
