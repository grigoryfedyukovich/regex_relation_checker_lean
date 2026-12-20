module

public import RegexRel.SourceMatch.NfaServices
public import RegexRel.MatchRelG3RawApiCompletion

/-!
# Analysis clock events

The worker receives one ordered supply. Its terminal measurement is at
the observed poll count. The validation origin follows that measurement,
regardless of the length of the unused suffix. Parse and build clocks are
started separately. A syntax rejection does not read the parsing duration.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open MatchSource (Samples nanos millis clock)
open MatchJSON (Measured)
open RustNfaMatch (Stop)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources Nfa)
open MatchRelC3Timed (Invocation)

structure Time where
  parseStart : Nat
  parseEnd : Nat
  buildStart : Nat
  buildEnd : Nat
  worker : Samples
  validationGap : Nat
  validationNs : Nat

def Time.measured (t : Time) : Measured :=
  ⟨millis (t.parseEnd - t.parseStart), millis (t.buildEnd - t.buildStart),
    millis t.validationNs, 0⟩

def Time.validationStart (t : Time) (polls : Nat) :=
  t.worker.stamps polls + t.validationGap

def Time.validationEnd (t : Time) (polls : Nat) :=
  t.validationStart polls + t.validationNs

structure Time.Valid (t : Time) (n : Nat) : Prop where
  order : t.parseStart ≤ t.parseEnd ∧ t.parseEnd ≤ t.buildStart ∧
    t.buildStart ≤ t.buildEnd ∧ t.buildEnd ≤ t.worker.start
  parse : t.parseEnd - t.parseStart < 2^64 * 1000000000
  build : t.buildEnd - t.buildStart < 2^64 * 1000000000
  validation : t.validationNs < 2^64 * 1000000000
  duration : ∀ i ≤ n, nanos t.worker i < 2^64 * 1000000000

def Time.fixed (s : Samples) (parseNs buildNs validationNs : Nat) : Time :=
  ⟨0, parseNs, parseNs, parseNs + buildNs,
    ⟨parseNs + buildNs + s.start, fun i => parseNs + buildNs + s.stamps i,
      fun _ _ h => Nat.add_le_add_left (s.ordered h) _,
      fun i => Nat.add_le_add_left (s.afterStart i) _⟩, 0, validationNs⟩

theorem Time.fixed_valid {s : Samples} {a b v n : Nat}
    (pa : a < 2^64 * 1000000000) (pb : b < 2^64 * 1000000000)
    (pv : v < 2^64 * 1000000000) (pw : ∀ i ≤ n, nanos s i < 2^64 * 1000000000) :
    (fixed s a b v).Valid n ∧
    (fixed s a b v).measured = ⟨millis a, millis b, millis v, 0⟩ ∧
    ∀ i, nanos (fixed s a b v).worker i = nanos s i := by
  have eq : ∀ i, nanos (fixed s a b v).worker i = nanos s i := by
    intro i
    simp [fixed, nanos, MatchSource.elapsed]
    omega
  refine ⟨⟨?_, ?_, ?_, pv, ?_⟩, ?_, eq⟩
  · simp [fixed]
  · simpa [fixed] using pa
  · simpa [fixed] using pb
  · intro i h
    rw [eq]
    exact pw i h
  · simp [measured, fixed]

inductive Event where
  | parseNow | parseRead | buildNow | buildRead
  | workerNow | poll | terminal | validateNow | validateRead
  deriving Repr, DecidableEq

def Time.stamp (t : Time) (n : Nat) : Event → Nat
  | .parseNow => t.parseStart
  | .parseRead => t.parseEnd
  | .buildNow => t.buildStart
  | .buildRead => t.buildEnd
  | .workerNow => t.worker.start
  | .poll => t.worker.stamps n
  | .terminal => t.worker.stamps n
  | .validateNow => t.validationStart n
  | .validateRead => t.validationEnd n

def validationEvents : Stop → List Event
  | .decided _ => [.validateNow, .validateRead]
  | _ => []

def events (n : Nat) (stop : Stop) : List Event :=
  [.parseNow, .parseRead, .buildNow, .buildRead, .workerNow] ++
    List.replicate n .poll ++ [.terminal] ++ validationEvents stop

def instants (t : Time) (n : Nat) (stop : Stop) : List Nat :=
  [t.parseStart, t.parseEnd, t.buildStart, t.buildEnd, t.worker.start] ++
    (List.range n).map t.worker.stamps ++ [t.worker.stamps n] ++
    (validationEvents stop).map (t.stamp n)

theorem validation_exact (t : Time) (n : Nat) :
    t.worker.stamps n ≤ t.validationStart n ∧ t.validationStart n ≤ t.validationEnd n ∧
    millis (t.validationEnd n - t.validationStart n) = t.measured.validationMs := by
  simp [Time.measured, Time.validationStart, Time.validationEnd]

theorem read_order (t : Time) {n : Nat} (valid : t.Valid n) (count : Nat) (stop : Stop) :
    (instants t count stop).Pairwise (· ≤ ·) := by
  have prefixSorted : [t.parseStart,t.parseEnd,t.buildStart,t.buildEnd,t.worker.start].Pairwise (· ≤ ·) := by
    obtain ⟨a,b,c,d⟩ := valid.order
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil]
    grind
  have polls : ((List.range count).map t.worker.stamps).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => t.worker.ordered (Nat.le_of_lt h))
  have last := validation_exact t count
  have post : t.worker.start ≤ t.worker.stamps count := t.worker.afterStart count
  have allEarlier : ∀ x ∈ [t.parseStart,t.parseEnd,t.buildStart,t.buildEnd,t.worker.start],
      x ≤ t.worker.start := by
    obtain ⟨a,b,c,d⟩ := valid.order
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind
  have middle : ∀ y ∈ (List.range count).map t.worker.stamps,
      t.worker.start ≤ y ∧ y ≤ t.worker.stamps count := by
    intro y member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact ⟨t.worker.afterStart i, t.worker.ordered (List.mem_range.mp hi).le⟩
  let before := [t.parseStart,t.parseEnd,t.buildStart,t.buildEnd,t.worker.start]
  let body := (List.range count).map t.worker.stamps
  have sorted : (before ++ body).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨prefixSorted,polls,fun x hx y hy =>
      (allEarlier x hx).trans (middle y hy).1⟩
  have finish : ∀ x ∈ before ++ body, x ≤ t.worker.stamps count := by
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact (allEarlier x left).trans post
    · exact (middle x right).2
  have sequence : (before ++ body ++ [t.worker.stamps count]).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨sorted, List.pairwise_singleton _ _, by
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact finish x hx⟩
  apply List.pairwise_append.mpr
  refine ⟨sequence, ?_, ?_⟩
  · cases stop <;> simp [validationEvents,Time.stamp,last.2.1]
  · intro x hx y hy
    have h : x ≤ t.worker.stamps count := by
      rcases List.mem_append.mp hx with h|h
      · exact finish x h
      · exact (List.mem_singleton.mp h).le
    cases stop <;> simp [validationEvents,Time.stamp] at hy
    rcases hy with rfl | rfl
    · exact h.trans last.1
    · exact h.trans (last.1.trans last.2.1)

def invocation (rs : Resources) (s : Samples) (cfg : NativeConfig)
    (g : Nfa) (subject : String) : Invocation :=
  ⟨g, rs.stateSlots, cfg.cap.toNat, cfg.deadline.toNat, subject, s⟩

end RegexRel.SourceMatch.Public
