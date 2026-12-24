module

public import RegexRel.SourceMatch.Decision
public import RegexRel.SourceRelation.Checked.Preflight
import RegexRel.RustCostedBuilderPreflightBudget

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open MatchRelG3CliEndpoint (wordMax)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open RustAstAdapter (Expr)
open RustNfaArena (Arena NfaWF Resources Transition edgeCount labelAdmitted)
open RustNfaOutgoing (intervals labels)
open SourceMatch

private theorem row_intervals_le (edges : List Transition)
    (admitted : ∀ edge ∈ edges, labelAdmitted edge.label = true) :
    intervals (edges.map Transition.label) ≤ 0x110000 * edges.length := by
  induction edges with
  | nil => simp [intervals]
  | cons first tail ih =>
    have firstBound := RustCostedBuilderPreflightBudget.unicode_label_length_bound
      first.label (admitted first List.mem_cons_self)
    have tailBound := ih (fun edge member => admitted edge (List.mem_cons_of_mem _ member))
    simp only [intervals, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at tailBound ⊢
    omega

private theorem arena_intervals_le (rows : Arena)
    (admitted : ∀ row ∈ rows, ∀ edge ∈ row.transitions, labelAdmitted edge.label = true) :
    intervals (labels rows) ≤ 0x110000 * edgeCount rows := by
  induction rows with
  | nil => simp [labels, intervals, edgeCount]
  | cons first tail ih =>
    have firstBound := row_intervals_le first.transitions (admitted first List.mem_cons_self)
    have tailBound := ih (fun row member => admitted row (List.mem_cons_of_mem _ member))
    simp only [labels, List.flatMap_cons, intervals, List.map_append, List.sum_append,
      edgeCount, List.map_cons, List.sum_cons, Nat.mul_add] at firstBound tailBound ⊢
    omega

private theorem compiled_well_formed {rs : Resources} {expr : Expr}
    {compiled : RustNfaBackend.Compiled}
    (ran : compileOperand rs expr = some compiled) : NfaWF rs compiled.nfa := by
  unfold compileOperand at ran
  split at ran
  · cases built : RustNfaCompile.fromExpr rs expr with
    | none => simp [RustNfaBackend.compile, built] at ran
    | some graph =>
      by_cases checked : RustNfaArena.checkNfa rs graph = true
      · simp [RustNfaBackend.compile, built, checked] at ran
        have wf := (RustNfaArena.checkNfa_iff _ _).mp checked
        exact ran ▸ wf
      · simp [RustNfaBackend.compile, built, checked] at ran
  · contradiction

private theorem compiled_bounds {cap : Nat} {expr : Expr} {compiled : RustNfaBackend.Compiled}
    (ran : compileOperand (Size.arena cap) expr = some compiled) :
    compiled.nfa.states.length ≤ wordMax ∧
      intervals (labels compiled.nfa.states) ≤ 0x110000 * (2 * cap) := by
  have wf := compiled_well_formed ran
  exact ⟨wf.wordBound,
    (arena_intervals_le _ wf.labels).trans (Nat.mul_le_mul_left _ wf.edgeSlots)⟩

private theorem prepared_bounds {cap : Nat} {q : QueryInput} {b : Prepared}
    (ran : prepare (Size.arena cap) q = some b) :
    Resource.graphLengths wordMax b.query ∧
      (Resource.intervalSizes b.query).sum ≤ 0x110000 * (4 * cap) := by
  cases q with
  | single a =>
    unfold prepare at ran
    obtain ⟨c, compiled, eq⟩ := Option.bind_eq_some_iff.mp ran
    have ⟨length, intervalsBound⟩ := compiled_bounds compiled
    obtain rfl := Option.some.inj eq.symm
    simp only [Resource.graphLengths, Resource.interval_sizes_exact, RustSearchResources.globalIntervals]
    exact ⟨length, by omega⟩
  | paired k a d =>
    unfold prepare at ran
    obtain ⟨c, left, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨e, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    have ⟨leftLength, leftIntervals⟩ := compiled_bounds left
    have ⟨rightLength, rightIntervals⟩ := compiled_bounds right
    obtain rfl := Option.some.inj eq.symm
    simp only [Resource.graphLengths, Resource.interval_sizes_exact, RustSearchResources.globalIntervals]
    exact ⟨⟨leftLength, rightLength⟩, by omega⟩

/-- Bound all stored intervals in a prepared query, including a pair of graphs. -/
theorem intervals_le {cap : Nat} {q : QueryInput} {b : Prepared}
    (ran : prepare (Size.arena cap) q = some b) :
    (Resource.intervalSizes b.query).sum ≤ 0x110000 * (4 * cap) :=
  (prepared_bounds ran).2

theorem prepare_check_of_cap {cap : Nat} {q : QueryInput} {b : Prepared}
    (positive : 0 < cap) (small : cap ≤ 2 ^ 20)
    (ran : prepare (Size.arena cap) q = some b) :
    Resource.prepareCheck cap b = true := by
  obtain ⟨graphs, intervalsBound⟩ := prepared_bounds ran
  let sizes := Resource.intervalSizes b.query
  have bound : sizes.sum ≤ 0x110000 * (4 * 2 ^ 20) := by
    exact intervalsBound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small))
  have count : Resource.sumWithin ((wordMax - 3) / 2) sizes = some sizes.sum :=
    (Resource.sum_within_exact _ _ _).mpr ⟨rfl, bound.trans (by decide)⟩
  have reserve : Resource.reserveCheck wordMax cap = true :=
    (Resource.reserve_check_exact _ _).mpr ⟨positive, by unfold wordMax; omega⟩
  have divisor : 0 < 2 + 2 * sizes.sum + 1 := by omega
  have counters : cap ≤ wordMax / (2 + 2 * sizes.sum + 1) := by
    apply (Nat.le_div_iff_mul_le divisor).mpr
    exact (Nat.mul_le_mul small (show 2 + 2 * sizes.sum + 1 ≤ 2 + 2 * (0x110000 * (4 * 2 ^ 20)) + 1
      by omega)).trans (by decide)
  change (decide (Resource.graphLengths wordMax b.query) && Resource.counterCheck wordMax cap sizes) = true
  simp [Resource.counterCheck, count, graphs, reserve, counters, show 3 ≤ wordMax by decide]

theorem prepare_check {cfg : NativeConfig} {x : Request} {q : QueryInput} {sizes : Guarded.Sizes}
    {b : Prepared} (scope : Scope.Canonical cfg (Guarded.texts x)) (_ascii : cfg.alphabet = .ascii)
    (_read : Guarded.read cfg x = .ok q) (_size : Guarded.sizes cfg q = .ok sizes)
    (prepared : prepare (Size.arena cfg.cap.toNat) q = some b) :
    Resource.prepareCheck cfg.cap.toNat b = true :=
  prepare_check_of_cap scope.cap.1 scope.cap.2 prepared

theorem preflight_of_sizes {cfg : NativeConfig} {x : Request} {q : QueryInput} {sizes : Guarded.Sizes}
    (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (size : Guarded.sizes cfg q = .ok sizes) :
    Resource.preflight cfg.cap.toNat (Size.arena cfg.cap.toNat) q = true := by
  obtain ⟨b, prepared⟩ := Guarded.prepared scope.cap.2 read size
  exact (Resource.preflight_iff _ _ _).mpr ⟨b, prepared, prepare_check_of_cap scope.cap.1 scope.cap.2 prepared⟩

theorem preflight_of_scope {cfg : NativeConfig} {x : Request} {q : QueryInput} {ms : Nat}
    (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (admitted : Guarded.Admitted cfg q ms) :
    Resource.preflight cfg.cap.toNat (Size.arena cfg.cap.toNat) q = true := by
  obtain ⟨⟨sizes, size⟩, _⟩ := (Guarded.admitted_iff read ms).mp admitted
  exact preflight_of_sizes scope read size

end RegexRel.SourceRelation.Checked.Relation42
