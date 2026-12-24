module

public import RegexRel.SourceRelation.Checked.RelationBounds
import RegexRel.RustCostedBuilderPreflightBudget

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput)
open RustAstAdapter (CheckedSet Expr)
open RustNfaArena
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition blank epsilon_effect)
open RustNfaBuilderLists (Builder concatTail concatChildren altTail altChildren)
open RustNfaBuilderBoundedRepeat (RepeatOutput requiredTracked optionalStep optionalLoop boundedRepeat)
open RustNfaBuilderUnboundedRepeat (unboundedRepeat)
open RustNfaOutgoing (intervals labels)
open SourceMatch

private def labelCount (arena : Arena) : Nat :=
  (arena.map fun row => row.transitions.length).sum

private def Grows (before after : Arena) : Prop :=
  2 * labelCount after + before.length ≤ 2 * labelCount before + after.length

private theorem Grows.refl (arena : Arena) : Grows arena arena := Nat.le_refl _

private theorem Grows.trans {first middle last : Arena}
    (left : Grows first middle) (right : Grows middle last) : Grows first last := by
  unfold Grows at *
  omega

private theorem allocation_counts {rs : Resources} {arena fresh : Arena} {id : Nat}
    (ran : allocate rs arena = some (id, fresh)) :
    fresh.length = arena.length + 1 ∧ labelCount fresh = labelCount arena := by
  unfold allocate at ran
  split at ran
  · cases ran
    simp [labelCount, blank]
  · contradiction

private theorem allocation_grows {rs : Resources} {arena fresh : Arena} {id : Nat}
    (ran : allocate rs arena = some (id, fresh)) : Grows arena fresh := by
  obtain ⟨size, labels⟩ := allocation_counts ran
  simp [Grows, size, labels]

private theorem label_count_set {arena : Arena} {id : Nat} {old : State}
    (read : readState arena id = some old) (replacement : State) :
    labelCount (arena.set id replacement) + old.transitions.length =
      labelCount arena + replacement.transitions.length := by
  induction arena generalizing id with
  | nil => simp [readState] at read
  | cons first tail ih =>
    cases id with
    | zero =>
      have same : first = old := Option.some.inj read
      subst old
      simp [labelCount, Nat.add_left_comm, Nat.add_comm]
    | succ id =>
      have exactTail : readState tail id = some old := read
      have count := ih exactTail
      change labelCount (first :: tail.set id replacement) + old.transitions.length = _
      simp only [labelCount, List.map_cons, List.sum_cons] at count ⊢
      omega

private theorem epsilon_counts {rs : Resources} {before after : Arena} {src dst : Nat}
    (ran : appendEpsilon rs before src dst = some after) :
    after.length = before.length ∧ labelCount after = labelCount before := by
  obtain ⟨old, read, _, changed, size, _⟩ := epsilon_effect ran
  have exactCount := label_count_set read {old with epsilon := old.epsilon ++ [dst]}
  rw [← changed] at exactCount
  exact ⟨size, by dsimp at exactCount; omega⟩

private theorem epsilon_grows {rs : Resources} {before after : Arena} {src dst : Nat}
    (ran : appendEpsilon rs before src dst = some after) : Grows before after := by
  obtain ⟨size, labels⟩ := epsilon_counts ran
  simp [Grows, size, labels]

private theorem transition_counts {rs : Resources} {before after : Arena} {src dst : Nat}
    {label : CheckedSet} (ran : appendTransition rs before src dst label = some after) :
    after.length = before.length ∧ labelCount after ≤ labelCount before + 1 := by
  unfold appendTransition at ran
  obtain ⟨old, read, result⟩ := Option.bind_eq_some_iff.mp ran
  split at result
  · split at result
    · cases result
      simp
    · split at result
      · cases result
        have count := label_count_set read {old with transitions := old.transitions ++ [⟨label, dst⟩]}
        simp only [List.length_append, List.length_singleton] at count
        exact ⟨List.length_set, by omega⟩
      · contradiction
  · contradiction

private theorem atom_grows {rs : Resources} {arena : Arena} {kind : RustNfaBuilderAtoms.Kind}
    {out : Nfa} (ran : RustNfaBuilderAtoms.build rs arena kind = some out) :
    Grows arena out.states := by
  unfold RustNfaBuilderAtoms.build at ran
  obtain ⟨⟨entry, first⟩, start, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨exit, pair⟩, finish, rest⟩ := Option.bind_eq_some_iff.mp rest
  have fresh := (allocation_grows start).trans (allocation_grows finish)
  cases kind with
  | disconnected =>
    have eq : some (⟨pair, entry, exit⟩ : Nfa) = some out := rest
    obtain rfl := Option.some.inj eq.symm
    exact fresh
  | epsilon =>
    obtain ⟨after, linked, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    exact fresh.trans (epsilon_grows linked)
  | label label =>
    obtain ⟨after, linked, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    have ⟨firstSize, firstCount⟩ := allocation_counts start
    have ⟨pairSize, pairCount⟩ := allocation_counts finish
    have ⟨size, count⟩ := transition_counts linked
    change 2 * labelCount after + arena.length ≤ 2 * labelCount arena + after.length
    omega

private def Charges (build : Builder) : Prop :=
  ∀ {rs arena expr out}, build rs arena expr = some out → Grows arena out.states

private theorem build_atom_grows {rs : Resources} {arena : Arena} {expr : Expr} {out : Nfa}
    (ran : RustNfaBuilderAtoms.buildAtom rs arena expr = some out) :
    Grows arena out.states := by
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp ran
  exact atom_grows built

private theorem concat_tail_grows {build : Builder} (charges : Charges build)
    {rs : Resources} (xs : List Expr) {prior out : Nfa}
    (ran : concatTail build rs prior xs = some out) : Grows prior.states out.states := by
  induction xs generalizing prior with
  | nil => obtain rfl := Option.some.inj ran; exact .refl _
  | cons head tail ih =>
    simp only [concatTail] at ran
    obtain ⟨child, built, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨linked, wire, rest⟩ := Option.bind_eq_some_iff.mp next
    exact (charges built).trans ((epsilon_grows wire).trans (ih rest))

private theorem concat_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {arena : Arena} (xs : List Expr) {out : Nfa}
    (ran : concatChildren build rs arena xs = some out) : Grows arena out.states := by
  cases xs with
  | nil => exact atom_grows (kind := .epsilon) ran
  | cons head tail =>
    obtain ⟨child, built, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (charges built).trans (concat_tail_grows charges tail rest)

private theorem alt_tail_grows {build : Builder} (charges : Charges build)
    {rs : Resources} (xs : List Expr) {prior out : Nfa}
    (ran : altTail build rs prior xs = some out) : Grows prior.states out.states := by
  induction xs generalizing prior with
  | nil => obtain rfl := Option.some.inj ran; exact .refl _
  | cons head tail ih =>
    simp only [altTail] at ran
    obtain ⟨child, built, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨entered, enter, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨left, leave, rest⟩ := Option.bind_eq_some_iff.mp next
    exact (charges built).trans ((epsilon_grows enter).trans ((epsilon_grows leave).trans (ih rest)))

private theorem alt_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {arena : Arena} (xs : List Expr) {out : Nfa}
    (ran : altChildren build rs arena xs = some out) : Grows arena out.states := by
  unfold altChildren at ran
  obtain ⟨⟨entry, first⟩, start, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨exit, pair⟩, finish, rest⟩ := Option.bind_eq_some_iff.mp rest
  exact (allocation_grows start).trans ((allocation_grows finish).trans (alt_tail_grows charges xs rest))

private theorem mandatory_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {body : Expr} {n : Nat} {prior : Nfa} {last : Option RustNfaBuilderBoundedRepeat.Fragment}
    {out : RepeatOutput} (ran : requiredTracked build rs body n prior last = some out) :
    Grows prior.states out.output.states := by
  have projection : (requiredTracked build rs body n prior last).map RepeatOutput.output = some out.output := by
    rw [ran]
    rfl
  rw [RustNfaBuilderBoundedRepeat.tracked_projection,
    RustNfaBuilderBoundedRepeat.required_loop_iterates] at projection
  exact concat_tail_grows charges _ projection

private theorem optional_step_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {body : Expr} {prior next : Nfa}
    (ran : optionalStep build rs body prior = some next) : Grows prior.states next.states := by
  unfold optionalStep at ran
  obtain ⟨⟨limit, fresh⟩, allocated, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨child, built, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨skipped, skip, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨entered, enter, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left, leave, eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj eq.symm
  exact (allocation_grows allocated).trans ((charges built).trans
    ((epsilon_grows skip).trans ((epsilon_grows enter).trans (epsilon_grows leave))))

private theorem optional_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {body : Expr} (n : Nat) {prior out : Nfa}
    (ran : optionalLoop build rs body n prior = some out) : Grows prior.states out.states := by
  induction n generalizing prior with
  | zero => obtain rfl := Option.some.inj ran; exact .refl _
  | succ n ih =>
    simp only [optionalLoop] at ran
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (optional_step_grows charges step).trans (ih rest)

private theorem bounded_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {arena : Arena} {body : Expr} {lo hi : Nat} {out : RepeatOutput}
    (ran : boundedRepeat build rs arena body lo hi = some out) : Grows arena out.output.states := by
  unfold boundedRepeat at ran
  split at ran
  · obtain ⟨initial, start, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mandatory, built, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨endGraph, finish, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    exact (atom_grows start).trans
      ((mandatory_grows charges built).trans (optional_grows charges _ finish))
  · contradiction

private theorem finish_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {body : Expr} {prior : RepeatOutput} {out : Nfa}
    (ran : RustNfaBuilderUnboundedRepeat.finish build rs body prior = some out) :
    Grows prior.output.states out.states := by
  unfold RustNfaBuilderUnboundedRepeat.finish at ran
  dsimp only at ran
  obtain ⟨⟨loopEnd, fresh⟩, allocated, rest⟩ := Option.bind_eq_some_iff.mp ran
  apply (allocation_grows allocated).trans
  cases last : prior.lastRequired with
  | some part =>
    simp only [last] at rest
    obtain ⟨exited, exit, final⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨linked, loop, eq⟩ := Option.bind_eq_some_iff.mp final
    obtain rfl := Option.some.inj eq.symm
    exact (epsilon_grows exit).trans (epsilon_grows loop)
  | none =>
    simp only [last] at rest
    obtain ⟨copy, built, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨skipped, skip, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨entered, enter, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨exited, exit, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨linked, loop, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    exact (charges built).trans ((epsilon_grows skip).trans
      ((epsilon_grows enter).trans ((epsilon_grows exit).trans (epsilon_grows loop))))

private theorem unbounded_grows {build : Builder} (charges : Charges build)
    {rs : Resources} {arena : Arena} {body : Expr} {lo : Nat} {out : Nfa}
    (ran : unboundedRepeat build rs arena body lo = some out) : Grows arena out.states := by
  unfold unboundedRepeat at ran
  obtain ⟨initial, start, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨mandatory, built, finish⟩ := Option.bind_eq_some_iff.mp rest
  exact (atom_grows start).trans
    ((mandatory_grows charges built).trans (finish_grows charges finish))

private theorem build_grows (fuel : Nat) : Charges (RustNfaCompile.build fuel) := by
  induction fuel with
  | zero => intro rs arena expr out ran; cases ran
  | succ fuel ih =>
    intro rs arena expr out ran
    simp only [RustNfaCompile.build] at ran
    split at ran
    · cases expr with
      | concat xs => exact concat_grows ih xs ran
      | alt xs => exact alt_grows ih xs ran
      | «repeat» body lo hi span =>
        cases hi with
        | none => exact unbounded_grows ih ran
        | some n =>
          obtain ⟨repeatOut, made, eq⟩ := Option.map_eq_some_iff.mp ran
          subst out
          exact bounded_grows ih made
      | empty | literal | anchorStart | anchorEnd | charSet => exact build_atom_grows ran
    · contradiction

private theorem interval_count_le {items : List CheckedSet}
    (valid : ∀ label ∈ items, labelAdmitted label = true) :
    intervals items ≤ 0x110000 * items.length := by
  induction items with
  | nil => simp [intervals]
  | cons head rest ih =>
    have first := RustCostedBuilderPreflightBudget.unicode_label_length_bound head
      (valid head List.mem_cons_self)
    have tail := ih (fun label member => valid label (List.mem_cons_of_mem _ member))
    simp only [intervals, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at tail ⊢
    omega

private theorem labels_count (arena : Arena) : (labels arena).length = labelCount arena := by
  induction arena with
  | nil => rfl
  | cons head tail ih =>
    simp only [labels, List.flatMap_cons, List.length_append, List.length_map, labelCount,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiled_intervals_le {cap : Nat} {expr : Expr} {c : RustNfaBackend.Compiled}
    (ran : compileOperand (Size.arena cap) expr = some c) :
    2 * intervals (labels c.nfa.states) ≤ 0x110000 * cap := by
  let rs := Size.arena cap
  change compileOperand rs expr = some c at ran
  unfold compileOperand at ran
  split at ran
  · cases built : RustNfaCompile.fromExpr rs expr with
    | none => simp [RustNfaBackend.compile, built] at ran
    | some graph =>
      by_cases check : checkNfa rs graph = true
      · simp [RustNfaBackend.compile, built, check] at ran
        have wf := (checkNfa_iff _ _).mp check
        have size : graph.states.length ≤ cap := wf.stateSlots
        have growth := build_grows (RustNfaCompile.plan rs.wordMax expr).depth built
        have budget : 2 * labelCount graph.states ≤ graph.states.length := by
          simpa [Grows, labelCount] using growth
        have admitted (label : CheckedSet) (member : label ∈ labels graph.states) :
            labelAdmitted label = true := by
          obtain ⟨row, present, edge, used, rfl⟩ := by
            simpa only [labels, List.mem_flatMap, List.mem_map] using member
          exact wf.labels row present edge used
        have count := interval_count_le admitted
        rw [labels_count] at count
        have bound : 2 * intervals (labels graph.states) ≤ 0x110000 * cap := by omega
        exact ran ▸ bound
      · simp [RustNfaBackend.compile, built, check] at ran
  · contradiction

/-- A consuming edge uses an atom's two fresh states, including in repeated copies.
The bound counts all normalized intervals, including labels over the Unicode range. -/
theorem intervals_le_plan {cap : Nat} {q : QueryInput} {b : Prepared}
    (ran : prepare (Size.arena cap) q = some b) :
    (Resource.intervalSizes b.query).sum ≤ 2 * cap * 2 ^ 20 := by
  cases q with
  | single a =>
    unfold prepare at ran
    obtain ⟨c, compiled, eq⟩ := Option.bind_eq_some_iff.mp ran
    have bound := compiled_intervals_le compiled
    obtain rfl := Option.some.inj eq.symm
    simp only [Resource.interval_sizes_exact, RustSearchResources.globalIntervals]
    omega
  | paired kind a d =>
    unfold prepare at ran
    obtain ⟨c, left, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨e, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    have first := compiled_intervals_le left
    have second := compiled_intervals_le right
    obtain rfl := Option.some.inj eq.symm
    simp only [Resource.interval_sizes_exact, RustSearchResources.globalIntervals]
    omega


theorem counter_product_lt {cap : Nat} {q : QueryInput} {b : Prepared}
    (small : cap ≤ 2 ^ 20) (ran : prepare (Size.arena cap) q = some b) :
    cap * (RustSearchResources.fanout b.query + 1) < 2 ^ 63 := by
  have intervalsBound := intervals_le_plan ran
  rw [Resource.interval_sizes_exact] at intervalsBound
  have total : RustSearchResources.globalIntervals b.query ≤ 2 * 2 ^ 20 * 2 ^ 20 := by
    exact intervalsBound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
  have fanoutBound : RustSearchResources.fanout b.query + 1 ≤ 2 + 2 * (2 * 2 ^ 20 * 2 ^ 20) + 1 := by
    unfold RustSearchResources.fanout
    omega
  exact (Nat.mul_le_mul small fanoutBound).trans_lt (by decide)

end RegexRel.SourceRelation.Checked.Relation42
