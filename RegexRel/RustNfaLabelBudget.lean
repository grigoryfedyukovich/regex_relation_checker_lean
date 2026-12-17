module

public import RegexRel.RustNfaCompile
public import RegexRel.RustSearchResources
public import RegexRel.RustQuickSortRecursiveResourceEnvelope

@[expose] public section

namespace RegexRel.RustNfaLabelBudget

open RustAstAdapter RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderLists
open RustNfaBuilderBoundedRepeat
open RustSourceCandidates (subexprs mem_subexprs_concat mem_subexprs_alt mem_subexprs_repeat)

def Fits (width : Nat) (arena : Arena) : Prop :=
  ∀ state ∈ arena, ∀ edge ∈ state.transitions, edge.label.val.length ≤ width

def Covers (width : Nat) (expr : Expr) : Prop :=
  1 ≤ width ∧ ∀ label span, Expr.charSet label span ∈ subexprs expr → label.val.length ≤ width

private theorem covers_concat {width : Nat} {items : List Expr} {span : Span}
    (whole : Covers width (.concat items span)) (child : Expr) (member : child ∈ items) :
    Covers width child :=
  ⟨whole.1, fun label span inside => whole.2 label span ((mem_subexprs_concat _ _ _).mpr (.inr ⟨child, member, inside⟩))⟩

private theorem covers_alt {width : Nat} {items : List Expr} {span : Span}
    (whole : Covers width (.alt items span)) (child : Expr) (member : child ∈ items) :
    Covers width child :=
  ⟨whole.1, fun label span inside => whole.2 label span ((mem_subexprs_alt _ _ _).mpr (.inr ⟨child, member, inside⟩))⟩

private theorem covers_repeat {width : Nat} {body : Expr} {lo : Nat} {hi : Option Nat} {span : Span}
    (whole : Covers width (.repeat body lo hi span)) : Covers width body :=
  ⟨whole.1, fun label span inside => whole.2 label span ((mem_subexprs_repeat _ _ _ _ _).mpr (.inr inside))⟩

private theorem allocation {width : Nat} {resources : Resources} {arena after : Arena} {slot : Nat}
    (fits : Fits width arena) (ran : allocate resources arena = some (slot, after)) : Fits width after := by
  unfold allocate at ran
  split at ran
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    intro state member edge inside
    rcases List.mem_append.mp member with old | new
    · exact fits state old edge inside
    · have same := List.mem_singleton.mp new
      subst state
      simp [blank] at inside
  · contradiction

private theorem set_member {arena : Arena} {slot : Nat} {state replacement : State}
    (member : state ∈ arena.set slot replacement) : state = replacement ∨ state ∈ arena := by
  induction arena generalizing slot with
  | nil => cases member
  | cons first rest ih =>
    cases slot with
    | zero =>
      simp at member
      exact member.imp_right (List.mem_cons_of_mem _)
    | succ slot =>
      change state ∈ first :: rest.set slot replacement at member
      rcases List.mem_cons.mp member with same | member
      · exact .inr (List.mem_cons.mpr (.inl same))
      · exact (ih member).imp_right (List.mem_cons_of_mem _)

private theorem epsilon {width : Nat} {resources : Resources} {arena after : Arena} {source target : Nat}
    (fits : Fits width arena) (ran : appendEpsilon resources arena source target = some after) :
    Fits width after := by
  unfold appendEpsilon at ran
  obtain ⟨old, found, written⟩ := Option.bind_eq_some_iff.mp ran
  split at written
  next _ =>
    obtain rfl := (Option.some.inj written).symm
    intro state member edge inside
    rcases set_member member with rfl | prior
    · exact fits old (List.mem_of_getElem? found) edge inside
    · exact fits state prior edge inside
  next _ => contradiction

private theorem transition {width : Nat} {resources : Resources} {arena after : Arena} {source target : Nat}
    {label : CheckedSet} (fits : Fits width arena) (size : label.val.length ≤ width)
    (ran : appendTransition resources arena source target label = some after) : Fits width after := by
  unfold appendTransition at ran
  obtain ⟨old, found, written⟩ := Option.bind_eq_some_iff.mp ran
  split at written
  next _ =>
    split at written
    next _ => exact (Option.some.inj written) ▸ fits
    next _ =>
      split at written
      next _ =>
        obtain rfl := (Option.some.inj written).symm
        intro state member edge inside
        rcases set_member member with rfl | prior
        · rcases List.mem_append.mp inside with previous | added
          · exact fits old (List.mem_of_getElem? found) edge previous
          · have same := List.mem_singleton.mp added
            simpa [same] using size
        · exact fits state prior edge inside
      next _ => contradiction
  next _ => contradiction

private theorem atom {width : Nat} {resources : Resources} {arena : Arena} {output : Nfa}
    {kind : RustNfaBuilderAtoms.Kind} (fits : Fits width arena)
    (size : ∀ label, kind = .label label → label.val.length ≤ width)
    (ran : RustNfaBuilderAtoms.build resources arena kind = some output) : Fits width output.states := by
  unfold RustNfaBuilderAtoms.build at ran
  obtain ⟨⟨start, first⟩, allocated, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨finish, second⟩, added, rest⟩ := Option.bind_eq_some_iff.mp rest
  have remains := allocation (allocation fits allocated) added
  cases kind with
  | disconnected =>
    obtain rfl := (Option.some.inj rest).symm
    exact remains
  | epsilon =>
    obtain ⟨final, attached, exactOutput⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := (Option.some.inj exactOutput).symm
    exact epsilon remains attached
  | label label =>
    obtain ⟨final, attached, exactOutput⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := (Option.some.inj exactOutput).symm
    exact transition remains (size label rfl) attached

def Child (width : Nat) (build : Builder) : Prop :=
  ∀ {resources arena expr output}, Fits width arena → Covers width expr →
    build resources arena expr = some output → Fits width output.states

private theorem concat_tail {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (exprs : List Expr) {prior output : Nfa} (fits : Fits width prior.states)
    (covers : ∀ expr ∈ exprs, Covers width expr) (ran : concatTail build resources prior exprs = some output) :
    Fits width output.states := by
  induction exprs generalizing prior with
  | nil => exact (Option.some.inj ran) ▸ fits
  | cons first rest ih =>
    rw [concatTail] at ran
    obtain ⟨fragment, built, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨linked, wired, done⟩ := Option.bind_eq_some_iff.mp later
    exact ih (epsilon (child fits (covers first (List.mem_cons_self ..)) built) wired)
      (fun expr member => covers expr (List.mem_cons_of_mem _ member)) done

private theorem concat_children {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (exprs : List Expr) {arena : Arena} {output : Nfa}
    (fits : Fits width arena) (covers : ∀ expr ∈ exprs, Covers width expr)
    (ran : concatChildren build resources arena exprs = some output) : Fits width output.states := by
  cases exprs with
  | nil =>
    rw [concatChildren] at ran
    exact atom fits (by intro label impossible; cases impossible) ran
  | cons first rest =>
    rw [concatChildren] at ran
    obtain ⟨fragment, built, later⟩ := Option.bind_eq_some_iff.mp ran
    exact concat_tail child resources rest (child fits (covers first (List.mem_cons_self ..)) built)
      (fun expr member => covers expr (List.mem_cons_of_mem _ member)) later

private theorem alt_tail {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (exprs : List Expr) {prior output : Nfa} (fits : Fits width prior.states)
    (covers : ∀ expr ∈ exprs, Covers width expr) (ran : altTail build resources prior exprs = some output) :
    Fits width output.states := by
  induction exprs generalizing prior with
  | nil => exact (Option.some.inj ran) ▸ fits
  | cons first rest ih =>
    rw [altTail] at ran
    obtain ⟨fragment, built, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨enter, wired, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨leave, ended, done⟩ := Option.bind_eq_some_iff.mp later
    exact ih (epsilon (epsilon (child fits (covers first (List.mem_cons_self ..)) built) wired) ended)
      (fun expr member => covers expr (List.mem_cons_of_mem _ member)) done

private theorem alt_children {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (exprs : List Expr) {arena : Arena} {output : Nfa}
    (fits : Fits width arena) (covers : ∀ expr ∈ exprs, Covers width expr)
    (ran : altChildren build resources arena exprs = some output) : Fits width output.states := by
  unfold altChildren at ran
  obtain ⟨⟨start, first⟩, allocated, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨finish, second⟩, added, later⟩ := Option.bind_eq_some_iff.mp rest
  exact alt_tail child resources exprs (allocation (allocation fits allocated) added) covers later

private theorem required {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (expr : Expr) (covers : Covers width expr) (count : Nat)
    {prior : Nfa} {last : Option RustNfaBuilderBoundedRepeat.Fragment} {after : RepeatOutput} (fits : Fits width prior.states)
    (ran : requiredTracked build resources expr count prior last = some after) : Fits width after.output.states := by
  have observed := tracked_projection build resources expr count prior last
  rw [ran, required_loop_iterates] at observed
  exact concat_tail child resources _ fits
    (fun expression member => ((List.mem_replicate.mp member).2.symm ▸ covers)) observed.symm

private theorem optional {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (expr : Expr) (covers : Covers width expr) (count : Nat)
    {prior after : Nfa} (fits : Fits width prior.states)
    (ran : optionalLoop build resources expr count prior = some after) : Fits width after.states := by
  induction count generalizing prior with
  | zero => exact (Option.some.inj ran) ▸ fits
  | succ count ih =>
    rw [optionalLoop] at ran
    obtain ⟨next, actual, rest⟩ := Option.bind_eq_some_iff.mp ran
    unfold optionalStep at actual
    obtain ⟨⟨finish, fresh⟩, added, later⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨fragment, built, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨skipped, skippedEdge, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨entered, enteredEdge, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨left, leftEdge, exactNext⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl := (Option.some.inj exactNext).symm
    have nextFits := child (allocation fits added) covers built
    exact ih (epsilon (epsilon (epsilon nextFits skippedEdge) enteredEdge) leftEdge) rest

private theorem bounded {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (expr : Expr) (covers : Covers width expr) (lo hi : Nat)
    {before : Arena} {after : RepeatOutput} (fits : Fits width before)
    (ran : boundedRepeat build resources before expr lo hi = some after) : Fits width after.output.states := by
  unfold boundedRepeat at ran
  split at ran
  next _ =>
    obtain ⟨initial, began, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mandatory, completed, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨output, complete, exactOutput⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl := (Option.some.inj exactOutput).symm
    have ready := atom fits (by intro label impossible; cases impossible) began
    exact optional child resources expr covers _ (required child resources expr covers lo ready completed) complete
  next _ => contradiction

private theorem unbounded {width : Nat} {build : Builder} (child : Child width build)
    (resources : Resources) (expr : Expr) (covers : Covers width expr) (lo : Nat)
    {before : Arena} {after : Nfa} (fits : Fits width before)
    (ran : RustNfaBuilderUnboundedRepeat.unboundedRepeat build resources before expr lo = some after) :
    Fits width after.states := by
  unfold RustNfaBuilderUnboundedRepeat.unboundedRepeat at ran
  obtain ⟨initial, began, later⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨mandatory, completed, later⟩ := Option.bind_eq_some_iff.mp later
  have ready := atom fits (by intro label impossible; cases impossible) began
  have fitMandatory := required child resources expr covers lo ready completed
  unfold RustNfaBuilderUnboundedRepeat.finish at later
  obtain ⟨⟨finish, fresh⟩, added, later⟩ := Option.bind_eq_some_iff.mp later
  have available := allocation fitMandatory added
  cases found : mandatory.lastRequired with
  | some last =>
    rw [found] at later
    obtain ⟨exited, left, remaining⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨linked, back, exactAfter⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := (Option.some.inj exactAfter).symm
    exact epsilon (epsilon available left) back
  | none =>
    rw [found] at later
    obtain ⟨fragment, built, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨skipped, skippedEdge, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨entered, enteredEdge, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨exited, exitedEdge, later⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨linked, back, exactAfter⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl := (Option.some.inj exactAfter).symm
    exact epsilon (epsilon (epsilon (epsilon (child available covers built) skippedEdge) enteredEdge) exitedEdge) back

private theorem atom_kind_width {expr : Expr} {width : Nat} {label : CheckedSet}
    (covers : Covers width expr) (selected : RustNfaBuilderAtoms.kindOf expr = some (.label label)) :
    label.val.length ≤ width := by
  cases expr with
  | literal atom span =>
    have same := RustNfaBuilderAtoms.Kind.label.inj (Option.some.inj selected)
    rw [← same]
    exact covers.1
  | charSet set span =>
    have same := RustNfaBuilderAtoms.Kind.label.inj (Option.some.inj selected)
    rw [← same]
    exact covers.2 set span (RustSourceCandidates.root_mem_subexprs _)
  | alt branches _ => cases branches <;> simp [RustNfaBuilderAtoms.kindOf] at selected
  | empty _ | anchorStart _ | anchorEnd _ | concat _ _ | «repeat» _ _ _ _ =>
    simp [RustNfaBuilderAtoms.kindOf] at selected

private theorem build_atom {expr : Expr} {width : Nat} {resources : Resources} {arena : Arena} {after : Nfa}
    (fits : Fits width arena) (covers : Covers width expr)
    (ran : RustNfaBuilderAtoms.buildAtom resources arena expr = some after) : Fits width after.states := by
  unfold RustNfaBuilderAtoms.buildAtom at ran
  obtain ⟨kind, selected, built⟩ := Option.bind_eq_some_iff.mp ran
  exact atom fits (fun label same => atom_kind_width covers (same ▸ selected)) built

theorem build_preserves_labels (width fuel : Nat) : Child width (RustNfaCompile.build fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ ran; contradiction
  | succ fuel ih =>
    intro resources arena expr after fits covers ran
    rw [RustNfaCompile.build.eq_def] at ran
    dsimp only at ran
    split at ran
    next _ =>
      cases expr with
      | concat parts span => exact concat_children ih resources parts fits (covers_concat covers) ran
      | alt parts span => exact alt_children ih resources parts fits (covers_alt covers) ran
      | «repeat» expr lo hi span =>
        cases hi with
        | none => exact unbounded ih resources expr (covers_repeat covers) lo fits ran
        | some hi =>
          obtain ⟨result, built, rfl⟩ := Option.map_eq_some_iff.mp ran
          exact bounded ih resources expr (covers_repeat covers) lo hi fits built
      | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => exact build_atom fits covers ran
    next _ => contradiction

theorem from_expr_labels (width : Nat) {resources : Resources} {expr : Expr} {output : Nfa}
    (covers : Covers width expr) (ran : RustNfaCompile.fromExpr resources expr = some output) :
    Fits width output.states :=
  build_preserves_labels width _ (by simp [Fits]) covers ran

private theorem row_intervals (edges : List Transition) (width : Nat)
    (bounded : ∀ edge ∈ edges, edge.label.val.length ≤ width) :
    RustNfaOutgoing.intervals (edges.map Transition.label) ≤ width * edges.length := by
  unfold RustNfaOutgoing.intervals
  induction edges with
  | nil => simp
  | cons edge rest ih =>
    have head := bounded edge (List.mem_cons_self ..)
    have tail := ih (fun other inside => bounded other (List.mem_cons_of_mem _ inside))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem arena_intervals (width : Nat) (arena : Arena) (bounded : Fits width arena) :
    RustNfaOutgoing.intervals (RustNfaOutgoing.labels arena) ≤ width * edgeCount arena := by
  induction arena with
  | nil => simp [RustNfaOutgoing.labels, RustNfaOutgoing.intervals, edgeCount]
  | cons first rest ih =>
    have head := row_intervals first.transitions width (bounded first (List.mem_cons_self ..))
    have tail := ih (fun row member => bounded row (List.mem_cons_of_mem _ member))
    unfold RustNfaOutgoing.intervals at head tail ⊢
    simp only [RustNfaOutgoing.labels, List.flatMap_cons, List.map_append, List.sum_append]
    change _ ≤ width * (first.epsilon.length + first.transitions.length + edgeCount rest)
    rw [Nat.mul_add, Nat.mul_add]
    unfold RustNfaOutgoing.labels at tail
    omega

end RegexRel.RustNfaLabelBudget
