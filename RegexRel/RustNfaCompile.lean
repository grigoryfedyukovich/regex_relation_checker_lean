module

public import RegexRel.RustNfaBuilderUnboundedRepeat

@[expose] public section

namespace RegexRel.RustNfaCompile

open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderLists
open RustAstAdapter (Expr)
open RustNfaBuilderAtoms (Kind kindOf needsEdge checkLabel)

structure Plan where
  states : Nat
  edges : Nat
  depth : Nat
  admitted : Bool

mutual
  def plan (limit : Nat) : Expr → Plan
    | .empty _ | .literal _ _ | .anchorStart _ | .anchorEnd _ => ⟨2, 1, 1, true⟩
    | .charSet set _ => ⟨2, if set.val.isEmpty then 0 else 1, 1, labelAdmitted set⟩
    | .concat [] _ => ⟨2, 1, 1, true⟩
    | .concat (first :: tail) _ =>
      let children := plans limit (first :: tail)
      ⟨children.states, children.edges + tail.length, children.depth + 1, children.admitted⟩
    | .alt children _ =>
      let childrenPlan := plans limit children
      ⟨2 + childrenPlan.states, childrenPlan.edges + 2 * children.length,
        childrenPlan.depth + 1, childrenPlan.admitted⟩
    | .repeat body minimum maximum _ =>
      let child := plan limit body
      match maximum with
      | none =>
        ⟨3 + max 1 minimum * child.states,
          if minimum = 0 then 5 + child.edges else 3 + minimum * child.edges + minimum,
          child.depth + 1, child.admitted && decide (minimum ≤ limit)⟩
      | some upper =>
        ⟨2 + minimum * child.states + (upper - minimum) * (1 + child.states),
          1 + (minimum * child.edges + minimum) + (upper - minimum) * (child.edges + 3),
          child.depth + 1, child.admitted && decide (minimum ≤ upper ∧ upper ≤ limit)⟩
  termination_by expression => sizeOf expression
  decreasing_by all_goals simp_wf; all_goals omega

  def plans (limit : Nat) : List Expr → Plan
    | [] => ⟨0, 0, 0, true⟩
    | first :: rest =>
      let head := plan limit first
      let tail := plans limit rest
      ⟨head.states + tail.states, head.edges + tail.edges, max head.depth tail.depth,
        head.admitted && tail.admitted⟩
  termination_by expressions => sizeOf expressions
  decreasing_by all_goals simp_wf; all_goals omega
end

def stateCost (limit : Nat) (source : Expr) : Nat := (plan limit source).states
def edgeCost (limit : Nat) (source : Expr) : Nat := (plan limit source).edges

def SourceAdmissible (limit : Nat) (source : Expr) : Prop := (plan limit source).admitted = true

def BuildEnvelope (resources : Resources) (arena : Arena) (expr : Expr) : Prop :=
  arena.length + stateCost resources.wordMax expr ≤ resources.stateSlots ∧
  arena.length + stateCost resources.wordMax expr ≤ resources.wordMax ∧
  edgeCount arena + edgeCost resources.wordMax expr ≤ resources.edgeSlots

instance decidableEnvelope (resources : Resources) (arena : Arena) (expr : Expr) :
    Decidable (BuildEnvelope resources arena expr) := by unfold BuildEnvelope; infer_instance

/-- Once preflight accepts, take the corresponding Rust allocation and edge
route. Fuel bounds syntax recursion only; repetition iterates the numeric
count on the same recursive child function. -/
def build : Nat → Builder
  | 0, _, _, _ => none
  | fuel + 1, resources, arena, expr =>
    if (plan resources.wordMax expr).admitted = true ∧
        (plan resources.wordMax expr).depth ≤ fuel + 1 ∧
        checkArena resources arena = true ∧ BuildEnvelope resources arena expr then
      match expr with
      | .concat children _ => concatChildren (build fuel) resources arena children
      | .alt children _ => altChildren (build fuel) resources arena children
      | .repeat body minimum none _ =>
        RustNfaBuilderUnboundedRepeat.unboundedRepeat (build fuel) resources arena body minimum
      | .repeat body minimum (some maximum) _ =>
        (RustNfaBuilderBoundedRepeat.boundedRepeat (build fuel) resources arena body minimum maximum).map
          RustNfaBuilderBoundedRepeat.RepeatOutput.output
      | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ =>
        RustNfaBuilderAtoms.buildAtom resources arena expr
    else none

def buildFrom (resources : Resources) (arena : Arena) (expr : Expr) : Option Nfa :=
  build (plan resources.wordMax expr).depth resources arena expr

def fromExpr (resources : Resources) (expr : Expr) : Option Nfa := buildFrom resources [] expr

theorem plans_sums (limit : Nat) (children : List Expr) :
    (plans limit children).states = total (stateCost limit) children ∧
    (plans limit children).edges = total (edgeCost limit) children := by
  induction children with
  | nil => simp [plans]
  | cons first rest ih => simp [plans, stateCost, edgeCost, ← ih.1, ← ih.2]

theorem plans_child (limit : Nat) (children : List Expr) (child : Expr) (member : child ∈ children)
    (accepted : (plans limit children).admitted = true) :
    SourceAdmissible limit child ∧ (plan limit child).depth ≤ (plans limit children).depth := by
  induction children with
  | nil => cases member
  | cons first tail ih =>
    rw [List.mem_cons] at member
    simp only [plans, Bool.and_eq_true] at accepted
    rw [plans]
    rcases member with rfl | inside
    · exact ⟨accepted.1, Nat.le_max_left _ _⟩
    · obtain ⟨ok, bound⟩ := ih inside accepted.2
      exact ⟨ok, bound.trans (Nat.le_max_right _ _)⟩

private theorem atom_exact (resources : Resources) (arena : Arena) (expr : Expr) (kind : Kind)
    (selected : kindOf expr = some kind) (wf : ArenaWF resources arena)
    (states : arena.length + 2 ≤ resources.stateSlots) (word : arena.length + 2 ≤ resources.wordMax)
    (edges : edgeCount arena + (if needsEdge kind then 1 else 0) ≤ resources.edgeSlots)
    (admitted : checkLabel kind = true) :
    ∃ output, RustNfaBuilderAtoms.buildAtom resources arena expr = some output ∧
      ChildResult resources arena output 2 (if needsEdge kind then 1 else 0) ∧
      Isolated output.states arena.length ∧ meaning arena.length output = expr.denote := by
  obtain ⟨built, certified, frame⟩ :=
    RustNfaBuilderAtoms.build_contract resources arena kind wf states word
      (fun edge => by simp [edge] at edges; omega) admitted
  obtain ⟨closed, _, graph⟩ := atom_region_language kind arena
  refine ⟨_, by simp [RustNfaBuilderAtoms.buildAtom, selected, built],
    ⟨certified, by simp, ?_, frame, by simp [Fresh]⟩, closed, ?_⟩
  · cases kind with
    | disconnected => simp [edgeCount, RustNfaBuilderAtoms.entryState, needsEdge, blank]
    | epsilon => simp [edgeCount, RustNfaBuilderAtoms.entryState, needsEdge, blank]
    | label set =>
      cases empty : set.val.isEmpty <;>
        simp [edgeCount, RustNfaBuilderAtoms.entryState, needsEdge, blank, empty]
  · change languageOf _ _ _ = _
    rw [graph]
    ext word
    exact RustNfaBuilderAtoms.kind_denote selected word

theorem plan_positive (limit : Nat) (expr : Expr) :
    0 < (plan limit expr).depth ∧ 0 < stateCost limit expr := by
  induction expr using Expr.rec
      (motive_2 := fun children => children ≠ [] → 0 < (plans limit children).states) with
  | empty span | literal value span | anchorStart span | anchorEnd span | charSet value span =>
    simp [plan, stateCost]
  | concat children span ih =>
    cases children with
    | nil => simp [plan, stateCost]
    | cons first rest =>
      have positive := ih (by simp)
      simpa only [stateCost, plan] using ⟨Nat.zero_lt_succ _, positive⟩
  | alt children span ih => simp [plan, stateCost]
  | «repeat» body minimum maximum span ih =>
    cases maximum <;> simp [plan, stateCost]
  | nil => contradiction
  | cons first rest ihFirst ihRest =>
    simp only [plans]
    have lower := ihFirst.2
    unfold stateCost at lower
    omega

theorem build_requirements {resources : Resources} {arena : Arena} {expr : Expr}
    {fuel : Nat} {out : Nfa} (ran : build fuel resources arena expr = some out) :
    SourceAdmissible resources.wordMax expr ∧ (plan resources.wordMax expr).depth ≤ fuel ∧
      ArenaWF resources arena ∧ BuildEnvelope resources arena expr := by
  cases fuel with
  | zero => simp [build] at ran
  | succ fuel =>
    unfold build at ran
    split at ran
    · rename_i ok
      exact ⟨ok.1, ok.2.1, (checkArena_iff _ _).mp ok.2.2.1, ok.2.2.2⟩
    · cases ran

theorem build_exact (fuel : Nat) (resources : Resources) (arena : Arena) (expr : Expr)
    (admitted : SourceAdmissible resources.wordMax expr)
    (deep : (plan resources.wordMax expr).depth ≤ fuel)
    (wf : ArenaWF resources arena) (envelope : BuildEnvelope resources arena expr) :
    ∃ output, build fuel resources arena expr = some output ∧
      ChildResult resources arena output (stateCost resources.wordMax expr) (edgeCost resources.wordMax expr) ∧
      Isolated output.states arena.length ∧ meaning arena.length output = expr.denote := by
  induction fuel generalizing arena expr with
  | zero =>
    have positive := (plan_positive resources.wordMax expr).1
    omega
  | succ fuel ih =>
    let limit := resources.wordMax
    let states := stateCost limit
    let edges := edgeCost limit
    have begin : (plan resources.wordMax expr).admitted = true ∧
        (plan resources.wordMax expr).depth ≤ fuel + 1 ∧
        checkArena resources arena = true ∧ BuildEnvelope resources arena expr :=
      ⟨admitted, deep, (checkArena_iff _ _).mpr wf, envelope⟩
    simp only [build, ite_eq_left begin]
    have contract : ChildContract (build fuel) resources states edges
        (fun e => SourceAdmissible limit e ∧ (plan limit e).depth ≤ fuel) := by
      intro child allowed before valid ss sw ee
      obtain ⟨out, ran, details, _, _⟩ :=
        ih before child allowed.1 allowed.2 valid ⟨ss, sw, ee⟩
      exact ⟨out, ran, details⟩
    have correct : ChildLanguage (build fuel) resources (fun _ => True) := by
      intro child _ before output ran
      obtain ⟨source, depth, wf, room⟩ := build_requirements ran
      obtain ⟨expected, processed, _, isolated, exactLanguage⟩ := ih before child source depth wf room
      have equal := Option.some.inj (processed.symm.trans ran)
      subst expected
      exact ⟨isolated, exactLanguage⟩
    have baseCase (expr' : Expr) (kind : Kind) (selected : kindOf expr' = some kind)
        (costs : states expr' = 2 ∧ edges expr' = (if needsEdge kind then 1 else 0))
        (allowed : checkLabel kind = true) (room : BuildEnvelope resources arena expr') :
        ∃ output, RustNfaBuilderAtoms.buildAtom resources arena expr' = some output ∧
          ChildResult resources arena output (states expr') (edges expr') ∧
          Isolated output.states arena.length ∧ meaning arena.length output = expr'.denote := by
      obtain ⟨ss, sw, ee⟩ := room
      change arena.length + states expr' ≤ _ at ss sw
      change edgeCount arena + edges expr' ≤ _ at ee
      rw [costs.1, costs.2]
      rw [costs.1] at ss sw
      rw [costs.2] at ee
      exact atom_exact resources arena expr' kind selected wf ss sw ee allowed
    cases expr with
    | empty span => exact baseCase _ .epsilon rfl ⟨by simp [states, stateCost, plan], by simp [edges, edgeCost, plan, needsEdge]⟩ rfl envelope
    | anchorStart span => exact baseCase _ .epsilon rfl ⟨by simp [states, stateCost, plan], by simp [edges, edgeCost, plan, needsEdge]⟩ rfl envelope
    | anchorEnd span => exact baseCase _ .epsilon rfl ⟨by simp [states, stateCost, plan], by simp [edges, edgeCost, plan, needsEdge]⟩ rfl envelope
    | literal value span =>
      have good : checkLabel (.label (RustNfaBuilderAtoms.literalLabel value)) = true := by
        simp [checkLabel, RustNfaBuilderAtoms.literalLabel, labelAdmitted]
        exact value.property.1
      exact baseCase _ _ rfl ⟨by simp [states, stateCost, plan],
        by simp [edges, edgeCost, plan, needsEdge, RustNfaBuilderAtoms.literalLabel]⟩ good envelope
    | charSet set span =>
      have good : checkLabel (.label set) = true := by
        simpa [SourceAdmissible, plan, checkLabel] using admitted
      exact baseCase _ _ rfl ⟨by simp [states, stateCost, plan],
        by simp [edges, edgeCost, plan, needsEdge]⟩ good envelope
    | concat children span =>
      have costs : states (.concat children span) = concatStateCost states children ∧
          edges (.concat children span) = concatEdgeCost edges children := by
        cases children with
        | nil => simp [states, edges, stateCost, edgeCost, plan, concatStateCost, concatEdgeCost]
        | cons first rest =>
          have sums := plans_sums limit (first :: rest)
          simp [states, edges, stateCost, edgeCost, plan, concatStateCost, concatEdgeCost] at sums ⊢
          exact ⟨sums.1, sums.2⟩
      have childAllowed (child) (member : child ∈ children) :
          SourceAdmissible limit child ∧ (plan limit child).depth ≤ fuel := by
        cases children with
        | nil => cases member
        | cons first rest =>
          have childrenOk : (plans limit (first :: rest)).admitted = true := by
            simpa only [SourceAdmissible, plan] using admitted
          have childFacts := plans_child limit (first :: rest) child member childrenOk
          have bound : (plans limit (first :: rest)).depth + 1 ≤ fuel + 1 := by simpa only [plan] using deep
          exact ⟨childFacts.1, childFacts.2.trans (by omega)⟩
      obtain ⟨ss, sw, ee⟩ := envelope
      change arena.length + states (.concat children span) ≤ _ at ss sw
      change edgeCount arena + edges (.concat children span) ≤ _ at ee
      rw [costs.1] at ss sw
      rw [costs.2] at ee
      obtain ⟨out, built, details, closed, lang⟩ :=
        concat_children_contract (build fuel) resources states edges children
          (fun child member => contract child (childAllowed child member))
          (fun child _ => correct child trivial) arena wf ss sw ee
      refine ⟨out, built, ?_, closed, by simpa only [Expr.denote] using lang⟩
      change ChildResult resources arena out (states (.concat children span)) (edges (.concat children span))
      rwa [costs.1, costs.2]
    | alt children span =>
      have sums := plans_sums limit children
      have costs : states (.alt children span) = 2 + total states children ∧
          edges (.alt children span) = total edges children + 2 * children.length := by
        simp only [states, edges, stateCost, edgeCost, plan, sums, and_self]
      have allowed : (plans limit children).admitted = true := by
        simpa only [SourceAdmissible, plan] using admitted
      have depth : (plans limit children).depth + 1 ≤ fuel + 1 := by simpa only [plan] using deep
      have childAllowed (child) (member : child ∈ children) :
          SourceAdmissible limit child ∧ (plan limit child).depth ≤ fuel := by
        obtain ⟨ok, bound⟩ := plans_child limit children child member allowed
        exact ⟨ok, bound.trans (by omega)⟩
      obtain ⟨ss, sw, ee⟩ := envelope
      change arena.length + states (.alt children span) ≤ _ at ss sw
      change edgeCount arena + edges (.alt children span) ≤ _ at ee
      rw [costs.1] at ss sw
      rw [costs.2] at ee
      obtain ⟨out, built, details, _, _, closed, _, lang⟩ :=
        alt_children_contract (build fuel) resources states edges children
          (fun child member => contract child (childAllowed child member))
          (fun child _ => correct child trivial) arena wf ss sw ee
      refine ⟨out, built, ?_, closed, by simpa only [Expr.denote] using lang⟩
      change ChildResult resources arena out (states (.alt children span)) (edges (.alt children span))
      rwa [costs.1, costs.2]
    | «repeat» body minimum maximum span =>
      have childAllowed : SourceAdmissible limit body ∧ (plan limit body).depth ≤ fuel := by
        cases maximum <;> simp [SourceAdmissible, plan] at deep admitted ⊢
        all_goals exact ⟨admitted.1, deep⟩
      have localContract : ChildContract (build fuel) resources states edges (· = body) :=
        fun child identity => contract child (identity.symm ▸ childAllowed)
      have localLanguage : ChildLanguage (build fuel) resources (· = body) :=
        fun child _ => correct child trivial
      obtain ⟨ss, sw, ee⟩ := envelope
      change arena.length + states (.repeat body minimum maximum span) ≤ _ at ss sw
      change edgeCount arena + edges (.repeat body minimum maximum span) ≤ _ at ee
      cases maximum with
      | none =>
        have costs : states (.repeat body minimum none span) = RustNfaBuilderUnboundedRepeat.stateCost states body minimum ∧
            edges (.repeat body minimum none span) = RustNfaBuilderUnboundedRepeat.edgeCost edges body minimum := by
          simp only [states, edges, stateCost, edgeCost, plan,
            RustNfaBuilderUnboundedRepeat.stateCost, RustNfaBuilderUnboundedRepeat.edgeCost, and_self]
        rw [costs.1] at ss sw
        rw [costs.2] at ee
        obtain ⟨out, built, details, closed, lang⟩ :=
          RustNfaBuilderUnboundedRepeat.unbounded_repeat_contract (build fuel) resources states edges body
            localContract localLanguage minimum arena wf ss sw ee
        refine ⟨out, built, ?_, closed, by simpa only [Expr.denote] using lang⟩
        change ChildResult resources arena out (states (.repeat body minimum none span)) (edges (.repeat body minimum none span))
        rwa [costs.1, costs.2]
      | some maximum =>
        have ordered : minimum ≤ maximum := by
          simp only [SourceAdmissible, plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
          exact admitted.2.1
        simp only [states, edges, stateCost, edgeCost, plan] at ss sw ee
        obtain ⟨out, built, details, closed, _, lang⟩ :=
          RustNfaBuilderBoundedRepeat.bounded_repeat_contract (build fuel) resources states edges body
            localContract localLanguage minimum maximum ordered arena wf
            (by simpa only [states, stateCost, limit, Nat.add_assoc] using ss)
            (by simpa only [states, stateCost, limit, Nat.add_assoc] using sw)
            (by simpa only [edges, edgeCost, limit, Nat.add_assoc] using ee)
        exact ⟨out.output, by simp [built], by simpa only [states, edges, limit, stateCost, edgeCost, plan] using details,
          closed, by simpa only [Expr.denote] using lang⟩

theorem arbitrary_prefix (resources : Resources) (arena : Arena) (expr : Expr)
    (admitted : SourceAdmissible resources.wordMax expr) (wf : ArenaWF resources arena)
    (envelope : BuildEnvelope resources arena expr) :
    ∃ output, buildFrom resources arena expr = some output ∧
      ChildResult resources arena output (stateCost resources.wordMax expr) (edgeCost resources.wordMax expr) ∧
      Isolated output.states arena.length ∧ meaning arena.length output = expr.denote :=
  build_exact _ resources arena expr admitted (Nat.le_refl _) wf envelope

private theorem stored_numeric {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (p q : Fin nfa.states.length) (a : Option Scalar) :
    (interpret nfa wf).edge p a q = true ↔ RegionEdges nfa.states 0 p.val a q.val := by
  rw [interpret_edge_iff]
  have read := read_state_admitted nfa.states p.val p.isLt
  change _ ↔ (0 ≤ p.val ∧ ∃ stored, readState nfa.states p.val = some stored ∧ _)
  constructor
  · intro edge
    exact ⟨Nat.zero_le _, _, read, edge⟩
  · rintro ⟨_, stored, found, edge⟩
    obtain rfl := Option.some.inj (found.symm.trans read)
    exact edge

theorem interpretation_exact {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (word : List Scalar) : (interpret nfa wf).Accepts word ↔ word ∈ meaning 0 nfa := by
  let entry : Fin nfa.states.length := ⟨nfa.start, wf.startValid⟩
  let exit : Fin nfa.states.length := ⟨nfa.accept, wf.acceptValid⟩
  have liftPath {p q : Nat} {word : List Scalar}
      (path : EPath (RegionEdges nfa.states 0) p word q) :
      ∀ hp : p < nfa.states.length, ∀ hq : q < nfa.states.length,
        (interpret nfa wf).Path ⟨p, hp⟩ word ⟨q, hq⟩ := by
    induction path with
    | refl p =>
      intro hp hq
      exact EPath.refl (⟨p, hp⟩ : Fin nfa.states.length)
    | @step p mid q a tail edge _ ih =>
      intro hp hq
      have hmid := (edge_bounds wf.toArenaWF edge.2).2
      exact .step a ((stored_numeric wf ⟨p, hp⟩ ⟨mid, hmid⟩ a).mpr edge) (ih hmid hq)
  constructor
  · rintro ⟨start, began, finish, ended, path⟩
    have startEq : start = entry := by simpa [interpret, entry] using began
    have endEq : finish = exit := by
      apply Fin.ext
      simpa [interpret, exit] using ended
    subst start
    subst finish
    exact path.map Fin.val (fun p a q edge => (stored_numeric wf p q a).mp edge)
  · intro path
    exact ⟨entry, by simp [interpret, entry], exit, by simp [interpret, exit],
      liftPath path wf.startValid wf.acceptValid⟩

theorem from_expr_contract (resources : Resources) (expr : Expr)
    (admitted : SourceAdmissible resources.wordMax expr)
    (envelope : BuildEnvelope resources [] expr) :
    ∃ output, fromExpr resources expr = some output ∧ ∃ wf : NfaWF resources output,
      output.states.length = stateCost resources.wordMax expr ∧
      edgeCount output.states = edgeCost resources.wordMax expr ∧
      ∀ word, (interpret output wf).Accepts word ↔ word ∈ expr.denote := by
  have empty : ArenaWF resources [] := ⟨by simp, by simp, by simp [edgeCount],
    by simp, by simp, by simp⟩
  obtain ⟨output, built, exactCosts, _, meaning⟩ := arbitrary_prefix resources [] expr admitted empty envelope
  refine ⟨output, built, exactCosts.wf, ?_, ?_, ?_⟩
  · simpa using exactCosts.stateCost
  · simpa [edgeCount] using exactCosts.edgeCost
  · intro word
    rw [interpretation_exact]
    change RustNfaBuilderLists.meaning 0 output = expr.denote at meaning
    rw [meaning]

private theorem expression_edge_slack (limit : Nat) (expr : Expr) :
    edgeCost limit expr + 2 ≤ 2 * stateCost limit expr := by
  induction expr using Expr.rec
      (motive_2 := fun es => (plans limit es).edges + 2 * es.length ≤ 2 * (plans limit es).states) with
  | empty span | literal value span | anchorStart span | anchorEnd span =>
    simp [edgeCost, stateCost, plan]
  | charSet value span =>
    simp only [edgeCost, stateCost, plan]
    split <;> decide
  | concat children span ih =>
    cases children with
    | nil => simp [edgeCost, stateCost, plan]
    | cons head tail =>
      simp only [edgeCost, stateCost, plan, List.length_cons] at ih ⊢
      omega
  | alt children span ih =>
    simp only [edgeCost, stateCost, plan]
    omega
  | «repeat» body minimum maximum span ih =>
    unfold edgeCost stateCost at ih
    have mandatory := Nat.mul_le_mul_left minimum (show (plan limit body).edges + 1 ≤
      2 * (plan limit body).states by omega)
    have optionals (count : Nat) := Nat.mul_le_mul_left count (show (plan limit body).edges + 3 ≤
      2 * (1 + (plan limit body).states) by omega)
    cases maximum with
    | none =>
      cases minimum with
      | zero =>
        simp only [edgeCost, stateCost, plan, show max 1 0 = 1 by rfl, Nat.one_mul, ↓reduceIte]
        omega
      | succ minimum =>
        have maxEq : max 1 (minimum + 1) = minimum + 1 := Nat.max_eq_right (by omega)
        simp only [edgeCost, stateCost, plan, maxEq, Nat.succ_ne_zero, ↓reduceIte]
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (minimum + 1) 2] at mandatory
        omega
    | some maximum =>
      have optional := optionals (maximum - minimum)
      simp only [edgeCost, stateCost, plan]
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm minimum 2,
        Nat.mul_left_comm (maximum - minimum) 2] at mandatory optional
      simp only [Nat.mul_add, Nat.mul_one]
      omega
  | nil => simp [plans]
  | cons head tail left right =>
    simp only [plans, List.length_cons]
    unfold stateCost edgeCost at left
    omega

theorem uniform_edge_bound (limit : Nat) (expr : Expr) :
    edgeCost limit expr ≤ 2 * stateCost limit expr :=
  (Nat.le_add_right _ _).trans (expression_edge_slack limit expr)

namespace Controls

def span := RustNfaBuilderAtoms.Controls.span
def literalA : Expr := .literal RustNfaBuilderAtoms.Controls.letter span
def nested : Expr := .concat [.alt [literalA, .empty span] span, .repeat literalA 2 none span] span
def emptyRepeated : Expr := .repeat (.alt [] span) 0 none span
def reserves : Resources := ⟨30, 50, 200⟩

theorem nested_compiles :
    (fromExpr reserves nested).map (fun result => result.states.length) = some 13 := by decide +kernel

theorem empty_repeat_compiles :
    (fromExpr reserves emptyRepeated).map (fun result => result.states.length) = some 5 := by decide +kernel

theorem reject_insufficient_edge_reserve :
    fromExpr ⟨30, 2, 200⟩ nested = none := by decide +kernel

theorem preserve_arbitrary_prefix :
    ((buildFrom reserves [blank] literalA).bind (fun output => readState output.states 0)) = some blank :=
  by decide +kernel

end Controls

end RegexRel.RustNfaCompile
