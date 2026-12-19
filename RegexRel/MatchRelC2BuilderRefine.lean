module

public import RegexRel.MatchRelC2BuilderImage

@[expose] public section

namespace RegexRel.MatchRelC2Compile

open RustNfaArena (Arena Nfa Resources NfaWF interpret edgeCount)
open RustAstAdapter (Expr)
open RustNfaBuilderPrimitives (allocate appendEpsilon)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (RepeatOutput)

theorem pinned_concat_tail_exact (build : Builder) (rs : Resources) (prior : Nfa)
    (children : List Expr) :
    pinnedBuilder.concat.tail pinnedBuilder.primitives build rs prior children =
      RustNfaBuilderLists.concatTail build rs prior children := by
  induction children generalizing prior with
  | nil => rfl
  | cons child rest ih =>
    simp only [ConcatProgram.tail, RustNfaBuilderLists.concatTail, Edge.run, Ports.of, Ports.select,
      asFragment, PrimitiveProgram.epsilon, pinnedBuilder, Argument.select]
    apply congrArg (Option.bind (build rs prior.states child))
    funext fragment
    apply congrArg (Option.bind (appendEpsilon rs fragment.states prior.accept fragment.start))
    funext linked
    exact ih ⟨linked, prior.start, fragment.accept⟩

theorem pinned_concat_exact (build : Builder) (rs : Resources) (arena : Arena)
    (children : List Expr) :
    pinnedBuilder.concat.run pinnedBuilder.epsilon pinnedBuilder.primitives build rs arena children =
      RustNfaBuilderLists.concatChildren build rs arena children := by
  cases children with
  | nil => rfl
  | cons first rest =>
    simp only [ConcatProgram.run, RustNfaBuilderLists.concatChildren, pinned_concat_tail_exact]

theorem pinned_alt_tail_exact (build : Builder) (rs : Resources) (shared : Nfa)
    (children : List Expr) :
    pinnedBuilder.alt.tail pinnedBuilder.primitives build rs shared children =
      RustNfaBuilderLists.altTail build rs shared children := by
  induction children generalizing shared with
  | nil => rfl
  | cons child rest ih =>
    simp only [AltProgram.tail, RustNfaBuilderLists.altTail, Edge.run, Ports.of, Ports.select,
      asFragment, PrimitiveProgram.epsilon, pinnedBuilder, Argument.select]
    apply congrArg (Option.bind (build rs shared.states child))
    funext fragment
    apply congrArg (Option.bind (appendEpsilon rs fragment.states shared.start fragment.start))
    funext entered
    apply congrArg (Option.bind (appendEpsilon rs entered fragment.accept shared.accept))
    funext linked
    exact ih ⟨linked, shared.start, shared.accept⟩

private theorem alt_endpoints {build : Builder} {rs : Resources} {children : List Expr}
    {shared result : Nfa} (ran : RustNfaBuilderLists.altTail build rs shared children = some result) :
    result.start = shared.start ∧ result.accept = shared.accept := by
  induction children generalizing shared with
  | nil =>
    have eq : shared = result := Option.some.inj ran
    subst result
    exact ⟨rfl, rfl⟩
  | cons child rest ih =>
    simp only [RustNfaBuilderLists.altTail, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨fragment, _, entered, _, linked, _, restRan⟩ := ran
    exact ih (shared := ⟨linked, shared.start, shared.accept⟩) restRan

theorem pinned_alt_exact (build : Builder) (rs : Resources) (arena : Arena)
    (children : List Expr) :
    pinnedBuilder.alt.run pinnedBuilder.primitives build rs arena children =
      RustNfaBuilderLists.altChildren build rs arena children := by
  simp only [AltProgram.run, RustNfaBuilderLists.altChildren, pinned_alt_tail_exact]
  cases first : allocate rs arena with
  | none => rfl
  | some pair =>
    obtain ⟨a, afterFirst⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases second : allocate rs afterFirst with
    | none => rfl
    | some pair =>
      obtain ⟨b, afterSecond⟩ := pair
      simp only [Option.bind_some]
      cases finished : RustNfaBuilderLists.altTail build rs ⟨afterSecond, a, b⟩ children with
      | none => rfl
      | some result =>
        obtain ⟨start, accept⟩ := alt_endpoints finished
        have packed : (⟨result.states, a, b⟩ : Nfa) = result := by
          cases result
          simp_all
        change some ⟨result.states, a, b⟩ = some result
        exact congrArg some packed

theorem pinned_required_exact (build : Builder) (rs : Resources) (body : Expr) (n : Nat)
    (prior : Nfa) (last : Option BuilderFragment) :
    pinnedBuilder.repetition.required pinnedBuilder.primitives build rs body n prior last =
      RustNfaBuilderBoundedRepeat.requiredTracked build rs body n prior last := by
  induction n generalizing prior last with
  | zero => rfl
  | succ n ih =>
    simp only [RepeatProgram.required, RustNfaBuilderBoundedRepeat.requiredTracked, Edge.run,
      Ports.of, Ports.select, asFragment, PrimitiveProgram.epsilon, pinnedBuilder, Argument.select]
    apply congrArg (Option.bind (build rs prior.states body))
    funext child
    apply congrArg (Option.bind (appendEpsilon rs child.states prior.accept child.start))
    funext linked
    exact ih ⟨linked, prior.start, child.accept⟩ (some (asFragment child))

theorem pinned_optional_step_exact (build : Builder) (rs : Resources) (body : Expr) (prior : Nfa) :
    pinnedBuilder.repetition.optionalStep pinnedBuilder.primitives build rs body prior =
      RustNfaBuilderBoundedRepeat.optionalStep build rs body prior := rfl

theorem pinned_optional_exact (build : Builder) (rs : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) :
    pinnedBuilder.repetition.optional pinnedBuilder.primitives build rs body n prior =
      RustNfaBuilderBoundedRepeat.optionalLoop build rs body n prior := by
  induction n generalizing prior with
  | zero => rfl
  | succ n ih =>
    simp only [RepeatProgram.optional, RustNfaBuilderBoundedRepeat.optionalLoop,
      pinned_optional_step_exact, ih]

theorem pinned_unbounded_finish_exact (build : Builder) (rs : Resources) (body : Expr)
    (prior : RepeatOutput) :
    pinnedBuilder.repetition.unbounded pinnedBuilder.primitives build rs body prior =
      RustNfaBuilderUnboundedRepeat.finish build rs body prior := by
  simp only [RepeatProgram.unbounded, RustNfaBuilderUnboundedRepeat.finish, Edge.run, Ports.of,
    Ports.select, asFragment, PrimitiveProgram.epsilon, pinnedBuilder, Argument.select]
  apply congrArg (Option.bind (allocate rs prior.output.states))
  funext fresh
  cases prior.lastRequired <;> rfl

theorem pinned_unbounded_exact (build : Builder) (rs : Resources) (arena : Arena) (body : Expr)
    (minimum : Nat) :
    pinnedBuilder.repetition.run pinnedBuilder.epsilon pinnedBuilder.primitives build rs arena body minimum none =
      RustNfaBuilderUnboundedRepeat.unboundedRepeat build rs arena body minimum := by
  simp only [RepeatProgram.run, RustNfaBuilderUnboundedRepeat.unboundedRepeat, pinned_required_exact,
    pinned_unbounded_finish_exact]
  rfl

theorem pinned_bounded_exact (build : Builder) (rs : Resources) (arena : Arena) (body : Expr)
    (minimum maximum : Nat) (ordered : minimum ≤ maximum) :
    pinnedBuilder.repetition.run pinnedBuilder.epsilon pinnedBuilder.primitives build rs arena body minimum (some maximum) =
      (RustNfaBuilderBoundedRepeat.boundedRepeat build rs arena body minimum maximum).map RepeatOutput.output := by
  have empty : pinnedBuilder.epsilon.run pinnedBuilder.primitives rs arena .epsilon =
      RustNfaBuilderAtoms.build rs arena .epsilon := rfl
  simp only [RepeatProgram.run, RustNfaBuilderBoundedRepeat.boundedRepeat, ite_eq_left ordered,
    pinned_required_exact, pinned_optional_exact, empty, Option.bind_eq_bind, Option.map_bind,
    Option.pure_def]
  apply congrArg (Option.bind (RustNfaBuilderAtoms.build rs arena .epsilon))
  funext initial
  simp only [Function.comp_apply, Option.map_bind]
  apply congrArg (Option.bind (RustNfaBuilderBoundedRepeat.requiredTracked build rs body minimum initial none))
  funext mandatory
  simp only [Option.map_some, Option.bind_fun_some]

theorem pinned_builder_exact (fuel : Nat) : pinnedBuilder.build fuel = RustNfaCompile.build fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext rs arena expr
    simp only [BuilderProgram.build, RustNfaCompile.build, ih]
    split
    · rename_i checked
      have source := checked.1
      cases expr with
      | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => rfl
      | concat children span => exact pinned_concat_exact _ _ _ _
      | alt children span => exact pinned_alt_exact _ _ _ _
      | «repeat» body minimum maximum span =>
        cases maximum with
        | none => exact pinned_unbounded_exact _ _ _ _ _
        | some upper =>
          have ordered : minimum ≤ upper := by
            simp only [RustNfaCompile.plan, Bool.and_eq_true, decide_eq_true_eq] at source
            exact source.2.1
          exact pinned_bounded_exact _ _ _ _ _ _ ordered
    · rfl

theorem pinned_builder_from_exact : pinnedBuilder.buildFrom = RustNfaCompile.buildFrom := by
  funext rs arena expr
  simp only [BuilderProgram.buildFrom, RustNfaCompile.buildFrom, pinned_builder_exact]

/-- The linked root, constructor alternatives and repeated subexpression
routes agree on the entire stored graph, including row and edge order. -/
theorem linked_compile_exact (resources : Resources) (expr : Expr) :
    pinnedRoot.execute pinnedBuilder.buildFrom resources expr = RustNfaCompile.fromExpr resources expr := by
  rw [pinned_builder_from_exact]
  exact pinned_root_refines resources expr

theorem linked_compile_represents (resources : Resources) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible resources.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope resources [] expr) :
    ∃ graph, pinnedRoot.execute pinnedBuilder.buildFrom resources expr = some graph ∧
      ∃ wf : NfaWF resources graph,
        graph.states.length = RustNfaCompile.stateCost resources.wordMax expr ∧
        edgeCount graph.states = RustNfaCompile.edgeCost resources.wordMax expr ∧
        ∀ word, (interpret graph wf).Accepts word ↔ word ∈ expr.denote := by
  rw [linked_compile_exact]
  exact RustNfaCompile.from_expr_contract resources expr admitted envelope


end RegexRel.MatchRelC2Compile
