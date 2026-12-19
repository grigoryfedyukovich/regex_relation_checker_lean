module

public import RegexRel.MatchRelC2BuilderTrace

@[expose] public section

namespace RegexRel.MatchRelC2Compile.Trace

open RustNfaArena (Resources)
open RustNfaBuilderPrimitives (allocate)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderAtoms (Kind)
open RustAstAdapter (Expr CheckedSet)

def Erases (traced : TracedBuilder) (plain : Builder) : Prop :=
  ∀ rs storage expr, (traced rs storage expr).map Fragment.graph = plain rs storage.arena expr

private theorem erase_bind {α β γ δ : Type} {traced : Option α} {plain : Option β}
    {next : α → Option γ} {thenPlain : β → Option δ}
    {input : α → β} {output : γ → δ}
    (first : traced.map input = plain)
    (later : ∀ a, (next a).map output = thenPlain (input a)) :
    ((traced >>= next).map output) = (plain >>= thenPlain) := by
  rw [← first]
  cases traced with
  | none => rfl
  | some a => exact later a

theorem state_erases {rs : Resources} (storage : Storage rs) :
    (state storage).map (fun pair => (pair.1, pair.2.arena)) = allocate rs storage.arena := by
  unfold state
  split <;> (rename_i found; exact found.symm)

theorem epsilon_erases {rs : Resources} (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    (epsilon p s a b).map Storage.arena = p.epsilon rs s.arena a b := by
  unfold epsilon
  split <;> (rename_i found; exact found.symm)

theorem transition_erases {rs : Resources} (p : PrimitiveProgram) (s : Storage rs) (a b : Nat)
    (label : CheckedSet) :
    (transition p s a b label).map Storage.arena = p.label rs s.arena a b label := by
  unfold transition
  split <;> (rename_i found; exact found.symm)

theorem edge_erases {rs : Resources} (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :
    (edge e p slots s).map Storage.arena = e.run p rs slots s.arena :=
  epsilon_erases p s _ _

theorem atom_erases {rs : Resources} (p : AtomProgram) (prim : PrimitiveProgram)
    (s : Storage rs) (kind : Kind) :
    (atom p prim s kind).map Fragment.graph = p.run prim rs s.arena kind := by
  unfold atom AtomProgram.run
  apply erase_bind (state_erases s)
  rintro ⟨a, first⟩
  apply erase_bind (state_erases first)
  rintro ⟨b, pair⟩
  cases kind with
  | disconnected => rfl
  | epsilon =>
    apply erase_bind (epsilon_erases prim pair _ _)
    intro stored
    rfl
  | label label =>
    apply erase_bind (transition_erases prim pair _ _ label)
    intro stored
    rfl

theorem concatTail_erases (p : ConcatProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (prior : Fragment rs) (children : List Expr) :
    (concatTail p prim traced rs prior children).map Fragment.graph =
      p.tail prim plain rs prior.graph children := by
  induction children generalizing prior with
  | nil => rfl
  | cons child rest ih =>
    rw [concatTail, ConcatProgram.tail]
    apply erase_bind (erase rs prior.storage child)
    intro fragment
    apply erase_bind (edge_erases p.link prim _ _)
    intro linked
    exact ih _

theorem concat_erases (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (s : Storage rs) (children : List Expr) :
    (concat p empty prim traced rs s children).map Fragment.graph =
      p.run empty prim plain rs s.arena children := by
  cases children with
  | nil => exact atom_erases empty prim s .epsilon
  | cons child rest =>
    rw [concat, ConcatProgram.run]
    apply erase_bind (erase rs s child)
    intro leading
    exact concatTail_erases p prim erase rs leading rest

theorem altTail_erases (p : AltProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (shared : Fragment rs) (children : List Expr) :
    (altTail p prim traced rs shared children).map Fragment.graph =
      p.tail prim plain rs shared.graph children := by
  induction children generalizing shared with
  | nil => rfl
  | cons child rest ih =>
    rw [altTail, AltProgram.tail]
    apply erase_bind (erase rs shared.storage child)
    intro fragment
    apply erase_bind (edge_erases p.enter prim _ _)
    intro entered
    apply erase_bind (edge_erases p.leave prim _ _)
    intro linked
    exact ih _

theorem alt_erases (p : AltProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (s : Storage rs) (children : List Expr) :
    (alt p prim traced rs s children).map Fragment.graph =
      p.run prim plain rs s.arena children := by
  unfold alt AltProgram.run
  apply erase_bind (state_erases s)
  rintro ⟨a, first⟩
  apply erase_bind (state_erases first)
  rintro ⟨b, pair⟩
  apply erase_bind (altTail_erases p prim erase rs ⟨pair, a, b⟩ children)
  intro completed
  rfl

theorem required_erases (p : RepeatProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (body : Expr) (n : Nat) (prior : Fragment rs) (last : Option BuilderFragment) :
    (required p prim traced rs body n prior last).map Repeated.erase =
      p.required prim plain rs body n prior.graph last := by
  induction n generalizing prior last with
  | zero => rfl
  | succ n ih =>
    rw [required, RepeatProgram.required]
    apply erase_bind (erase rs prior.storage body)
    intro next
    apply erase_bind (edge_erases p.mandatory prim _ _)
    intro linked
    exact ih _ _

theorem optionalStep_erases (p : RepeatProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (body : Expr) (prior : Fragment rs) :
    (optionalStep p prim traced rs body prior).map Fragment.graph =
      p.optionalStep prim plain rs body prior.graph := by
  unfold optionalStep RepeatProgram.optionalStep
  apply erase_bind (state_erases prior.storage)
  rintro ⟨endpoint, appended⟩
  apply erase_bind (erase rs appended body)
  intro child
  apply erase_bind (edge_erases p.optionalSkip prim _ _)
  intro skipped
  apply erase_bind (edge_erases p.optionalEnter prim _ _)
  intro entered
  apply erase_bind (edge_erases p.optionalLeave prim _ _)
  intro left
  rfl

theorem optional_erases (p : RepeatProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (body : Expr) (n : Nat) (prior : Fragment rs) :
    (optional p prim traced rs body n prior).map Fragment.graph =
      p.optional prim plain rs body n prior.graph := by
  induction n generalizing prior with
  | zero => rfl
  | succ n ih =>
    rw [optional, RepeatProgram.optional]
    apply erase_bind (optionalStep_erases p prim erase rs body prior)
    intro next
    exact ih next

theorem unbounded_erases (p : RepeatProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (body : Expr) (prior : Repeated rs) :
    (unbounded p prim traced rs body prior).map Fragment.graph =
      p.unbounded prim plain rs body prior.erase := by
  unfold unbounded RepeatProgram.unbounded
  apply erase_bind (state_erases prior.output.storage)
  rintro ⟨endpoint, appended⟩
  cases last : prior.lastRequired with
  | some last =>
    simp only [Repeated.erase, last]
    apply erase_bind (edge_erases p.plusExit prim _ _)
    intro ended
    apply erase_bind (edge_erases p.plusBack prim _ _)
    intro backed
    rfl
  | none =>
    simp only [Repeated.erase, last]
    apply erase_bind (erase rs appended body)
    intro child
    apply erase_bind (edge_erases p.starSkip prim _ _)
    intro skipped
    apply erase_bind (edge_erases p.starEnter prim _ _)
    intro entered
    apply erase_bind (edge_erases p.starExit prim _ _)
    intro ended
    apply erase_bind (edge_erases p.starBack prim _ _)
    intro backed
    rfl

theorem runRepeat_erases (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {traced : TracedBuilder} {plain : Builder} (erase : Erases traced plain)
    (rs : Resources) (s : Storage rs) (body : Expr) (minimum : Nat) (maximum : Option Nat) :
    (runRepeat p empty prim traced rs s body minimum maximum).map Fragment.graph =
      p.run empty prim plain rs s.arena body minimum maximum := by
  unfold runRepeat RepeatProgram.run
  apply erase_bind (atom_erases empty prim s _)
  intro initial
  apply erase_bind (required_erases p prim erase rs body minimum initial none)
  intro mandatory
  cases maximum
  · exact unbounded_erases p prim erase rs body mandatory
  · exact optional_erases p prim erase rs body _ mandatory.output

theorem build_erases (p : BuilderProgram) (fuel : Nat) : Erases (build p fuel) (p.build fuel) := by
  induction fuel with
  | zero => intro rs s expr; rfl
  | succ fuel ih =>
    intro rs s expr
    rw [build, BuilderProgram.build]
    split
    · cases expr <;> simp only [node, BuilderProgram.node]
      all_goals
        first
        | exact atom_erases _ _ _ _
        | exact concat_erases _ _ _ ih _ _ _
        | exact alt_erases _ _ ih _ _ _
        | exact runRepeat_erases _ _ _ ih _ _ _ _ _
    · rfl

theorem buildFrom_erases (p : BuilderProgram) : Erases (buildFrom p) p.buildFrom :=
  fun rs s expr => build_erases p _ rs s expr

theorem pinned_root_erases (rs : Resources) (expr : Expr) :
    (buildFrom pinnedBuilder rs (.initial rs) expr).map Fragment.graph =
      pinnedRoot.execute pinnedBuilder.buildFrom rs expr := by
  rw [pinned_root_call]
  exact buildFrom_erases pinnedBuilder rs (.initial rs) expr

end RegexRel.MatchRelC2Compile.Trace
