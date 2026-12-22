module

public import RegexRel.SourceMatch.Trust.CompilerRefusal

/-! A Thompson execution suspends the continuation at each primitive. The
resource driver either resumes with the new logical storage or returns the
current ownership receipt. It never evaluates a later constructor on
refusal. The complete schedule is used only in the adequacy proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CompilerPrefix

open RustNfaArena (Arena Nfa Resources)
open RustAstAdapter (Expr CheckedSet)
open RustNfaBuilderAtoms (Kind)
open RustParserRecursive (Parsed)
open MatchRelC2Compile
open MatchRelC2Compile.Trace (Storage Repeated)
open CompilerRefusal (Attempt Policy Reason)

set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

inductive Script (rs : Resources) (α : Type) where
  | done (result : Option α)
  | attempt (event : Attempt rs) (resume : Unit → Script rs α)

def Script.bind (script : Script rs α) (next : α → Script rs β) : Script rs β :=
  match script with
  | .done none => .done none
  | .done (some value) => next value
  | .attempt event resume => .attempt event fun u => (resume u).bind next

instance : Monad (Script rs) where
  pure x := .done (some x)
  bind := Script.bind

def Script.all (script : Script rs α) : Option α :=
  match script with
  | .done result => result
  | .attempt _ resume => (resume ()).all

@[simp] theorem Script.all_bind (s : Script rs α) (f : α → Script rs β) :
    (s >>= f).all = s.all.bind (fun a => (f a).all) := by
  induction s with
  | done x => cases x <;> rfl
  | attempt _ resume ih => exact ih ()

@[simp] theorem Script.all_pure (x : α) : (pure x : Script rs α).all = some x := rfl

def Script.schedule (script : Script rs α) : List (Attempt rs) :=
  match script with
  | .done _ => []
  | .attempt a resume => a :: (resume ()).schedule

theorem Script.schedule_bind (s : Script rs α) (f : α → Script rs β) :
    (s >>= f).schedule = s.schedule ++ (s.all.map (fun a => (f a).schedule)).getD [] := by
  change (s.bind f).schedule = _
  induction s with
  | done x => cases x <;> rfl
  | attempt _ resume ih =>
    simp only [bind,schedule,all,List.cons_append,ih ()]

inductive Failure (rs : Resources) where
  | invalidDomain
  | refused (attempt : Attempt rs) (reason : Reason)

def Script.run (p : Policy) (script : Script rs α) : Except (Failure rs) α :=
  match script with
  | .done none => .error .invalidDomain
  | .done (some x) => .ok x
  | .attempt a resume =>
    match a.blocked p with
    | none => (resume ()).run p
    | some why => .error (.refused a why)

theorem Script.refused_continuation (p : Policy) (a : Attempt rs) (reason : Reason)
    (blocked : a.blocked p = some reason) (resume : Unit → Script rs α) :
    (.attempt a resume : Script rs α).run p = .error (.refused a reason) := by
  simp [run,blocked]

/-- The full traversal is a specification. The executing path above does
not visit it and does not force a suspended continuation after failure. -/
def classify (p : Policy) (value : Option α) (events : List (Attempt rs)) :
    Except (Failure rs) α :=
  match events.findSome? (fun a => (a.blocked p).map fun r => (a,r)) with
  | some (a,r) => .error (.refused a r)
  | none => match value with
    | none => .error .invalidDomain
    | some x => .ok x

theorem Script.run_adequate (p : Policy) (script : Script rs α) :
    script.run p = classify p script.all script.schedule := by
  induction script with
  | done x => cases x <;> rfl
  | attempt a resume ih =>
    simp only [run,all,schedule,classify,List.findSome?_cons]
    cases h : a.blocked p with
    | none => exact ih ()
    | some _ => rfl

abbrev Builder := (rs : Resources) → Storage rs → Expr → Script rs (Trace.Fragment rs)

def state {rs : Resources} (s : Storage rs) : Script rs (Nat × Storage rs) :=
  match Trace.state s with
  | none => .done none
  | some (id,after) => .attempt ⟨s,after,.state id⟩ fun _ => pure (id,after)

def epsilon {rs : Resources} (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    Script rs (Storage rs) :=
  match Trace.epsilon p s a b with
  | none => .done none
  | some after => .attempt ⟨s,after,.epsilon (p.epsilonSource.select a b)
      (p.epsilonTarget.select a b)⟩ fun _ => pure after

def transition {rs : Resources} (p : PrimitiveProgram) (s : Storage rs)
    (a b : Nat) (label : CheckedSet) : Script rs (Storage rs) :=
  match Trace.transition p s a b label with
  | none => .done none
  | some after => .attempt ⟨s,after,.transition (p.labelSource.select a b)
      (p.labelTarget.select a b) label⟩ fun _ => pure after

@[simp] theorem state_all (s : Storage rs) : (state s).all = Trace.state s := by
  unfold state
  split <;> rename_i h <;> rw [h] <;> rfl

@[simp] theorem epsilon_all (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    (epsilon p s a b).all = Trace.epsilon p s a b := by
  unfold epsilon
  split <;> rename_i h <;> rw [h] <;> rfl

@[simp] theorem transition_all (p : PrimitiveProgram) (s : Storage rs)
    (a b : Nat) (label : CheckedSet) :
    (transition p s a b label).all = Trace.transition p s a b label := by
  unfold transition
  split <;> rename_i h <;> rw [h] <;> rfl

def edge {rs : Resources} (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :=
  epsilon p s (slots.select e.source) (slots.select e.target)

def atom {rs : Resources} (p : AtomProgram) (prim : PrimitiveProgram)
    (s : Storage rs) (kind : Kind) : Script rs (Trace.Fragment rs) := do
  let (a, first) ← state s
  let (b, pair) ← state first
  let source := p.edgeFrom.select a b
  let target := p.edgeTo.select a b
  let stored ← match kind with
    | .disconnected => pure pair
    | .epsilon => epsilon prim pair source target
    | .label label => transition prim pair source target label
  return ⟨stored, p.start.select a b, p.finish.select a b⟩

def concatTail (p : ConcatProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) : Trace.Fragment rs → List Expr → Script rs (Trace.Fragment rs)
  | prior, [] => pure prior
  | prior, child :: rest => do
    let fragment ← build rs prior.storage child
    let slots := Ports.of prior.graph (asFragment fragment.graph)
    let linked ← edge p.link prim slots fragment.storage
    concatTail p prim build rs ⟨linked, prior.start, slots.select p.endAfter⟩ rest

def concat (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    (build : Builder) (rs : Resources) (storage : Storage rs) : List Expr → Script rs (Trace.Fragment rs)
  | [] => atom empty prim storage .epsilon
  | first :: rest => do
    let leading ← build rs storage first
    concatTail p prim build rs leading rest

def altTail (p : AltProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) : Trace.Fragment rs → List Expr → Script rs (Trace.Fragment rs)
  | shared, [] => pure shared
  | shared, child :: rest => do
    let fragment ← build rs shared.storage child
    let slots := Ports.of shared.graph (asFragment fragment.graph)
    let entered ← edge p.enter prim slots fragment.storage
    let linked ← edge p.leave prim slots entered
    altTail p prim build rs ⟨linked, shared.start, shared.accept⟩ rest

def alt (p : AltProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) (storage : Storage rs) (children : List Expr) : Script rs (Trace.Fragment rs) := do
  let (a, first) ← state storage
  let (b, pair) ← state first
  let result ← altTail p prim build rs ⟨pair, a, b⟩ children
  return ⟨result.storage, p.start.select a b, p.finish.select a b⟩

def required (p : RepeatProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) :
    Nat → Trace.Fragment rs → Option BuilderFragment → Script rs (Repeated rs)
  | 0, prior, last => pure ⟨prior, last⟩
  | n + 1, prior, _ => do
    let child ← build rs prior.storage body
    let current := asFragment child.graph
    let slots := Ports.of prior.graph current
    let wire ← edge p.mandatory prim slots child.storage
    required p prim build rs body n ⟨wire, prior.start, slots.select p.mandatoryEnd⟩ (some current)

def optionalStep (p : RepeatProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) (prior : Trace.Fragment rs) : Script rs (Trace.Fragment rs) := do
  let (endpoint, appended) ← state prior.storage
  let child ← build rs appended body
  let slots := Ports.of prior.graph (asFragment child.graph) endpoint
  let skipped ← edge p.optionalSkip prim slots child.storage
  let entered ← edge p.optionalEnter prim slots skipped
  let left ← edge p.optionalLeave prim slots entered
  return ⟨left, prior.start, slots.select p.optionalEnd⟩

def optional (p : RepeatProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) : Nat → Trace.Fragment rs → Script rs (Trace.Fragment rs)
  | 0, prior => pure prior
  | n + 1, prior => do
    let next ← optionalStep p prim build rs body prior
    optional p prim build rs body n next

def unbounded (p : RepeatProgram) (prim : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) (prior : Repeated rs) : Script rs (Trace.Fragment rs) := do
  let previous := prior.output
  let (endpoint, appended) ← state previous.storage
  match prior.lastRequired with
  | some last =>
    let slots := Ports.of previous.graph last endpoint
    let ended ← edge p.plusExit prim slots appended
    let backed ← edge p.plusBack prim slots ended
    return ⟨backed, previous.start, slots.select p.finalEnd⟩
  | none =>
    let bodyCopy ← build rs appended body
    let slots := Ports.of previous.graph (asFragment bodyCopy.graph) endpoint
    let skipped ← edge p.starSkip prim slots bodyCopy.storage
    let entered ← edge p.starEnter prim slots skipped
    let ended ← edge p.starExit prim slots entered
    let backed ← edge p.starBack prim slots ended
    return ⟨backed, previous.start, slots.select p.finalEnd⟩

def runRepeat (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    (build : Builder) (rs : Resources) (storage : Storage rs)
    (body : Expr) (minimum : Nat) (maximum : Option Nat) : Script rs (Trace.Fragment rs) := do
  let initial ← atom empty prim storage .epsilon
  let mandatory ← required p prim build rs body minimum initial none
  match maximum with
  | some upper => optional p prim build rs body (upper - minimum) mandatory.output
  | none => unbounded p prim build rs body mandatory

def node (p : BuilderProgram) (recur : Builder) (rs : Resources) (storage : Storage rs) :
    Expr → Script rs (Trace.Fragment rs)
  | .empty _ | .anchorStart _ | .anchorEnd _ => atom p.epsilon p.primitives storage .epsilon
  | .literal ch _ => atom p.literal p.primitives storage (.label (RustNfaBuilderAtoms.literalLabel ch))
  | .charSet label _ => atom p.charset p.primitives storage (.label label)
  | .concat parts _ => concat p.concat p.epsilon p.primitives recur rs storage parts
  | .alt branches _ => alt p.alt p.primitives recur rs storage branches
  | .repeat body minimum maximum _ =>
    runRepeat p.repetition p.epsilon p.primitives recur rs storage body minimum maximum

def build (p : BuilderProgram) : Nat → Builder
  | 0, _, _, _ => .done none
  | fuel + 1, rs, storage, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
        (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
        RustNfaArena.checkArena rs storage.arena = true ∧
        RustNfaCompile.BuildEnvelope rs storage.arena expr then
      node p (build p fuel) rs storage expr
    else .done none

def buildFrom (p : BuilderProgram) : Builder :=
  fun rs storage expr => build p (RustNfaCompile.plan rs.wordMax expr).depth rs storage expr



@[simp] theorem edge_all (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :
    (edge e p slots s).all = Trace.edge e p slots s := by
  simp [edge,Trace.edge]

@[simp] theorem atom_all (p : AtomProgram) (prim : PrimitiveProgram)
    (s : Storage rs) (kind : Kind) : (atom p prim s kind).all = Trace.atom p prim s kind := by
  cases kind <;> simp only [atom,Trace.atom,Script.all_bind,Script.all_pure,state_all,epsilon_all,transition_all] <;> rfl

def Lifts (build : Builder) (ordinary : Trace.TracedBuilder) : Prop :=
  ∀ rs storage expr, (build rs storage expr).all = ordinary rs storage expr

theorem Lifts.at (h : Lifts f g) (rs : Resources) (s : Storage rs) (e : Expr) :
    (f rs s e).all = g rs s e := h rs s e

theorem concatTail_all (p : ConcatProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (prior : Trace.Fragment rs) (children : List Expr) :
    (concatTail p prim build rs prior children).all = Trace.concatTail p prim ordinary rs prior children := by
  induction children generalizing prior with
  | nil => rfl
  | cons child rest ih =>
    simp only [concatTail,Trace.concatTail,Script.all_bind,lift.at,edge_all,ih] <;> rfl

theorem concat_all (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (storage : Storage rs) (children : List Expr) :
    (concat p empty prim build rs storage children).all =
      Trace.concat p empty prim ordinary rs storage children := by
  cases children <;> simp only [concat,Trace.concat,atom_all,Script.all_bind,lift.at,concatTail_all _ _ lift] <;> rfl

theorem altTail_all (p : AltProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (shared : Trace.Fragment rs) (children : List Expr) :
    (altTail p prim build rs shared children).all = Trace.altTail p prim ordinary rs shared children := by
  induction children generalizing shared with
  | nil => rfl
  | cons child rest ih =>
    simp only [altTail,Trace.altTail,Script.all_bind,lift.at,edge_all,ih] <;> rfl

theorem alt_all (p : AltProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (storage : Storage rs) (children : List Expr) :
    (alt p prim build rs storage children).all = Trace.alt p prim ordinary rs storage children := by
  simp only [alt,Trace.alt,Script.all_bind,state_all,altTail_all _ _ lift,Script.all_pure] <;> rfl

theorem required_all (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary) (body : Expr)
    (n : Nat) (prior : Trace.Fragment rs) (last : Option BuilderFragment) :
    (required p prim build rs body n prior last).all =
      Trace.required p prim ordinary rs body n prior last := by
  induction n generalizing prior last with
  | zero => rfl
  | succ n ih =>
    simp only [required,Trace.required,Script.all_bind,lift.at,edge_all,ih] <;> rfl

theorem optionalStep_all (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (body : Expr) (prior : Trace.Fragment rs) :
    (optionalStep p prim build rs body prior).all = Trace.optionalStep p prim ordinary rs body prior := by
  simp only [optionalStep,Trace.optionalStep,Script.all_bind,state_all,lift.at,edge_all,Script.all_pure] <;> rfl

theorem optional_all (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (body : Expr) (n : Nat) (prior : Trace.Fragment rs) :
    (optional p prim build rs body n prior).all = Trace.optional p prim ordinary rs body n prior := by
  induction n generalizing prior with
  | zero => rfl
  | succ n ih => simp only [optional,Trace.optional,Script.all_bind,optionalStep_all _ _ lift,ih] <;> rfl

theorem unbounded_all (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (body : Expr) (prior : Repeated rs) :
    (unbounded p prim build rs body prior).all = Trace.unbounded p prim ordinary rs body prior := by
  cases h : prior.lastRequired <;>
    simp only [unbounded,Trace.unbounded,h,Script.all_bind,state_all,lift.at,edge_all,Script.all_pure] <;> rfl

theorem repeat_all (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {build : Builder} {ordinary : Trace.TracedBuilder} (lift : Lifts build ordinary)
    (storage : Storage rs) (body : Expr) (lo : Nat) (hi : Option Nat) :
    (runRepeat p empty prim build rs storage body lo hi).all =
      Trace.runRepeat p empty prim ordinary rs storage body lo hi := by
  cases hi <;>
    simp only [runRepeat,Trace.runRepeat,Script.all_bind,atom_all,required_all _ _ lift,
      optional_all _ _ lift,unbounded_all _ _ lift] <;> rfl

theorem node_all (p : BuilderProgram) {build : Builder} {ordinary : Trace.TracedBuilder}
    (lift : Lifts build ordinary) : Lifts (node p build) (Trace.node p ordinary) := by
  intro rs storage expr
  cases expr <;> simp only [node,Trace.node,atom_all,concat_all _ _ _ lift,alt_all _ _ lift,
    repeat_all _ _ _ lift]

theorem build_all (p : BuilderProgram) (fuel : Nat) :
    Lifts (build p fuel) (Trace.build p fuel) := by
  induction fuel with
  | zero => intro rs storage expr; rfl
  | succ n ih =>
    intro rs storage expr
    simp only [build,Trace.build]
    split
    · exact node_all p ih rs storage expr
    · rfl

def forTree (tree : Parsed) : Script (ArenaPlan.reserve tree) (Trace.Fragment (ArenaPlan.reserve tree)) :=
  buildFrom pinnedBuilder (ArenaPlan.reserve tree) (.initial _) tree.expr

theorem for_tree_all (tree : Parsed) :
    (forTree tree).all = ArenaPlan.collect (ArenaPlan.reserve tree) tree := by
  unfold forTree buildFrom ArenaPlan.collect
  rw [Build.invoke_eq]
  exact build_all _ _ _ _ _

/-- The auxiliary audit extends exactly the history of the live entry
storage. Each continuation must begin at the returned storage, allowing
the audit to compose across recursive calls and repeat copies. -/
def Follows (s : Storage rs) (endOf : α → Storage rs) (code : Script rs α) : Prop :=
  ∀ x, code.all = some x →
    CompilerRefusal.attempts (endOf x) = CompilerRefusal.attempts s ++ code.schedule

theorem Follows.pure (s : Storage rs) (endOf : α → Storage rs) (x : α)
    (same : endOf x = s) : Follows s endOf (pure x) := by
  intro y ok
  have eq := Option.some.inj ok
  subst y
  rw [same]
  exact (List.append_nil _).symm

theorem Follows.none (s : Storage rs) (endOf : α → Storage rs) :
    Follows s endOf (.done none) := by
  intro x impossible
  cases impossible

theorem Follows.bind {start : Storage rs} {mid : α → Storage rs} {stop : β → Storage rs}
    {code : Script rs α} {next : α → Script rs β}
    (first : Follows start mid code) (second : ∀ a, Follows (mid a) stop (next a)) :
    Follows start stop (code >>= next) := by
  intro b ok
  rw [Script.all_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,walk,resume⟩ := ok
  rw [second a b resume,first a walk,Script.schedule_bind,walk]
  simp [List.append_assoc]

private theorem ordered_append {rs : Resources} {arena : Arena}
    (h : Trace.History rs arena) (tail : List (Attempt rs)) :
    CompilerRefusal.ordered h tail = CompilerRefusal.ordered h [] ++ tail := by
  induction h generalizing tail with
  | start => rfl
  | state _ _ _ ih | epsilon _ _ _ _ ih | transition _ _ _ _ _ ih =>
    simp only [CompilerRefusal.ordered]
    rw [ih,ih [_]]
    simp only [List.append_assoc,List.singleton_append]

private theorem state_follows (s : Storage rs) : Follows s Prod.snd (state s) := by
  unfold state
  split
  · exact Follows.none _ _
  · rename_i result id after ran
    intro x ok
    have same : (id,after) = x := Option.some.inj ok
    subst x
    unfold Trace.state at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem epsilon_follows (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    Follows s id (epsilon p s a b) := by
  unfold epsilon
  split
  · exact Follows.none _ _
  · rename_i result after ran
    intro x ok
    have same : after = x := Option.some.inj ok
    subst x
    unfold Trace.epsilon at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem transition_follows (p : PrimitiveProgram) (s : Storage rs)
    (a b : Nat) (label : CheckedSet) : Follows s id (transition p s a b label) := by
  unfold transition
  split
  · exact Follows.none _ _
  · rename_i result after ran
    intro x ok
    have same : after = x := Option.some.inj ok
    subst x
    unfold Trace.transition at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem edge_follows (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :
    Follows s id (edge e p slots s) := epsilon_follows _ _ _ _

private theorem atom_follows (p : AtomProgram) (prim : PrimitiveProgram) (s : Storage rs)
    (k : Kind) : Follows s Trace.Fragment.storage (atom p prim s k) := by
  unfold atom
  apply Follows.bind (state_follows s)
  intro x
  apply Follows.bind (state_follows x.2)
  intro y
  cases k
  · apply Follows.bind (Follows.pure y.2 id y.2 rfl)
    intro z
    exact Follows.pure _ _ _ rfl
  · apply Follows.bind (epsilon_follows prim y.2 _ _)
    intro z
    exact Follows.pure _ _ _ rfl
  · apply Follows.bind (transition_follows prim y.2 _ _ _)
    intro z
    exact Follows.pure _ _ _ rfl

def FollowsBuilder (build : Builder) : Prop :=
  ∀ rs storage expr, Follows storage Trace.Fragment.storage (build rs storage expr)

private theorem concatTail_follows (p : ConcatProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (prior : Trace.Fragment rs)
    (children : List Expr) : Follows prior.storage Trace.Fragment.storage
      (concatTail p prim build rs prior children) := by
  induction children generalizing prior with
  | nil => exact Follows.pure _ _ _ rfl
  | cons child rest ih =>
    unfold concatTail
    apply Follows.bind (follow rs prior.storage child)
    intro next
    apply Follows.bind (edge_follows p.link prim _ next.storage)
    intro after
    exact ih _

private theorem concat_follows (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (s : Storage rs) (children : List Expr) :
    Follows s Trace.Fragment.storage (concat p empty prim build rs s children) := by
  cases children with
  | nil => simpa only [concat] using atom_follows empty prim s .epsilon
  | cons child rest =>
    unfold concat
    apply Follows.bind (follow rs s child)
    intro next
    exact concatTail_follows _ _ follow next rest

private theorem altTail_follows (p : AltProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (prior : Trace.Fragment rs)
    (children : List Expr) : Follows prior.storage Trace.Fragment.storage
      (altTail p prim build rs prior children) := by
  induction children generalizing prior with
  | nil => exact Follows.pure _ _ _ rfl
  | cons child rest ih =>
    unfold altTail
    apply Follows.bind (follow rs prior.storage child)
    intro next
    apply Follows.bind (edge_follows p.enter prim _ next.storage)
    intro entered
    apply Follows.bind (edge_follows p.leave prim _ entered)
    intro after
    exact ih _

private theorem alt_follows (p : AltProgram) (prim : PrimitiveProgram) {build : Builder}
    (follow : FollowsBuilder build) (s : Storage rs) (children : List Expr) :
    Follows s Trace.Fragment.storage (alt p prim build rs s children) := by
  unfold alt
  apply Follows.bind (state_follows s)
  intro a
  apply Follows.bind (state_follows a.2)
  intro b
  apply Follows.bind (altTail_follows p prim follow ⟨b.2,a.1,b.1⟩ children)
  intro after
  exact Follows.pure _ _ _ rfl

private theorem required_follows (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (body : Expr) (n : Nat)
    (prior : Trace.Fragment rs) (last : Option BuilderFragment) :
    Follows prior.storage (fun r => r.output.storage) (required p prim build rs body n prior last) := by
  induction n generalizing prior last with
  | zero => exact Follows.pure _ _ _ rfl
  | succ n ih =>
    unfold required
    apply Follows.bind (follow rs prior.storage body)
    intro child
    apply Follows.bind (edge_follows p.mandatory prim _ child.storage)
    intro linked
    exact ih _ _

private theorem optionalStep_follows (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (body : Expr) (prior : Trace.Fragment rs) :
    Follows prior.storage Trace.Fragment.storage (optionalStep p prim build rs body prior) := by
  unfold optionalStep
  apply Follows.bind (state_follows prior.storage)
  intro a
  apply Follows.bind (follow rs a.2 body)
  intro child
  apply Follows.bind (edge_follows p.optionalSkip prim _ child.storage)
  intro skip
  apply Follows.bind (edge_follows p.optionalEnter prim _ skip)
  intro enter
  apply Follows.bind (edge_follows p.optionalLeave prim _ enter)
  intro exit
  exact Follows.pure _ _ _ rfl

private theorem optional_follows (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (body : Expr) (n : Nat)
    (prior : Trace.Fragment rs) :
    Follows prior.storage Trace.Fragment.storage (optional p prim build rs body n prior) := by
  induction n generalizing prior with
  | zero => exact Follows.pure _ _ _ rfl
  | succ n ih =>
    unfold optional
    apply Follows.bind (optionalStep_follows p prim follow body prior)
    intro next
    exact ih next

private theorem unbounded_follows (p : RepeatProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (body : Expr) (prior : Repeated rs) :
    Follows prior.output.storage Trace.Fragment.storage (unbounded p prim build rs body prior) := by
  unfold unbounded
  apply Follows.bind (state_follows prior.output.storage)
  intro a
  cases h : prior.lastRequired with
  | some last =>
    apply Follows.bind (edge_follows p.plusExit prim _ a.2)
    intro exit
    apply Follows.bind (edge_follows p.plusBack prim _ exit)
    intro after
    exact Follows.pure _ _ _ rfl
  | none =>
    apply Follows.bind (follow rs a.2 body)
    intro child
    apply Follows.bind (edge_follows p.starSkip prim _ child.storage)
    intro skip
    apply Follows.bind (edge_follows p.starEnter prim _ skip)
    intro enter
    apply Follows.bind (edge_follows p.starExit prim _ enter)
    intro exit
    apply Follows.bind (edge_follows p.starBack prim _ exit)
    intro after
    exact Follows.pure _ _ _ rfl

private theorem repeat_follows (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {build : Builder} (follow : FollowsBuilder build) (s : Storage rs)
    (body : Expr) (lo : Nat) (hi : Option Nat) :
    Follows s Trace.Fragment.storage (runRepeat p empty prim build rs s body lo hi) := by
  unfold runRepeat
  apply Follows.bind (atom_follows empty prim s .epsilon)
  intro first
  apply Follows.bind (required_follows p prim follow body lo first none)
  intro last
  cases hi
  · exact unbounded_follows p prim follow body last
  · exact optional_follows p prim follow body _ last.output

private theorem node_follows (p : BuilderProgram) {build : Builder} (follow : FollowsBuilder build) :
    FollowsBuilder (node p build) := by
  intro rs s expr
  cases expr with
  | empty | anchorStart | anchorEnd => simpa only [node] using atom_follows p.epsilon p.primitives s .epsilon
  | literal ch _ => simpa only [node] using atom_follows p.literal p.primitives s (.label (RustNfaBuilderAtoms.literalLabel ch))
  | charSet set _ => simpa only [node] using atom_follows p.charset p.primitives s (.label set)
  | concat => exact concat_follows _ _ _ follow _ _
  | alt => exact alt_follows _ _ follow _ _
  | «repeat» => exact repeat_follows _ _ _ follow _ _ _ _

theorem build_follows (p : BuilderProgram) (fuel : Nat) : FollowsBuilder (build p fuel) := by
  induction fuel with
  | zero => intro rs s expr; exact Follows.none _ _
  | succ n ih =>
    intro rs s expr
    unfold build
    split
    · exact node_follows p ih rs s expr
    · exact Follows.none _ _

theorem for_tree_schedule (tree : Parsed) {f : Trace.Fragment (ArenaPlan.reserve tree)}
    (full : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f) :
    (forTree tree).schedule = CompilerRefusal.attempts f.storage := by
  have same : (forTree tree).all = some f := (for_tree_all tree).trans full
  have steps := build_follows pinnedBuilder _ (ArenaPlan.reserve tree) (.initial _) tree.expr f same
  exact steps.symm

def run (tree : Parsed) (p : Policy) :
    Except (Failure (ArenaPlan.reserve tree)) (Trace.Fragment (ArenaPlan.reserve tree)) :=
  (forTree tree).run p

private theorem find_with_reason (p : Policy) (xs : List (Attempt rs)) :
    xs.findSome? (fun a => (a.blocked p).map (fun r => (a,r))) =
      (xs.find? (fun a => (a.blocked p).isSome)).bind
        (fun a => (a.blocked p).map (fun r => (a,r))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : a.blocked p <;> simp [h,ih]

theorem run_exact {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    (full : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f) :
    run tree p = match CompilerRefusal.first p f.storage with
      | none => .ok f
      | some a => match a.blocked p with
        | some r => .error (.refused a r)
        | none => .error .invalidDomain := by
  rw [run,Script.run_adequate,for_tree_all,full,for_tree_schedule tree full]
  unfold classify
  rw [find_with_reason, ← CompilerRefusal.first]
  cases first : CompilerRefusal.first p f.storage with
  | none => rfl
  | some a =>
    cases h : a.blocked p with
    | some r => simp [h]
    | none =>
      have bad := (CompilerRefusal.first_prefix first).2.2
      simp [h] at bad

private theorem classify_ok {p : Policy} {v : Option α} {xs : List (Attempt rs)} {x : α}
    (ok : classify p v xs = .ok x) : v = some x := by
  unfold classify at ok
  split at ok
  · cases ok
  · cases v with
    | none => cases ok
    | some y => cases ok; rfl

theorem run_collect {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    (ok : run tree p = .ok f) : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f := by
  rw [run,Script.run_adequate,for_tree_all] at ok
  exact classify_ok ok

theorem run_success {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    (ok : run tree p = .ok f) : CompilerRefusal.first p f.storage = none := by
  rw [run_exact (run_collect ok)] at ok
  split at ok
  · assumption
  · split at ok <;> cases ok

theorem run_refusal {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    {a : Attempt (ArenaPlan.reserve tree)} {why : Reason}
    (full : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f)
    (denied : run tree p = .error (.refused a why)) :
    CompilerRefusal.first p f.storage = some a ∧ a.blocked p = some why := by
  rw [run_exact full] at denied
  split at denied
  · cases denied
  · rename_i op first
    split at denied
    · rename_i reason blocked
      cases denied
      exact ⟨first,blocked⟩
    · cases denied

/-- For an original parse admitted by the selected word width, a refusal
reports the first denied primitive, the exact prior storage and its reason. -/
theorem original_refusal {cfg : MatchRelG3RawNfa.NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : SourceMatch.Parse.run cfg pattern = .ok tree)
    (width : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax)
    {p : Policy} {a : Attempt (ArenaPlan.reserve tree)} {why : Reason}
    (denied : run tree p = .error (.refused a why)) :
    a.Valid ∧ (∀ b ∈ CompilerRefusal.attempts a.before, b.blocked p = none) ∧
      a.blocked p = some why := by
  obtain ⟨f,full⟩ := CompilerRefusal.collect_computed parsed width
  obtain ⟨first,reason⟩ := run_refusal full denied
  obtain ⟨valid,priorPaid,_⟩ := CompilerRefusal.first_prefix first
  exact ⟨valid,priorPaid,reason⟩

theorem original_progress {cfg : MatchRelG3RawNfa.NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : SourceMatch.Parse.run cfg pattern = .ok tree)
    (width : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax)
    (p : Policy) : run tree p ≠ .error .invalidDomain := by
  obtain ⟨f,full⟩ := CompilerRefusal.collect_computed parsed width
  rw [run_exact full]
  split
  · intro h; cases h
  · rename_i a first
    have blocked := (CompilerRefusal.first_prefix first).2.2
    cases h : a.blocked p <;> simp [h] at blocked ⊢

theorem graph_exact {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    {mir : String} {program : Compiler.Program} (checked : Compiler.decode mir = some program)
    (ok : run tree p = .ok f) :
    Compiler.fromExpr program (ArenaPlan.reserve tree) tree.expr = some f.graph := by
  rw [← CompilerRefusal.collect_exact tree checked,run_collect ok]
  rfl

theorem graph_closed {tree : Parsed} {p : Policy} {f : Trace.Fragment (ArenaPlan.reserve tree)}
    {mir : String} {program : Compiler.Program} (checked : Compiler.decode mir = some program)
    (ok : run tree p = .ok f) : RustNfaArena.NfaWF (ArenaPlan.reserve tree) f.graph := by
  have got := graph_exact checked ok
  rw [Compiler.from_expr_exact checked] at got
  exact (MatchArena.built got).1

end RegexRel.SourceMatch.Trust.CompilerPrefix
