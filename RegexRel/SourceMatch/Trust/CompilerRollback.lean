module

public import RegexRel.SourceMatch.Trust.CompilerPrefix

/-! Every reached compiler attempt owns its recorded prior arena. This
holds for a suspended continuation even when its unrestricted traversal
would eventually leave the compiler's domain. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CompilerRollback

open RustAstAdapter (Expr CheckedSet)
open RustParserRecursive (Parsed)
open MatchRelC2Compile
open MatchRelC2Compile.Trace (Storage Repeated)
open CompilerPrefix
open CompilerRefusal (Attempt Policy Reason attempts)

inductive Tracks {rs : RustNfaArena.Resources} {α : Type} (finish : α → Storage rs) :
    Storage rs → Script rs α → Prop where
  | absent (s : Storage rs) : Tracks finish s (.done none)
  | value (x : α) : Tracks finish (finish x) (.done (some x))
  | step {a : Attempt rs} {next : Unit → Script rs α}
      (appended : attempts a.after = attempts a.before ++ [a])
      (later : Tracks finish a.after (next ())) :
      Tracks finish a.before (.attempt a next)

theorem Tracks.pure (s : Storage rs) (finish : α → Storage rs) (x : α)
    (same : finish x = s) : Tracks finish s (pure x) :=
  same ▸ .value x

theorem Tracks.bind {s : Storage rs} {mid : α → Storage rs} {finish : β → Storage rs}
    {code : Script rs α} {next : α → Script rs β}
    (first : Tracks mid s code) (second : ∀ a, Tracks finish (mid a) (next a)) :
    Tracks finish s (code >>= next) := by
  induction first with
  | absent s => exact .absent s
  | value x => exact second x
  | step appended later ih => exact .step appended ih

/-- Follow only continuations enabled by the active policy. -/
def paid (p : Policy) : Script rs α → List (Attempt rs)
  | .done _ => []
  | .attempt a next =>
    match a.blocked p with
    | none => a :: paid p (next ())
    | some _ => []

theorem paid_admitted (p : Policy) (code : Script rs α) :
    ∀ a ∈ paid p code, a.blocked p = none := by
  induction code with
  | done result => simp [paid]
  | attempt a next ih =>
    cases h : a.blocked p with
    | none =>
      intro b found
      rw [paid,h] at found
      rcases List.mem_cons.mp found with rfl | earlier
      · exact h
      · exact ih () _ earlier
    | some why => simp [paid,h]

theorem Tracks.denied {s : Storage rs} {finish : α → Storage rs} {code : Script rs α}
    (traced : Tracks finish s code) {p : Policy} {a : Attempt rs} {why : Reason}
    (stopped : code.run p = .error (.refused a why)) :
    a.Valid ∧ attempts a.before = attempts s ++ paid p code ∧
    a.blocked p = some why ∧ ∃ rest, code.schedule = paid p code ++ a :: rest := by
  induction traced with
  | absent s => cases stopped
  | value x => cases stopped
  | @step b next appended later ih =>
    simp only [Script.run] at stopped
    cases h : b.blocked p with
    | none =>
      rw [h] at stopped
      obtain ⟨valid,before,reason,rest,schedule⟩ := ih stopped
      refine ⟨valid,?_,reason,rest,?_⟩
      · rw [before,appended,paid,h]
        simp [List.append_assoc]
      · rw [Script.schedule,paid,h,schedule]
        rfl
    | some reason =>
      rw [h] at stopped
      cases stopped
      have member : a ∈ attempts a.after := by simp [appended]
      refine ⟨CompilerRefusal.attempts_valid _ _ member,?_,h,(next ()).schedule,?_⟩
      · simp [paid,h]
      · simp [Script.schedule,paid,h]

private theorem ordered_append {rs : RustNfaArena.Resources} {arena : RustNfaArena.Arena}
    (h : Trace.History rs arena) (tail : List (Attempt rs)) :
    CompilerRefusal.ordered h tail = CompilerRefusal.ordered h [] ++ tail := by
  induction h generalizing tail with
  | start => rfl
  | state _ _ _ ih | epsilon _ _ _ _ ih | transition _ _ _ _ _ ih =>
    simp only [CompilerRefusal.ordered]
    rw [ih,ih [_]]
    simp only [List.append_assoc,List.singleton_append]

private theorem state_tracks (s : Storage rs) : Tracks Prod.snd s (state s) := by
  unfold state
  split
  · exact .absent _
  · rename_i id after ran
    refine Tracks.step (a := ⟨s,after,.state id⟩)
      (next := fun _ => pure (id,after)) ?_ (.value (id,after))
    unfold Trace.state at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem epsilon_tracks (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    Tracks id s (epsilon p s a b) := by
  unfold epsilon
  split
  · exact .absent _
  · rename_i after ran
    refine Tracks.step (a := ⟨s,after,.epsilon (p.epsilonSource.select a b)
      (p.epsilonTarget.select a b)⟩) (next := fun _ => pure after) ?_ (.value after)
    unfold Trace.epsilon at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem transition_tracks (p : PrimitiveProgram) (s : Storage rs)
    (a b : Nat) (label : CheckedSet) : Tracks id s (transition p s a b label) := by
  unfold transition
  split
  · exact .absent _
  · rename_i after ran
    refine Tracks.step (a := ⟨s,after,.transition (p.labelSource.select a b)
      (p.labelTarget.select a b) label⟩) (next := fun _ => pure after) ?_ (.value after)
    unfold Trace.transition at ran
    split at ran
    · cases ran
    · cases ran
      exact ordered_append s.history [_]

private theorem edge_tracks (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :
    Tracks id s (edge e p slots s) := epsilon_tracks _ _ _ _

private theorem atom_tracks (p : AtomProgram) (prim : PrimitiveProgram) (s : Storage rs)
    (k : RustNfaBuilderAtoms.Kind) : Tracks Trace.Fragment.storage s (atom p prim s k) := by
  unfold atom
  apply Tracks.bind (state_tracks s)
  intro x
  apply Tracks.bind (state_tracks x.2)
  intro y
  cases k
  · apply Tracks.bind (Tracks.pure y.2 id y.2 rfl)
    intro z
    exact Tracks.pure _ _ _ rfl
  · apply Tracks.bind (epsilon_tracks prim y.2 _ _)
    intro z
    exact Tracks.pure _ _ _ rfl
  · apply Tracks.bind (transition_tracks prim y.2 _ _ _)
    intro z
    exact Tracks.pure _ _ _ rfl

def TrackedBuilder (b : Builder) : Prop :=
  ∀ rs (s : Storage rs) expr, Tracks Trace.Fragment.storage s (b rs s expr)

private theorem concatTail_tracks (p : ConcatProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (prior : Trace.Fragment rs) (children : List Expr) :
    Tracks Trace.Fragment.storage prior.storage (concatTail p prim b rs prior children) := by
  induction children generalizing prior with
  | nil => exact Tracks.pure _ _ _ rfl
  | cons child rest ih =>
    unfold concatTail
    apply Tracks.bind (track rs prior.storage child)
    intro next
    apply Tracks.bind (edge_tracks p.link prim _ next.storage)
    intro after
    exact ih ⟨after,prior.start,(Ports.of prior.graph (asFragment next.graph)).select p.endAfter⟩

private theorem concat_tracks (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (s : Storage rs) (children : List Expr) :
    Tracks Trace.Fragment.storage s (concat p empty prim b rs s children) := by
  cases children with
  | nil => simpa only [concat] using atom_tracks empty prim s .epsilon
  | cons child rest =>
    unfold concat
    apply Tracks.bind (track rs s child)
    intro next
    exact concatTail_tracks _ _ track next rest

private theorem altTail_tracks (p : AltProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (prior : Trace.Fragment rs) (children : List Expr) :
    Tracks Trace.Fragment.storage prior.storage (altTail p prim b rs prior children) := by
  induction children generalizing prior with
  | nil => exact Tracks.pure _ _ _ rfl
  | cons child rest ih =>
    unfold altTail
    apply Tracks.bind (track rs prior.storage child)
    intro next
    apply Tracks.bind (edge_tracks p.enter prim _ next.storage)
    intro entered
    apply Tracks.bind (edge_tracks p.leave prim _ entered)
    intro after
    exact ih ⟨after,prior.start,prior.accept⟩

private theorem alt_tracks (p : AltProgram) (prim : PrimitiveProgram) {b : Builder}
    (track : TrackedBuilder b) (s : Storage rs) (children : List Expr) :
    Tracks Trace.Fragment.storage s (alt p prim b rs s children) := by
  unfold alt
  apply Tracks.bind (state_tracks s)
  intro x
  apply Tracks.bind (state_tracks x.2)
  intro y
  apply Tracks.bind (altTail_tracks p prim track ⟨y.2,x.1,y.1⟩ children)
  intro after
  exact Tracks.pure _ _ _ rfl

private theorem required_tracks (p : RepeatProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (body : Expr) (n : Nat)
    (prior : Trace.Fragment rs) (last : Option BuilderFragment) :
    Tracks (fun r => r.output.storage) prior.storage (required p prim b rs body n prior last) := by
  induction n generalizing prior last with
  | zero => exact Tracks.pure _ _ _ rfl
  | succ n ih =>
    unfold required
    apply Tracks.bind (track rs prior.storage body)
    intro child
    apply Tracks.bind (edge_tracks p.mandatory prim _ child.storage)
    intro linked
    exact ih ⟨linked,prior.start,(Ports.of prior.graph (asFragment child.graph)).select p.mandatoryEnd⟩
      (some (asFragment child.graph))

private theorem optionalStep_tracks (p : RepeatProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (body : Expr) (prior : Trace.Fragment rs) :
    Tracks Trace.Fragment.storage prior.storage (optionalStep p prim b rs body prior) := by
  unfold optionalStep
  apply Tracks.bind (state_tracks prior.storage)
  intro x
  apply Tracks.bind (track rs x.2 body)
  intro child
  apply Tracks.bind (edge_tracks p.optionalSkip prim _ child.storage)
  intro skip
  apply Tracks.bind (edge_tracks p.optionalEnter prim _ skip)
  intro enter
  apply Tracks.bind (edge_tracks p.optionalLeave prim _ enter)
  intro exit
  exact Tracks.pure _ _ _ rfl

private theorem optional_tracks (p : RepeatProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (body : Expr) (n : Nat) (prior : Trace.Fragment rs) :
    Tracks Trace.Fragment.storage prior.storage (CompilerPrefix.optional p prim b rs body n prior) := by
  induction n generalizing prior with
  | zero => exact Tracks.pure _ _ _ rfl
  | succ n ih =>
    unfold CompilerPrefix.optional
    apply Tracks.bind (optionalStep_tracks p prim track body prior)
    intro next
    exact ih next

private theorem unbounded_tracks (p : RepeatProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (body : Expr) (prior : Repeated rs) :
    Tracks Trace.Fragment.storage prior.output.storage (unbounded p prim b rs body prior) := by
  unfold unbounded
  apply Tracks.bind (state_tracks prior.output.storage)
  intro x
  cases h : prior.lastRequired with
  | some last =>
    apply Tracks.bind (edge_tracks p.plusExit prim _ x.2)
    intro exit
    apply Tracks.bind (edge_tracks p.plusBack prim _ exit)
    intro after
    exact Tracks.pure _ _ _ rfl
  | none =>
    apply Tracks.bind (track rs x.2 body)
    intro child
    apply Tracks.bind (edge_tracks p.starSkip prim _ child.storage)
    intro skip
    apply Tracks.bind (edge_tracks p.starEnter prim _ skip)
    intro enter
    apply Tracks.bind (edge_tracks p.starExit prim _ enter)
    intro exit
    apply Tracks.bind (edge_tracks p.starBack prim _ exit)
    intro after
    exact Tracks.pure _ _ _ rfl

private theorem repeat_tracks (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    {b : Builder} (track : TrackedBuilder b) (s : Storage rs) (body : Expr) (lo : Nat)
    (hi : Option Nat) :
    Tracks Trace.Fragment.storage s (runRepeat p empty prim b rs s body lo hi) := by
  unfold runRepeat
  apply Tracks.bind (atom_tracks empty prim s .epsilon)
  intro first
  apply Tracks.bind (required_tracks p prim track body lo first none)
  intro last
  cases hi
  · exact unbounded_tracks _ _ track _ last
  · exact optional_tracks _ _ track _ _ last.output

private theorem node_tracks (p : BuilderProgram) {b : Builder} (track : TrackedBuilder b) :
    TrackedBuilder (node p b) := by
  intro rs s expr
  cases expr with
  | empty | anchorStart | anchorEnd =>
    simpa only [node] using atom_tracks p.epsilon p.primitives s .epsilon
  | literal ch _ =>
    simpa only [node] using atom_tracks p.literal p.primitives s (.label (RustNfaBuilderAtoms.literalLabel ch))
  | charSet set _ => simpa only [node] using atom_tracks p.charset p.primitives s (.label set)
  | concat => exact concat_tracks _ _ _ track _ _
  | alt => exact alt_tracks _ _ track _ _
  | «repeat» => exact repeat_tracks _ _ _ track _ _ _ _

theorem build_tracks (p : BuilderProgram) (fuel : Nat) : TrackedBuilder (CompilerPrefix.build p fuel) := by
  induction fuel with
  | zero => intro rs s expr; exact .absent _
  | succ n ih =>
    intro rs s expr
    unfold CompilerPrefix.build
    split
    · exact node_tracks p ih rs s expr
    · exact .absent _

theorem for_tree_tracks (tree : Parsed) :
    Tracks Trace.Fragment.storage (.initial _) (forTree tree) := by
  unfold forTree buildFrom
  exact build_tracks _ _ _ _ _

theorem refusal_exact {tree : Parsed} {p : Policy} {a : Attempt (ArenaPlan.reserve tree)} {why : Reason}
    (stopped : CompilerPrefix.run tree p = .error (.refused a why)) :
    a.Valid ∧ attempts a.before = paid p (forTree tree) ∧
    (∀ earlier ∈ attempts a.before, earlier.blocked p = none) ∧
    a.blocked p = some why ∧
    (∃ rest, (forTree tree).schedule = attempts a.before ++ a :: rest) ∧
    MatchRelC1NfaResource.BuilderPrefix (ArenaPlan.reserve tree) a.before.arena := by
  obtain ⟨valid,prior,reason,rest,ordered⟩ := (for_tree_tracks tree).denied stopped
  change attempts a.before = [] ++ paid p (forTree tree) at prior
  simp only [List.nil_append] at prior
  exact ⟨valid,prior,prior ▸ paid_admitted p (forTree tree),reason,⟨rest,prior ▸ ordered⟩,
    a.before.history.certified⟩

end RegexRel.SourceMatch.Trust.CompilerRollback
