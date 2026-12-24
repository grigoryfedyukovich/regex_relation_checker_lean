module

public import RegexRel.SourceMatch.Trust.LiveBuildJournal
public import RegexRel.SourceMatch.Trust.CompilerRollback
public import RegexRel.SourceMatch.Trust.ParserClassTimeline
public import RegexRel.SourceMatch.SizeCount

/-! Extend the parser journal using the suspended primitive calls. A label
reservation can be paid while a later check on that same write is refused.
Only admission of the final check publishes the proposed arena. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

open CompilerRefusal (Attempt Policy Reason allowed)
open CompilerPrefix (Script)
open RustParserRecursive (Parsed)
open RustNfaArena (edgeCount)

inductive Check where
  | argument | stateSlots | stateWidth | edgeSlots | relocation
  deriving DecidableEq, Repr

def checks : List Check := [.argument,.stateSlots,.stateWidth,.edgeSlots,.relocation]

structure BuildCut (rs : RustNfaArena.Resources) where
  attempt : Attempt rs
  check : Check

def BuildCut.reason (p : Policy) (c : BuildCut rs) : Reason :=
  match c.check with
  | .argument => .argument (c.attempt.argument p)
  | .stateSlots => .stateSlots c.attempt.after.arena.length
  | .stateWidth => .stateWidth c.attempt.after.arena.length
  | .edgeSlots => .edgeSlots (edgeCount c.attempt.after.arena)
  | .relocation => .relocation (c.attempt.relocation p)

def BuildCut.denied (p : Policy) (c : BuildCut rs) : Bool :=
  match c.reason p with
  | .argument bytes | .relocation bytes => !allowed p.room bytes
  | .stateSlots requested => decide (p.slots.stateSlots < requested)
  | .stateWidth requested => decide (p.slots.wordMax < requested)
  | .edgeSlots requested => decide (p.slots.edgeSlots < requested)

def BuildCut.expand (a : Attempt rs) : List (BuildCut rs) := checks.map (⟨a,·⟩)

def plan : Script rs α → Plan (BuildCut rs) α
  | .done out => .done out
  | .attempt a next => Plan.walk (BuildCut.expand a) fun _ => plan (next ())

theorem plan_reference (code : Script rs α) :
    (plan code).reference = code.schedule.flatMap BuildCut.expand := by
  induction code with
  | done out => rfl
  | attempt a next ih =>
    rw [plan,Plan.reference_walk,Script.schedule,List.flatMap_cons,ih ()]

def compilerFault (p : Policy) : Fault (BuildCut rs) → CompilerPrefix.Failure rs
  | .invalidDomain => .invalidDomain
  | .denied c => .refused c.attempt (c.reason p)

set_option maxHeartbeats 1000000 in
theorem plan_output (p : Policy) (code : Script rs α) :
    ((plan code).run (BuildCut.denied p)).output.mapError (compilerFault p) = code.run p := by
  induction code with
  | done out => cases out <;> rfl
  | attempt a next ih =>
    simp only [plan,BuildCut.expand,checks,List.map_cons,List.map_nil,Plan.walk]
    cases arg : allowed p.room (a.argument p) <;>
      by_cases states : p.slots.stateSlots < a.after.arena.length <;>
      by_cases width : p.slots.wordMax < a.after.arena.length <;>
      by_cases edges : p.slots.edgeSlots < edgeCount a.after.arena <;>
      cases move : allowed p.room (a.relocation p) <;>
      simp [Plan.run,BuildCut.denied,BuildCut.reason,Receipt.prepend,compilerFault,
        Script.run,Attempt.blocked,arg,states,width,edges,move,Except.mapError]
    exact ih ()

abbrev BuildReceipt (tree : Parsed) :=
  Receipt (BuildCut (ArenaPlan.reserve tree)) (MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree))

def build (p : Policy) (tree : Parsed) : BuildReceipt tree :=
  (plan (CompilerPrefix.forTree tree)).run (BuildCut.denied p)

theorem build_output (p : Policy) (tree : Parsed) :
    (build p tree).output.mapError (compilerFault p) = CompilerPrefix.run tree p :=
  plan_output p (CompilerPrefix.forTree tree)

theorem built_graph {p : Policy} {tree : Parsed} {f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)}
    (finished : (build p tree).output = .ok f) :
    Build.run (ArenaPlan.reserve tree) tree = some f.graph := by
  have agrees := build_output p tree
  rw [finished] at agrees
  have collected := CompilerPrefix.run_collect agrees.symm
  unfold ArenaPlan.collect at collected
  rw [Build.run,Build.fromExpr,collected,Option.bind_some,Build.materialize_eq]

theorem built_captured {p : Policy} {tree : Parsed} {f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)}
    {mir : String} {compiler : Compiler.Program} (decoded : Compiler.decode mir = some compiler)
    (finished : (build p tree).output = .ok f) :
    Compiler.fromExpr compiler (ArenaPlan.reserve tree) (RustParserAnchors.eraseAnchors tree.expr) =
      some f.graph := by
  rw [Compiler.from_expr_exact decoded,← Build.run_eq]
  exact built_graph finished

theorem build_progress {cfg : MatchRelG3RawNfa.NativeConfig} {text : String} {tree : Parsed}
    (parsed : Parse.run cfg text = .ok tree)
    (width : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax) (p : Policy) :
    (build p tree).output ≠ .error .invalidDomain := by
  intro stopped
  have agrees := build_output p tree
  rw [stopped] at agrees
  exact CompilerPrefix.original_progress parsed width p agrees.symm

theorem built_reference {p : Policy} {tree : Parsed} {paid : List (BuildCut (ArenaPlan.reserve tree))}
    {f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)} (finished : build p tree = ⟨paid,.ok f⟩) :
    paid = (CompilerRefusal.attempts f.storage).flatMap BuildCut.expand ∧
      (∀ c ∈ paid, c.denied p = false) ∧
      Build.run (ArenaPlan.reserve tree) tree = some f.graph := by
  have output := congrArg Receipt.output finished
  have agrees := build_output p tree
  rw [output] at agrees
  have schedule := CompilerPrefix.for_tree_schedule tree (CompilerPrefix.run_collect agrees.symm)
  obtain ⟨exactPaid,ok⟩ := Plan.run_success finished
  rw [plan_reference,schedule] at exactPaid
  exact ⟨exactPaid,ok,built_graph output⟩

theorem refused_attempt {p : Policy} {tree : Parsed} {cut : BuildCut (ArenaPlan.reserve tree)}
    (refused : (build p tree).output = .error (.denied cut)) :
    cut.attempt.Valid ∧
      CompilerRefusal.attempts cut.attempt.before = CompilerRollback.paid p (CompilerPrefix.forTree tree) ∧
      (∀ earlier ∈ CompilerRefusal.attempts cut.attempt.before, earlier.blocked p = none) ∧
      cut.attempt.blocked p = some (cut.reason p) ∧
      MatchRelC1NfaResource.BuilderPrefix (ArenaPlan.reserve tree) cut.attempt.before.arena := by
  have agrees := build_output p tree
  rw [refused] at agrees
  obtain ⟨valid,paid,ok,reason,_,arena⟩ := CompilerRollback.refusal_exact agrees.symm
  exact ⟨valid,paid,ok,reason,arena⟩

/-- Parser checks, the finished tree, the size result and compiler checks
share one stream. Tree transfer and construction entry record ownership. -/
inductive Event where
  | parse (cut : ParserClassTimeline.Cut)
  | tree (parsed : Parsed)
  | size (cap : Nat) (count : Except Size.Refusal Nat)
  | openArena
  | build (parsed : Parsed) (cut : BuildCut (ArenaPlan.reserve parsed))

def Event.phase : Event → Phase
  | .parse _ | .tree _ => .parse
  | .size .. => .size
  | .openArena | .build .. => .build

def Event.denied (limits : ParserAllocation.Site → Nat) (bytes : Nat) (p : Policy) : Event → Bool
  | .parse cut => ParserClassTimeline.denied limits bytes cut
  | .size _ (.error _) => true
  | .tree _ | .size _ (.ok _) | .openArena => false
  | .build _ cut => cut.denied p

def continueBuild (p : Policy) (parsePaidCuts : List ParserClassTimeline.Cut) (tree : Parsed) :
    Receipt Event (MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)) :=
  ((build p tree).tag (.build tree)).prepend (parsePaidCuts.map Event.parse ++ [.tree tree,.openArena])

def reference (parse : List ParserClassTimeline.Cut) (tree : Parsed) : List Event :=
  parse.map Event.parse ++ .tree tree :: .openArena ::
    (plan (CompilerPrefix.forTree tree)).reference.map (.build tree)

theorem first_denial (limits : ParserAllocation.Site → Nat) (bytes : Nat) (p : Policy)
    (parsePaidCuts : List ParserClassTimeline.Cut) (tree : Parsed)
    (parsePaid : ∀ c ∈ parsePaidCuts, ParserClassTimeline.denied limits bytes c = false)
    (paid : List Event) (cut : Event) :
    continueBuild p parsePaidCuts tree = ⟨paid,.error (.denied cut)⟩ ↔
      FirstDenial (Event.denied limits bytes p) (reference parsePaidCuts tree) paid cut := by
  let deny := Event.denied limits bytes p
  let prior := parsePaidCuts.map Event.parse ++ [.tree tree,.openArena]
  let building := (plan (CompilerPrefix.forTree tree)).mapCuts (Event.build tree)
  let spec := Plan.walk prior fun _ => building
  have admitted : ∀ c ∈ prior, deny c = false := by
    intro c found
    rcases List.mem_append.mp found with parsed | transferred
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp parsed
      exact parsePaid q mem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at transferred
      rcases transferred with rfl | rfl <;> rfl
  have sameRun : spec.run deny = continueBuild p parsePaidCuts tree := by
    dsimp only [spec,building]
    rw [Plan.run_walk_admitted _ _ _ admitted,Plan.run_mapCuts]
    rfl
  have sameReference : spec.reference = reference parsePaidCuts tree := by
    dsimp only [spec,building]
    rw [Plan.reference_walk,Plan.reference_mapCuts]
    simp [prior,reference,List.append_assoc]
  rw [← sameRun,← sameReference]
  exact Plan.first_denial deny spec paid cut

end RegexRel.SourceMatch.Trust.LiveBuild
