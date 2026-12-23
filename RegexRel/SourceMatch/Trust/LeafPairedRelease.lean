module

public import RegexRel.SourceMatch.Trust.LeafTryMoves
public import RegexRel.SourceMatch.Trust.NestedOwnership

/-! Select the checked FromResidual service by routine and ordinary
program counter, inside the release block that actually calls it.
All other steps use the decoded moves, flags, publication and drops. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafPairedRelease

open LeafResidualCalls (bodyNumber releaseSites)
open LeafResidualInline (serviceAt)
open ParserReleases (Routine Program Table Frame Block Instr End Outcome Returned)
open PublicMatchExecution (ImageText)

variable {mir inlineMir : String}

def step (cert : LeafResidualInline.Certificate mir inlineMir) (r : Routine) (pc : Nat)
    (frame : Frame) (op : End) : Option ParserReleases.Step :=
  match op with
  | .residual _ _ => op.run r (serviceAt cert (bodyNumber r) pc) pc frame
  | _ => op.run r ParserReleases.identityResidual pc frame

theorem step_exact (cert : LeafResidualInline.Certificate mir inlineMir) (r : Routine) (pc : Nat)
    (frame : Frame) (op : End)
    (present : ∀ src next, op = .residual src next → (bodyNumber r,pc,src,next) ∈ releaseSites) :
    step cert r pc frame op = op.run r ParserReleases.identityResidual pc frame := by
  cases op with
  | residual src next =>
    dsimp only [step]
    rw [LeafResidualInline.selected_service_exact cert r pc src next (present src next rfl)]
  | go _ | drop _ _ | branch _ _ _ | ret => rfl

def runBlocks (cert : LeafResidualInline.Certificate mir inlineMir) (r : Routine)
    (table : Table) : Nat → Nat → Frame → Option Outcome
  | 0, _, _ => none
  | fuel + 1, pc, frame => do
    if r == .characterClass && pc == 11 then
      let [(9, .classSet accumulator)] := frame.live | none
      guard (frame.output.isNone && frame.flags.isEmpty && frame.residuals.isEmpty)
      return .resumeClass accumulator frame.drops
    let block ← ParserReleases.slot table pc
    let after ← block.steps.foldlM (Instr.run r) frame
    match ← step cert r pc after block.tail with
    | .returned value => return .returned value
    | .next target remaining => runBlocks cert r table fuel target remaining

private theorem slot_mem {α : Type} {table : List (Nat × α)} {pc : Nat} {block : α}
    (lookup : ParserReleases.slot table pc = some block) : (pc,block) ∈ table := by
  obtain ⟨⟨reg,value⟩,found,same⟩ := Option.map_eq_some_iff.mp lookup
  have key := List.find?_some found
  simp only [beq_iff_eq] at key
  cases key
  cases same
  exact List.mem_of_find?_eq_some found

theorem admitted_residual {r : Routine} {table : Table} {block : Block} {pc src next : Nat}
    (tableKnown : (r,table) ∈ ParserReleases.canonical)
    (found : ParserReleases.slot table pc = some block) (res : block.tail = .residual src next) :
    (bodyNumber r,pc,src,next) ∈ releaseSites := by
  apply List.mem_flatMap.mpr
  refine ⟨(r,table),tableKnown,?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(pc,block),slot_mem found,by simp [res]⟩

theorem runBlocks_exact (cert : LeafResidualInline.Certificate mir inlineMir) (r : Routine)
    (table : Table) (listed : (r,table) ∈ ParserReleases.canonical) (fuel pc : Nat) (frame : Frame) :
    runBlocks cert r table fuel pc frame =
      ParserReleases.runBlocks r table ParserReleases.identityResidual fuel pc frame := by
  induction fuel generalizing pc frame with
  | zero => rfl
  | succ n ih =>
    rw [runBlocks,ParserReleases.runBlocks]
    split
    · rfl
    · cases found : ParserReleases.slot table pc with
      | none => rfl
      | some block =>
        simp only [Bind.bind,Option.bind_some]
        cases states : block.steps.foldlM (Instr.run r) frame with
        | none => rfl
        | some after =>
          simp only [Option.bind_some, step_exact cert r pc after block.tail
            (fun src next tail => admitted_residual listed found tail)]
          cases block.tail.run r ParserReleases.identityResidual pc after with
          | none => rfl
          | some change =>
            cases change with
            | returned value => rfl
            | next target remaining => exact ih target remaining

def execute (cert : LeafResidualInline.Certificate mir inlineMir) (p : Program)
    (r : Routine) (pc : Nat) (locals : List (Nat × ParserReleases.Value))
    (flags : List (Nat × Bool)) : Option Outcome := do
  let (_,table) ← p.find? fun (k,_) => k == r
  let frame ← Frame.enter r locals flags
  runBlocks cert r table (table.length + 1) pc frame

theorem execute_exact (cert : LeafResidualInline.Certificate mir inlineMir) {p : Program}
    (decoded : ParserReleases.decode mir = some p) (r : Routine) (pc : Nat)
    (locals : List (Nat × ParserReleases.Value)) (flags : List (Nat × Bool)) :
    execute cert p r pc locals flags =
      ParserReleases.execute p ParserReleases.identityResidual r pc locals flags := by
  rcases (ParserReleases.decode_exact decoded).1 with rfl
  unfold execute ParserReleases.execute
  cases found : ParserReleases.canonical.find? (fun (k,_) => k == r) with
  | none => rfl
  | some row =>
    rcases row with ⟨k,table⟩
    have key := List.find?_some found
    change (k == r) = true at key
    rcases beq_iff_eq.mp key with rfl
    have listed := List.mem_of_find?_eq_some found
    simp only [Bind.bind,Option.bind_some]
    cases bound : Frame.enter k locals flags with
    | none => rfl
    | some frame => exact runBlocks_exact cert k table listed _ _ _

def close (cert : LeafResidualInline.Certificate mir inlineMir) (p : Program)
    (r : Routine) (pc : Nat) (locals : List (Nat × ParserReleases.Value))
    (flags : List (Nat × Bool) := []) : Option Returned := do
  let .returned answer ← execute cert p r pc locals flags | none
  return answer

theorem close_exact (cert : LeafResidualInline.Certificate mir inlineMir) {p : Program}
    (decoded : ParserReleases.decode mir = some p) (r : Routine) (pc : Nat)
    (locals : List (Nat × ParserReleases.Value)) (flags : List (Nat × Bool)) :
    close cert p r pc locals flags = ParserReleases.close p ParserReleases.identityResidual r pc locals flags := by
  unfold close ParserReleases.close
  rw [execute_exact cert decoded]
  rfl

end RegexRel.SourceMatch.Trust.LeafPairedRelease
