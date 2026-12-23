module

public import RegexRel.SourceMatch.Trust.ParserReleases

/-! Expose the final machine frame of a checked exit. The ordinary
return has no remaining owning locals or set drop flags. Class bb11
retains exactly its replacement accumulator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ReleasePostState

open ParserReleases
open RustParserRecursive (Parsed)

theorem slot_erased (xs : List (Nat × α)) (reg : Nat) :
    slot (erase xs reg) reg = none := by
  unfold slot
  have absent : (erase xs reg).find? (fun entry => entry.1 == reg) = none := by
    rw [List.find?_eq_none]
    intro entry found
    have other := (List.mem_filter.mp found).2
    simpa using other
  rw [absent]
  rfl

theorem drop_consumes {routine : Routine} {residual : Residual} {pc reg next : Nat} {f after : Frame}
    (ran : (End.drop reg next).run routine residual pc f = some (.next next after)) :
    (∃ value, slot f.live reg = some value ∧ value.droppable = true) ∧
    after.live = erase f.live reg ∧ slot after.live reg = none ∧
    after.flags = f.flags ∧ after.residuals = f.residuals ∧ after.output = f.output ∧
    after.drops = f.drops ++ [(pc,reg)] := by
  unfold End.run Frame.consume at ran
  cases h : slot f.live reg with
  | none => simp [h] at ran
  | some value =>
    by_cases droppable : value.droppable = true
    · simp [h,guard,droppable,Bind.bind,Option.bind] at ran
      subst after
      exact ⟨⟨value,rfl,droppable⟩,rfl,slot_erased _ _,rfl,rfl,rfl,rfl⟩
    · simp [h,guard,droppable,Bind.bind,Option.bind] at ran

inductive Path (routine : Routine) (table : Table) (residual : Residual) :
    Nat → Frame → Nat → Frame → Prop where
  | stop (pc : Nat) (initial : Frame) : Path routine table residual pc initial pc initial
  | step {pc next last : Nat} {before after continued final : Frame} {block : Block}
      (ordinary : (routine == .characterClass && pc == 11) = false)
      (fetched : slot table pc = some block)
      (operations : block.steps.foldlM (Instr.run routine) before = some after)
      (branch : block.tail.run routine residual pc after = some (.next next continued))
      (path : Path routine table residual next continued last final) :
      Path routine table residual pc before last final

structure Closed (routine : Routine) (table : Table) (residual : Residual)
    (pc : Nat) (before : Frame) (returned : Returned) : Prop where
  reached :
    ∃ last atBlock state block,
      Path routine table residual pc before last atBlock ∧
      (routine == .characterClass && last == 11) = false ∧
      slot table last = some block ∧
      block.steps.foldlM (Instr.run routine) atBlock = some state ∧
      block.tail = .ret ∧
      state.live = [] ∧
      (∀ register value, (register,value) ∈ state.flags → value = false) ∧
      state.output = some returned.output ∧ state.drops = returned.drops

structure Resumed (routine : Routine) (table : Table) (residual : Residual)
    (pc : Nat) (before : Frame) (accumulator : CharClass) (drops : List (Nat × Nat)) : Prop where
  classRoutine : routine = .characterClass
  reached :
    ∃ state, Path routine table residual pc before 11 state ∧
      state.live = [(9,.classSet accumulator)] ∧ state.flags = [] ∧ state.residuals = [] ∧
      state.output = none ∧ state.drops = drops

theorem return_state {routine : Routine} {residual : Residual} {pc : Nat} {f : Frame}
    {tail : End} {returned : Returned}
    (ran : tail.run routine residual pc f = some (.returned returned)) :
    tail = .ret ∧ f.live = [] ∧ (∀ register value, (register,value) ∈ f.flags → value = false) ∧
    f.output = some returned.output ∧ f.drops = returned.drops := by
  cases tail with
  | go next => cases ran
  | drop register next =>
    simp only [End.run] at ran
    obtain ⟨_,_,cont⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp cont
    cases last
  | branch flag clear live =>
    simp only [End.run] at ran
    obtain ⟨_,_,cont⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,test⟩ := Option.bind_eq_some_iff.mp cont
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp test
    cases last
  | residual src next =>
    simp only [End.run] at ran
    obtain ⟨_,_,cont⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,publish⟩ := Option.bind_eq_some_iff.mp cont
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp publish
    cases last
  | ret =>
    simp only [End.run] at ran
    obtain ⟨_,allowed,cont⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨out,output,last⟩ := Option.bind_eq_some_iff.mp cont
    simp [guard] at allowed
    obtain ⟨empty,clear⟩ := allowed
    cases last
    refine ⟨rfl,empty,?_,output,rfl⟩
    intro register value live
    cases value with
    | false => rfl
    | true => exact False.elim (clear register live)

private theorem resume_state {f : Frame} {accumulator : CharClass} {drops : List (Nat × Nat)}
    (ran :
      (do
        let [(9,.classSet value)] := f.live | none
        guard (f.output.isNone && f.flags.isEmpty && f.residuals.isEmpty)
        return Outcome.resumeClass value f.drops) = some (.resumeClass accumulator drops)) :
    f.live = [(9,.classSet accumulator)] ∧ f.flags = [] ∧ f.residuals = [] ∧
    f.output = none ∧ f.drops = drops := by
  split at ran
  · rename_i value live
    obtain ⟨_,allowed,last⟩ := Option.bind_eq_some_iff.mp ran
    simp [guard] at allowed
    cases last
    exact ⟨live,allowed.2.1,allowed.2.2,allowed.1,rfl⟩
  · cases ran

theorem run_post {routine : Routine} {table : Table} {residual : Residual}
    {fuel pc : Nat} {before : Frame} {result : Outcome}
    (ran : runBlocks routine table residual fuel pc before = some result) :
    match result with
    | .returned returned => Closed routine table residual pc before returned
    | .resumeClass accumulator drops => Resumed routine table residual pc before accumulator drops := by
  induction fuel generalizing pc before result with
  | zero => cases ran
  | succ fuel ih =>
    rw [runBlocks] at ran
    split at ran
    · rename_i checked
      have fields : routine = .characterClass ∧ pc = 11 := by simpa [Bool.and_eq_true] using checked
      obtain ⟨rfl,rfl⟩ := fields
      cases result with
      | returned value =>
        split at ran
        · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ran
          cases last
        · cases ran
      | resumeClass acc drops =>
        exact ⟨rfl,before,.stop 11 before,resume_state ran⟩
    · rename_i checked
      have ordinary : (routine == .characterClass && pc == 11) = false := by
        cases h : (routine == .characterClass && pc == 11) with
        | false => rfl
        | true => contradiction
      obtain ⟨block,fetched,consumed⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨state,operations,finished⟩ := Option.bind_eq_some_iff.mp consumed
      obtain ⟨step,branch,continued⟩ := Option.bind_eq_some_iff.mp finished
      cases step with
      | returned value =>
        cases continued
        exact ⟨pc,before,state,block,.stop pc before,ordinary,fetched,operations,return_state branch⟩
      | next next after =>
        have rest := ih continued
        cases result with
        | returned value =>
          obtain ⟨last,atBlock,final,lastBody,walk,ending⟩ := rest.reached
          exact ⟨last,atBlock,final,lastBody,.step ordinary fetched operations branch walk,ending⟩
        | resumeClass acc drops =>
          obtain ⟨final,walk,remaining⟩ := rest.reached
          exact ⟨rest.classRoutine,final,.step ordinary fetched operations branch walk,remaining⟩

theorem checked_return {program : Program} {residual : Residual} {routine : Routine} {pc : Nat}
    {live : List (Nat × Value)} {flags : List (Nat × Bool)} {returned : Returned}
    (ran : close program residual routine pc live flags = some returned) :
    ∃ table initial,
      program.find? (fun (other,_) => other == routine) = some (routine,table) ∧
      Frame.enter routine live flags = some initial ∧ Closed routine table residual pc initial returned := by
  unfold close execute at ran
  simp only [Bind.bind] at ran
  obtain ⟨final,unpacked,published⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨other,table⟩,found,framed⟩ := Option.bind_eq_some_iff.mp unpacked
  have matched : (other == routine) = true :=
    List.find?_some (p := fun item : Routine × Table => item.1 == routine) found
  have same := beq_iff_eq.mp matched
  subst other
  obtain ⟨initial,entered,executed⟩ := Option.bind_eq_some_iff.mp framed
  cases final with
  | returned got =>
    cases published
    exact ⟨table,initial,found,entered,run_post executed⟩
  | resumeClass accumulator drops => cases published

end RegexRel.SourceMatch.Trust.ReleasePostState
