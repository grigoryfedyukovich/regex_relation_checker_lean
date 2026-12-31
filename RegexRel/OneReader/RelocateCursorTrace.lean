import RegexRel.OneReader.GroupSccCursor
import RegexRel.OneReader.ClosedCliBlocks
import RegexRel.OneReader.ValueEquality

/-! Restrict the original cursor run to its reached recursive branch. Current
offset and bump can invoke peek only at entry, on their original owner. Peek
uses the library table alone. -/
namespace RegexRel.OneReader.Relocate
open ParserGroup (Id Invoke identify fixed code53957 code54020 code54060 frame world)
open ClosedCli (advance_target advance_transfer endCalls plainBody_agree plainRhs targets)
set_option maxRecDepth 16000

def CursorBody (id : Id) : Prop := id = .peek ∨ id = .offset ∨ id = .bump

def cursorChild (parent : Id) (owner : Val) (invoke : Invoke) : Invoke :=
  fun id o => if decide (parent ≠ .peek ∧ id = .peek) && ValueEquality.same o owner
    then invoke id o else none

private theorem cursor_routes {id : Id} (cursor : CursorBody id) :
    let code := fixed.main id
    (code.all fun c => (targets c.last).all fun pc => decide (pc ≠ 0)) = true ∧
    (code.all fun c => c.body.all (plainRhs [] ∘ Prod.snd)) = true ∧
    ((code.drop 1).all fun c => (endCalls c.last).all fun name => (identify name).isNone) = true := by
  rcases cursor with rfl | rfl | rfl <;> decide

private theorem cursor_entry {id : Id} (cursor : CursorBody id) (invoke : Invoke) (owner : Val)
    {c : Code} (at0 : (fixed.main id)[0]? = some c) :
    advance (world fixed {} invoke) c (frame owner) =
      advance (world fixed {} (cursorChild id owner invoke)) c (frame owner) := by
  rcases cursor with rfl | rfl | rfl <;> cases at0
  · rfl
  all_goals
    simp [fixed, code54020, code54060, advance, assignAll, Rhs.eval, Arg.eval, load, store, locate,
      walk, sub, put, Store.set, End.next, world, identify, ParserGroup.transfer, ParserGroup.readRef,
      ParserGroup.putRef, frame, ParserGroup.parserOwner, cursorChild]

/-- Retain the same old run while discarding dispatcher entries that the
captured cursor code cannot reach. The enabled child still executes the old
interpreter. -/
theorem cursor_run_restrict {id : Id} (cursor : CursorBody id) (invoke : Invoke) (owner : Val)
    {blocks : Nat} {out : Store}
    (ran : run (world fixed {} invoke) (fixed.main id) blocks 0 (frame owner) = some out) :
    run (world fixed {} (cursorChild id owner invoke)) (fixed.main id) blocks 0 (frame owner) = some out := by
  let code := fixed.main id
  obtain ⟨targetsOK, bodyOK, callsOK⟩ := cursor_routes cursor
  have assigned (p : Nat) (s : Store) (c : Code) (found : code[p]? = some c) :
      assignAll (world fixed {} invoke) s c.body =
        assignAll (world fixed {} (cursorChild id owner invoke)) s c.body :=
    plainBody_agree (fun _ _ => rfl) (List.all_eq_true.mp bodyOK c (List.mem_of_getElem? found)) s
  refine ClosedCli.run_transfer (inv := fun p s => p = 0 → s = frame owner) ?_
    (fun p s c _ found _ => assigned p s c found) (fun _ => rfl) ran
  intro p s c q t init found moved
  have next : q ≠ 0 := by
    have targets := List.all_eq_true.mp targetsOK c (List.mem_of_getElem? found)
    simpa using List.all_eq_true.mp targets q (advance_target moved)
  refine ⟨?_, fun h => (next h).elim⟩
  by_cases at0 : p = 0
  · subst p
    rw [init rfl] at moved ⊢
    exact (cursor_entry cursor invoke owner found).symm.trans moved
  · apply advance_transfer (assigned p s c found) (fun a _ _ => by cases a <;> rfl) _ moved
    intro name mem args s ans called
    have suffix : (code.drop 1)[p - 1]? = some c := by
      rwa [List.getElem?_drop, show 1 + (p-1) = p by omega]
    have calls := List.all_eq_true.mp callsOK c (List.mem_of_getElem? suffix)
    have outside : identify name = none := by simpa using List.all_eq_true.mp calls name mem
    simpa only [world, outside] using called

end RegexRel.OneReader.Relocate
