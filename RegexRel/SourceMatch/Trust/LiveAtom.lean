module
public import RegexRel.SourceMatch.Trust.LiveBase

/-! Dispatch a reached atom without replaying a class scanner or a child
alternation. Only the explicit class-call marker contributes reservations
for the class. The remaining accumulator and local cleanup events are silent. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open MatchRelB2MirEndpoint (defaultAddress)
open LeafFrames (cursor selector)
open NestedFrames (Attempt)
open RecursiveCleanup (Run)
open RustParserRecursive (Parsed nextChar)
variable {mir : String}

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open ClassCleanup in
private theorem walk_free (c : ScopedFrames.Context mir) (im : EscapeRoute.Image mir)
    (start fuel : Nat) (seen : Bool) (i count : Nat) :
    (walk canonical im c.p c.s start fuel seen i count).events.flatMap c.cost = [] := by
  induction fuel generalizing seen i count with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    dsimp only
    by_cases head : im.cls.program.headPeek = 15
    · rw [ite_eq_left head]
      generalize ClassLoop.head (ClassRoute.controls im.cls) seen
        (ClassRoute.peek im.cls.cursor.program c.s.state i) = edge
      by_cases eof : edge = 17
      · subst edge; rfl
      by_cases close : edge = 19
      · subst edge
        cases ClassRoute.take im.cls.cursor.program c.s.state i with
        | none => rfl
        | some step =>
          rcases step with ⟨_, next⟩
          by_cases good : im.cls.program.closeBump = 20 <;> simp only [good, ite_true, ite_false] <;> rfl
      by_cases item : edge = 27
      · subst edge
        cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) c.s.state seen i with
        | none =>
          dsimp only
          rcases incomplete_temporaries im c.p c.s (!seen) i with temps | temps <;>
            rw [temps] <;> rfl
        | some token =>
          rcases token with ⟨tok,k⟩
          dsimp only
          cases (member im c.p c.s.state.input (!seen) i k tok).output with
          | error hit =>
            rcases member_temporaries im c.p c.s.state.input (!seen) i k tok with temps | temps | temps <;>
              rw [temps] <;> rfl
          | ok value =>
            cases tok <;> exact ih true k (count + 1)
      · split <;> first | contradiction | rfl
    · rw [ite_eq_right head]; rfl

open ClassCleanup in
private theorem class_free (c : ScopedFrames.Context mir) (i : Nat) :
    (classNode c.im.base defaultAddress c.p c.s i).events.flatMap c.cost = [] := by
  change (ranges c.im.base defaultAddress c.p c.s i).events.flatMap c.cost = []
  have free : (entries canonical c.im.base.base.norm.classes.sh.esc c.p c.s i).events.flatMap c.cost = [] := by
    rw [entries]
    split
    · rfl
    · exact walk_free _ _ _ _ _ _ _
  rw [ranges]
  dsimp only
  rw [(decode_exact c.im.base.checked).2.1,Run.prepend,List.flatMap_append,free,List.nil_append]
  split
  · rfl
  · split <;> rfl

def group (c : ScopedFrames.Context mir) (alt : Leaf) (stack : Stack) (i : Nat) :
    Step Attempt :=
  if Atom.groupTarget (selector c.image) (nextChar c.s.state.input (i+1)) = some 30 then
    (alt stack (i+1)).bind fun child =>
      .pure (NestedFrames.group c.program c.image c.s (fun _ => child) i)
  else .pure (NestedFrames.group c.program c.image c.s (fun _ => none) i)

private theorem group_cost (c : ScopedFrames.Context mir) (prior : Nat → Run Parsed) (i : Nat) :
    (RecursiveCleanup.group RecursiveCleanup.canonical (selector c.image) c.s.state.input prior i).events.flatMap c.cost =
    if Atom.groupTarget (selector c.image) (nextChar c.s.state.input (i+1)) = some 30 then
      (prior (i+1)).events.flatMap c.cost else [] := by
  rw [RecursiveCleanup.group]
  split
  · rename_i hit
    rw [ite_eq_left hit]
    dsimp only [Run.prepend]
    rw [List.flatMap_append]
    refine (congrArg (fun tail => (prior (i+1)).events.flatMap c.cost ++ tail) ?_).trans (List.append_nil _)
    split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl
  · split <;> first | contradiction | rfl

theorem group_exact (c : ScopedFrames.Context mir) (n : Nat) (alt : Leaf) (ih : AltOK c n alt)
    (stack : Stack) (i : Nat) :
    (group c alt stack i).erase = spec c
      (RecursiveCleanup.group RecursiveCleanup.canonical (selector c.image) c.s.state.input
        (timeline c n).alt i).events
      (NestedFrames.group c.program c.image c.s (native c n).alt i) := by
  rw [group,spec,group_cost]
  have choice := Atom.group_target_exact (nextChar c.s.state.input (i+1))
  rw [← LeafFrames.selector_exact c.image] at choice
  by_cases opening : nextChar c.s.state.input (i+1) = some '?'
  · rw [ite_eq_left opening] at choice
    simp only [choice,show some (23 : Nat) ≠ some 30 by decide, ite_false,
      Step.erase_pure,NestedFrames.group,ClassLiveReceipt.follow]
  · rw [ite_eq_right opening] at choice
    rw [ite_eq_left choice,ite_eq_left choice,Step.erase_bind,ih,spec,ClassLiveReceipt.follow_bind]
    simp only [ClassLiveReceipt.Receipt.bind,ClassLiveReceipt.Receipt.pure,Step.erase_pure,
      ClassLiveReceipt.Receipt.prepend,List.nil_append,NestedFrames.group,choice]

def atom (c : ScopedFrames.Context mir) (alt : Leaf) : Leaf :=
  fun stack i =>
    match CursorRoute.bump (cursor c.image).program {c.s.state with pos := i} with
    | none => .pure none
    | some ⟨none,_,_⟩ => .pure (LeafFrames.missing c.program c.image c.s i)
    | some ⟨some e,next,_⟩ =>
      if Parser.branchTarget (selector c.image).initial "0" = some 5 then
        let target := (selector c.image).select.target e.character
        if target = 16 then ⟨LiveClassRepeat.atom c stack i,[i]⟩
        else if target = 17 then group c alt stack i
        else .pure (LeafFrames.dispatch c.program c.image defaultAddress c.p c.s i e next)
      else .pure none

theorem atom_exact (c : ScopedFrames.Context mir) (n : Nat) (alt : Leaf) (ih : AltOK c n alt) :
    LeafOK c (n+1) (atom c alt) := by
  intro stack i
  have cur : c.im.base.base.norm.classes.sh.esc.cls.cursor = cursor c.image := by
    unfold cursor
    rw [c.same]
  change (atom c alt stack i).erase =
    spec c (ParserClassTimeline.atom RecursiveCleanup.canonical c.im defaultAddress c.p c.s
      (timeline c n).alt i).events
      (NestedFrames.atom c.program c.image defaultAddress c.p c.s
        (NestedFuel.bracket c.program c.image c.im.base c.p c.s) (native c n).alt i)
  unfold atom NestedFrames.atom ParserClassTimeline.atom ClassCleanup.atom RecursiveCleanup.leafWith
  simp only [cur,← show selector c.image = (cursor c.image).lexical.parser.base.atom from rfl,
    LeafFrames.start_edge, true_and, ite_true]
  cases CursorRoute.bump (cursor c.image).program {c.s.state with pos := i} with
  | none => rfl
  | some row =>
    rcases row with ⟨_|e,next,log⟩
    · rfl
    · dsimp only
      by_cases cls : (selector c.image).select.target e.character = 16
      · simp only [cls,ite_true,Run.prepend,spec,List.singleton_append,List.flatMap_cons,
          class_free,List.append_nil]
        exact LiveClassRepeat.erase_atom c stack i
      · by_cases sub : (selector c.image).select.target e.character = 17
        · simp only [ite_eq_right cls,ite_eq_left sub]
          exact group_exact c n alt ih stack i
        · simp only [ite_eq_right cls,ite_eq_right sub]
          rfl

end RegexRel.SourceMatch.Trust.Live
