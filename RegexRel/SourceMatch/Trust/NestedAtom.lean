module

public import RegexRel.SourceMatch.Trust.NestedGroup

/-! The atom dispatch consumes the returned class value and resumes at
the checked common atom exit. Groups and ordinary leaves supply their
own result and local ownership effects. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open ParserFrames (Image)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open LeafFrames (cursor selector)
variable {mir : String}

abbrev Handler := (Nat → Attempt) → Nat → Attempt
abbrev Brackets := ClassRoute.Ready → Nat → Attempt

def classCall (program : Program) (im : Image mir) (i : Nat) (child : Attempt) : Attempt := do
  let (out,trace) ← child
  before trace (LeafFrames.record i 16
    (AtomFrames.direct program (cursor im).lexical.parser.routes.atomReturn out))

theorem erase_class_call {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (i : Nat) (child : Attempt) :
    erase (classCall program im i child) = erase child := by
  rcases (ParserReleases.decode_exact checked).1 with rfl
  unfold classCall
  cases child with
  | none => rfl
  | some pair =>
    rcases pair with ⟨answer,log⟩
    have returned : (cursor im).lexical.parser.routes.atomReturn = 71 := by
      rw [(cursor im).lexical.parser.expected]
      rfl
    simp only [Bind.bind,Option.bind_some,returned,AtomFrames.direct_return,LeafFrames.record,Option.map_some]
    rw [erase_before]
    simp [erase]

def atom (program : Program) (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (bracket alt : Nat → Attempt) (i : Nat) : Attempt :=
  match CursorRoute.bump (cursor im).program {s.state with pos := i} with
  | none => none
  | some ⟨none,_,_⟩ => LeafFrames.missing program im s i
  | some ⟨some e,next,_⟩ =>
    if Parser.branchTarget (selector im).initial "0" = some 5 then
      let target := (selector im).select.target e.character
      if target = 16 then classCall program im i (bracket i)
      else if target = 17 then group program im s alt i
      else LeafFrames.dispatch program im a p s i e next
    else none

def BracketSpec (cl : ClassCleanup.Image mir) (p : Policy) (run : Brackets) : Prop :=
  ∀ s i, erase (run s i) =
    some (project (ClassCleanup.classNode cl MatchRelB2MirEndpoint.defaultAddress p s i))

theorem atom_exact {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (bracket : Nat → Attempt)
    (classes : ∀ i, erase (bracket i) = some (project (ClassCleanup.classNode cl a p s i)))
    (alt : Nat → Attempt) (prior : Nat → RecursiveCleanup.Run RustParserRecursive.Parsed)
    (calls : ∀ j, erase (alt j) = some (project (prior j))) (i : Nat) :
    erase (atom program im a p s bracket alt i) =
      some (project (ClassCleanup.atom RecursiveCleanup.canonical cl a p s prior i)) := by
  rw [atom,CursorRoute.bump_exact (cursor im) s.state s.entries s.width]
  cases read : RustParserStream.peek s.state.input i with
  | none =>
    exact LeafFrames.missing_exact decoded im cl same a p s prior i i [0,1,2,5]
      (by rw [CursorRoute.bump_exact (cursor im) s.state s.entries s.width,read])
  | some e =>
    have bumped := CursorRoute.bump_exact (cursor im) s.state s.entries s.width i
    rw [read] at bumped
    have edge : Parser.branchTarget cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.initial "0" =
        some 5 := by rw [← same]; exact LeafFrames.start_edge im
    have moved : CursorRoute.bump cl.base.norm.classes.sh.esc.cls.cursor.program {s.state with pos := i} =
        some ⟨some e,i+1,[0,1,2,3,4,5]⟩ := by
      rw [← same]
      exact bumped
    have sel : cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom = selector im := by
      unfold selector cursor
      rw [same]
    simp only [LeafFrames.start_edge,ite_true]
    by_cases hit : (selector im).select.target e.character = 16
    · rw [ite_eq_left hit,erase_class_call decoded]
      have target : cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character = 16 := by rw [sel]; exact hit
      simp only [ClassCleanup.atom,moved,edge,target,and_self,ite_true]
      exact classes i
    · by_cases grouped : (selector im).select.target e.character = 17
      · rw [ite_eq_right hit,ite_eq_left grouped]
        simp only [ClassCleanup.atom,RecursiveCleanup.leafWith,moved,sel,LeafFrames.start_edge,
          hit,grouped,and_false,ite_false,and_self,ite_true]
        rcases (ParserReleases.decode_exact decoded).1 with rfl
        exact group_exact im s alt prior calls i
      · rw [ite_eq_right hit,ite_eq_right grouped]
        exact LeafFrames.dispatch_exact decoded im cl same a p s prior i e _ _ bumped hit grouped


end RegexRel.SourceMatch.Trust.NestedFrames
