module

public import RegexRel.SourceMatch.Trust.LeafFrames
public import RegexRel.SourceMatch.Trust.NestedConcat

/-! Reconstructed from the original group selectors, cleanup model,
decoded return blocks and the retained fuel argument. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open ParserFrames (Image)
open ParserReleases (Program)
open RustParserRecursive (Parsed nextChar)
open LeafFrames (selector)
variable {mir : String}

def groupEnd (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (i : Nat) (tree : Parsed) : Attempt :=
  match Atom.groupEnd (selector im) s.state.input i tree with
  | .ok out =>
    leave program .atom i 53 [(56,.tree out)] [] [⟨.transfer,50,⟨.groupTree,1⟩⟩] ⟨.groupTree,0⟩
  | .error f => do
    let e ← FaultReturn.beforeDefault im.faults f
    match RustParserStream.peek s.state.input tree.next with
    | none => leave program .atom i 37 [(28,.tree tree),(34,.error e)] [] [] ⟨.groupTree,1⟩
    | some _ => leave program .atom i 49 [(28,.tree tree),(42,.error e)] [] [] ⟨.groupTree,1⟩

def group (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (alt : Nat → Attempt) (i : Nat) : Attempt :=
  let q := selector im
  match Atom.groupTarget q (nextChar s.state.input (i+1)) with
  | some 23 =>
    let fault := ParserSites.decline .groupPrefix (RustParserStream.sourceSpan s.state.input i (i+2))
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group
    LeafFrames.localError program im i 29 23 fault
  | some 30 => do
    let (child,log) ← alt (i+1)
    match child with
    | .error e =>
      if Parser.branchTarget q.child "1" = some 34 then
        before log (leave program .atom i 34 [(29,.broken e)] [] [] ⟨.groupTree,0⟩)
      else none
    | .ok tree =>
      if Parser.branchTarget q.child "0" = some 33 then before log (groupEnd program im s i tree)
      else none
  | _ => none

private theorem group_end_exact (im : Image mir) (s : ClassRoute.Ready) (i : Nat) (tree : Parsed) :
    erase (groupEnd ParserReleases.canonical im s i tree) =
      some (project (match Atom.groupEnd (selector im) s.state.input i tree with
        | .error e => RecursiveCleanup.failed RecursiveCleanup.canonical.groupFailure 71
            ⟨.groupTree,1⟩ s.state.input i e
        | .ok value => ⟨.ok value,[⟨.transfer,50,⟨.groupTree,1⟩⟩]⟩)) := by
  unfold groupEnd
  cases answer : Atom.groupEnd (selector im) s.state.input i tree with
  | ok value => rfl
  | error e =>
    dsimp only
    rw [FaultReturn.before_default_exact]
    cases RustParserStream.peek s.state.input tree.next <;> rfl

theorem group_exact (im : Image mir) (s : ClassRoute.Ready) (alt : Nat → Attempt)
    (prior : Nat → RecursiveCleanup.Run Parsed)
    (calls : ∀ j, erase (alt j) = some (project (prior j))) (i : Nat) :
    erase (group ParserReleases.canonical im s alt i) =
      some (project (RecursiveCleanup.group RecursiveCleanup.canonical (selector im) s.state.input prior i)) := by
  unfold group RecursiveCleanup.group
  have choice := Atom.group_target_exact (nextChar s.state.input (i+1))
  rw [← LeafFrames.selector_exact im] at choice
  rw [choice]
  by_cases marker : nextChar s.state.input (i+1) = some '?'
  · rw [ite_eq_left marker]
    simp only [Atom.group,choice,ite_eq_left marker,LeafFrames.localError,
      FaultReturn.before_default_exact,Bind.bind,Option.bind_some]
    rfl
  · simp only [choice,ite_eq_right marker]
    obtain ⟨log,ran⟩ := obtain_run (alt (i+1)) (prior (i+1)) (calls (i+1))
    simp only [ran,Bind.bind,Option.bind_some]
    have rejected : Parser.branchTarget (selector im).child "1" = some 34 := by
      rw [LeafFrames.selector_exact im]; rfl
    have returned : Parser.branchTarget (selector im).child "0" = some 33 := by
      rw [LeafFrames.selector_exact im]; rfl
    cases read : (prior (i+1)).output with
    | error e =>
      simp only [ParserFrames.raw,Except.mapError,rejected,ite_true]
      rfl
    | ok child =>
      simp only [ParserFrames.raw,Except.mapError,returned,ite_true]
      rw [erase_before, group_end_exact]
      rfl

end RegexRel.SourceMatch.Trust.NestedFrames
