module
public import RegexRel.SourceMatch.Fix04.Route
public import RegexRel.SourceMatch.Trust.BranchSpanJoins
public import RegexRel.SourceMatch.Trust.NativeVectorFrames

/-! Recover the value of the checked leaf call, then execute both
pinned span constructors using the byte positions it returned. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchSpanJoins

open ParserFrames (Image)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RustParserRepeat (Bounds)
open RustParserStream (Entry currentOffset peek sourceSpan)
open MatchRelB2MirEndpoint (Address)
variable {mir : String}
theorem native_leaf_value {program : ParserReleases.Program}
    (checked : ParserReleases.decode mir = some program) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (atom : NestedFrames.Handler)
    (classes : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n i : Nat) (base : Parsed) (trace : NestedFrames.Trace)
    (ran : (NativeVectorFrames.layer program im p s atom n).leaf i = some (.ok base,trace)) :
    (RepeatParser.layer im.base a p s n).leaf i = .ok base := by
  have agreed := (NativeVectorFrames.layer_agrees checked im cl same a p s atom classes n).1 i
  rw [agreed] at ran
  have projected := (NestedFrames.layer_exact checked im a p s atom _ classes n).1 i
  rw [ran] at projected
  have output := (NativeVectorFrames.cleanup_layer_output im cl same a p s n).1 i
  have answer := (Prod.mk.inj (Option.some.inj projected)).1
  change .ok base = ParserFrames.raw _ at answer
  rw [output] at answer
  cases hit : (RepeatParser.layer im.base a p s n).leaf i with
  | error e => rw [hit] at answer; contradiction
  | ok got =>
    rw [hit] at answer
    cases Except.ok.inj answer
    rfl

/-- From the actual native vector layer's returned atom and checked
bound, derive both byte operands, Span::new, and the joined tree. -/
theorem native_repeat_fields {program : ParserReleases.Program}
    (checked : ParserReleases.decode mir = some program) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (atom : NestedFrames.Handler)
    (classes : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n i : Nat) (base : Parsed) (trace : NestedFrames.Trace) (b : Bounds)
    (ran : (NativeVectorFrames.layer program im p s atom n).leaf i = some (.ok base,trace))
    (bound : QuantFrames.readQuantifier im p s base.next = some (.bounds b))
    (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    ∃ opener closer, peek s.state.input base.next = some opener ∧
      peek s.state.input (b.next-1) = some closer ∧ closer.character.utf8Size = 1 ∧
      QuantFrames.transferredTree im s base b = (do
        let suffix ← newChecked mir opener.offset (closer.offset+1)
        let joined ← joinChecked mir base.expr.span suffix
        return ⟨.repeat base.expr b.lo b.hi joined,b.next⟩) := by
  obtain ⟨newBody,joinBody⟩ := constructors_bound mir image
  have leaf := native_leaf_value checked im cl same a p s atom classes n i base trace ran
  obtain ⟨opener,closer,first,last,one,joined⟩ :=
    reached_join_fields im a p s n i base b leaf bound joinBody
  refine ⟨opener,closer,first,last,one,?_⟩
  rw [joined,new_admitted _ _ _ newBody]
  simp only [Bind.bind,Option.bind_some]
  cases joinChecked mir base.expr.span ⟨opener.offset,closer.offset+1⟩ <;> rfl

end RegexRel.SourceMatch.Trust.BranchSpanJoins

namespace RegexRel.SourceMatch.Trust.BranchGroupSpans
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (currentOffset sourceSpan)
variable {mir : String}

/-- Closing a group includes the parenthesis after the returned child.
A successful return determines the next cursor and the new byte span. -/
theorem group_fields (im : ParserFrames.Image mir) (s : ClassRoute.Ready)
    (i : Nat) (child out : Parsed)
    (ran : Atom.groupEnd (LeafFrames.selector im) s.state.input i child = .ok out) :
    nextChar s.state.input child.next = some ')' ∧ out.next = child.next + 1 ∧
    out.expr.span = sourceSpan s.state.input i (child.next + 1) := by
  rw [LeafFrames.selector_exact,Atom.group_end_exact,ParserSites.groupEnd] at ran
  split at ran
  · rename_i closed
    cases ran
    refine ⟨closed,rfl,?_⟩
    cases child.expr <;> rfl
  · cases ran

/-- The final initialized child supplies the exclusive end byte.
The cursor argument supplies the return position independently. -/
theorem concat_fields (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (call i : Nat)
    (first second : Expr) (tail : List Expr) (out : Parsed)
    (ran : NativeVectorFrames.concatTree cur s call i (first :: second :: tail) = some out) :
    out.next = i ∧ out.expr.span.start = currentOffset s.state.input call ∧
    out.expr.span.stop = ((first :: second :: tail).getLast?.map (fun e => e.span.stop)).getD
      (currentOffset s.state.input call) := by
  rw [NativeVectorFrames.concatTree,CursorRoute.offset_exact cur s.state s.entries] at ran
  cases ran
  exact ⟨rfl,rfl,rfl⟩

/-- Reconstruct the span passed to the non-singleton alternation exit
from the cursor at the call and the final initialized alternative. -/
theorem alternate_fields (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (call i : Nat)
    (first second : Expr) (tail : List Expr) (out : Parsed) (log : NestedFrames.Trace)
    (ran : NativeVectorFrames.altFinish ParserReleases.canonical cur s call i first
      (second :: tail) = some (.ok out,log)) :
    out.next = i ∧ out.expr.span.start = currentOffset s.state.input call ∧
    out.expr.span.stop = ((first :: second :: tail).getLast?.map (fun e => e.span.stop)).getD
      (currentOffset s.state.input call) := by
  rw [NativeVectorFrames.altFinish,CursorRoute.offset_exact cur s.state s.entries] at ran
  cases ran
  exact ⟨rfl,rfl,rfl⟩
end RegexRel.SourceMatch.Trust.BranchGroupSpans
