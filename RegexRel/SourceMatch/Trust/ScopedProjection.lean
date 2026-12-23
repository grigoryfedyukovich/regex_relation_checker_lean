module

public import RegexRel.SourceMatch.Trust.NestedFuel
public import RegexRel.SourceMatch.Trust.ParserClassTimeline

/-! Compare the raw values of a checked child call with the resource
timeline. Each side retains its own history. A successful result gives
the cursor bounds needed by the caller's next sequential operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedProjection

open ParserFrames (Image raw)
open MatchRelB2MirEndpoint (defaultAddress)
open RustParserRecursive (Parsed Sequence concatNode)
open RegexSourceLanguage (Policy)
open ParserReleases (Program)
open NestedFrames (Handler)

variable {mir : String}

def handler (program : Program) (im : Image mir) (ci : ClassAllocation.Image mir)
    (p : Policy) (s : ClassRoute.Ready) : Handler :=
  NestedFuel.handler program im p s (NestedFuel.bracket program im ci.base p)

def source (ci : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready) (n : Nat) :
    RecursiveCleanup.Layer :=
  ParserClassTimeline.layer RecursiveCleanup.canonical ci defaultAddress p s n

theorem handler_projects {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (ci : ClassAllocation.Image mir) (same : im.base.charset = ci.base.base)
    (p : Policy) (s : ClassRoute.Ready) :
    NestedFrames.HandlerProjects (handler program im ci p s)
      (ClassCleanup.atom RecursiveCleanup.canonical ci.base defaultAddress p s) := by
  unfold handler NestedFuel.handler
  rw [NestedFuel.bracket_exact]
  exact NestedFrames.atom_exact decoded im ci.base same defaultAddress p s _
    (ClassFrames.erase_run program decoded ci.base defaultAddress p s)

def catTree (text : String) (start : Nat) (result : Sequence) : Parsed :=
  ⟨concatNode text start result.next result.expressions,result.next⟩

theorem outputs {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (ci : ClassAllocation.Image mir) (same : im.base.charset = ci.base.base)
    (p : Policy) (s : ClassRoute.Ready) (n : Nat) :
    let g := NativeVectorFrames.layer program im p s (handler program im ci p s) n
    let y := source ci p s n
    (∀ i, ∃ log, g.leaf i = some (raw (y.leaf i).output,log)) ∧
    (∀ i, ∃ log, g.cat i i [] = some (raw ((y.cat i 0).output.map (catTree s.state.input i)),log)) := by
  let h := handler program im ci p s
  let g := NativeVectorFrames.layer program im p s h n
  let old := NestedFrames.layer program im p s h n
  let model := RecursiveCleanup.layerWith RecursiveCleanup.canonical (LeafFrames.cursor im) p s.state
    (CharsetMatch.layer im.base.charset defaultAddress p s 0)
    (ClassCleanup.atom RecursiveCleanup.canonical ci.base defaultAddress p s) n
  let y := source ci p s n
  have atoms := handler_projects decoded im ci same p s
  have agree : NativeVectorFrames.LayersAgree s.state.input g old :=
    NativeVectorFrames.layer_agrees decoded im ci.base same defaultAddress p s h atoms n
  have modeled : NestedFrames.Projects s.state.input old model :=
    NestedFrames.layer_exact decoded im defaultAddress p s h _ atoms n
  have prior : RecursiveCleanup.Projects model (RepeatParser.layer im.base defaultAddress p s n) :=
    NativeVectorFrames.cleanup_layer_output im ci.base same defaultAddress p s n
  rw [RepeatParser.layer_exact,same] at prior
  have timeline : RecursiveCleanup.Projects y (CharsetMatch.layer ci.base.base defaultAddress p s n) :=
    ParserClassTimeline.layer_output ci defaultAddress p s n
  change (∀ i, ∃ log, g.leaf i = some (raw (y.leaf i).output,log)) ∧
    (∀ i, ∃ log, g.cat i i [] = some (raw ((y.cat i 0).output.map (catTree s.state.input i)),log))
  constructor
  · intro i
    have value : (model.leaf i).output = (y.leaf i).output :=
      (prior.1 i).trans (timeline.1 i).symm
    rw [agree.1 i]
    obtain ⟨log,got⟩ := NestedFrames.obtain_run (old.leaf i) (model.leaf i) (modeled.1 i)
    rw [value] at got
    exact ⟨⟨log,(model.leaf i).events⟩,got⟩
  · intro i
    have value : (model.cat i 0).output = (y.cat i 0).output :=
      (prior.2.1 i 0).trans (timeline.2.1 i 0).symm
    rw [agree.2.1 i i [] (ChildExtents.last_ends_empty _ _)]
    let projected : RecursiveCleanup.Run Parsed :=
      ⟨(model.cat i 0).output.map (catTree s.state.input i),(model.cat i 0).events⟩
    have visible : NestedFrames.erase (old.cat i i []) = some (NestedFrames.project projected) :=
      modeled.2.1 i i []
    obtain ⟨log,got⟩ := NestedFrames.obtain_run (old.cat i i []) projected visible
    change old.cat i i [] = some
      (raw ((model.cat i 0).output.map (catTree s.state.input i)),⟨log,(model.cat i 0).events⟩) at got
    rw [value] at got
    exact ⟨⟨log,(model.cat i 0).events⟩,got⟩

theorem concat_progress {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (ci : ClassAllocation.Image mir) (same : im.base.charset = ci.base.base)
    (p : Policy) (s : ClassRoute.Ready) (n i : Nat) {result : Sequence}
    (inside : i ≤ s.state.input.toList.length)
    (ran : ((source ci p s n).cat i 0).output = .ok result) :
    i ≤ result.next ∧ result.next ≤ s.state.input.toList.length := by
  have atoms := handler_projects decoded im ci same p s
  have moves := (NestedProgress.moved decoded im ci.base same defaultAddress p s _ atoms n).2
  obtain ⟨log,got⟩ := (outputs decoded im ci same p s n).2 i
  rw [ran] at got
  exact moves i (catTree s.state.input i result) log inside got

theorem repeat_progress (im : Image mir) (ci : ClassAllocation.Image mir)
    (same : im.base.charset = ci.base.base) (p : Policy) (s : ClassRoute.Ready) (n i : Nat)
    {tree : Parsed}
    (ran : (RecursiveCleanup.repeatValue RecursiveCleanup.canonical im.base.number.grammar p
      s.state.input i ((source ci p s n).leaf i)).output = .ok tree) :
    i < tree.next ∧ tree.next ≤ s.state.input.toList.length := by
  apply NestedProgress.lift_progress im defaultAddress p s n i tree
  rw [RecursiveCleanup.repeat_output,source,
    (ParserClassTimeline.layer_output ci defaultAddress p s n).1 i,← same,← RepeatParser.layer_exact] at ran
  rw [ran]
  rfl

end RegexRel.SourceMatch.Trust.ScopedProjection
