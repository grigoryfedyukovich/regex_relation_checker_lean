module

public import RegexRel.SourceMatch.Trust.NativeQuantSpan
public import RegexRel.SourceMatch.Trust.NestedFuel

/-! The strict recursive parser invokes the live repeat span constructor.
Its sufficient-fuel equation preserves the complete attempt, including
the diagnostics, parser return blocks and owner events. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeQuantFuel

open LeafFrames (cursor)
open ParserFrames (Image)
open MatchRelB2MirEndpoint (defaultAddress)
open NestedFrames (Layer Handler Brackets Attempt)
open NativeVectorFrames (cat branches)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
open NativeQuantSpan (Code)
open NestedFuel (Room Agree)

variable {mir : String}

def loop (code : Code mir) (base : Layer) (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (atom : Handler) : Nat → Layer
  | 0 => base
  | n+1 =>
    let prev := loop code base program im p s atom n
    let cur := cursor im
    ⟨atom prev.alt,
      cat program cur s (fun i => NativeQuantSpan.lift code program im p s i (prev.leaf i)) prev.cat,
      branches program cur s prev.cat prev.branches,
      NestedFrames.alternate program cur s prev.cat prev.branches⟩

theorem reference_extent {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (atom : Handler)
    (atoms : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl
      defaultAddress p s)) (n i : Nat) {base : RustParserRecursive.Parsed} {log : NestedFrames.Trace}
    (ran : (NativeVectorFrames.layer program im p s atom n).leaf i = some (.ok base,log)) :
    NativeQuantSpan.BaseExtent s i base := by
  have leaf := NativeVectorFrames.native_leaf_value decoded im cl same defaultAddress p s atom atoms n i base log ran
  have span := (ChildExtents.layer_extents im.base defaultAddress p s n).1 i base leaf
  rw [ChildExtents.layer_to_sites] at leaf
  have source := ((ParserSites.layer_eq p s.state.input n).1 i).symm.trans
    (congrArg ParserSites.forget leaf)
  have forward := ((RustParserRecursive.phases_progress p s.state.input n).1 i base source).1
  exact ⟨forward.le,span⟩

theorem agree (code : Code mir) (base : Layer) {program : Program}
    (decoded : ParserReleases.decode mir = some program) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base) (p : Policy)
    (s : ClassRoute.Ready) (bracket : Brackets) (classes : NestedFrames.BracketSpec cl p bracket)
    (n : Nat) :
    let atom := NestedFuel.handler program im p s bracket
    Agree s.state.input n (loop code base program im p s atom n)
      (NativeVectorFrames.layer program im p s atom n) := by
  let atom := NestedFuel.handler program im p s bracket
  have atoms := NestedFrames.atom_exact decoded im cl same defaultAddress p s _ (classes s)
  induction n with
  | zero =>
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> unfold Room at * <;> omega
  | succ n ih =>
    obtain ⟨leaf,cats,tails,alt⟩ := ih
    obtain ⟨adv,weak⟩ := NestedProgress.moved decoded im cl same defaultAddress p s atom atoms n
    dsimp only
    rw [loop,NativeVectorFrames.layer]
    refine ⟨NestedFuel.leaf_step program im p s (bracket s) n _ _ alt,?_,
      NestedFuel.branches_step program (cursor im) s n _ _ cats weak _ _ tails,
      NestedFuel.alt_step program (cursor im) s n _ _ cats weak _ _ tails⟩
    intro call i parts enough
    dsimp only
    unfold NestedFuel.handler at *
    rw [cat]
    dsimp only
    rw [leaf i (by unfold Room at *; omega)]
    have liftExact := NativeQuantSpan.lift_exact code program im p s i
      ((NativeVectorFrames.layer program im p s
        (NestedFrames.atom program im defaultAddress p s (bracket s)) n).leaf i)
      (fun _ _ ran => reference_extent decoded im cl same p s _ atoms n i ran)
    rw [liftExact]
    exact NestedFuel.cat_step program (cursor im) s n _ adv _ _ cats call i parts enough

def grammar (code : Code mir) (base : Layer) (program : Program) (im : Image mir) (p : Policy)
    (bracket : Brackets) (s : ClassRoute.Ready) : Attempt :=
  (loop code base program im p s (NestedFuel.handler program im p s bracket)
    (RecursiveFrames.fuel s.state.input)).alt s.state.pos

theorem grammar_exact (code : Code mir) (base : Layer) {program : Program}
    (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (bracket : Brackets) (classes : NestedFrames.BracketSpec cl p bracket)
    (s : ClassRoute.Ready) (start : s.state.pos = 0) :
    grammar code base program im p bracket s = NestedFuel.grammar base program im p bracket s := by
  rw [NestedFuel.grammar_exact base decoded im cl same p bracket classes s start]
  exact (agree code base decoded im cl same p s bracket classes _).2.2.2 s.state.pos
    (by unfold Room RecursiveFrames.fuel; rw [start]; omega)

def parse (code : Code mir) (program : Program) (im : Image mir) (cl : ClassCleanup.Image mir)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) : Option NestedFrames.Receipt :=
  if width : text.utf8ByteSize < 2^64 then do
    let s := ClassRoute.boot im.base.charset.norm.classes.sh.esc.cls text width
    let (answer,log) ← grammar code NestedFuel.empty program im p (NestedFuel.bracket program im cl p) s
    NestedFrames.complete hint log (LeafRootDiagnostics.finish program im s answer)
  else none

theorem parse_exact (code : Code mir) {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) :
    parse code program im cl hint p text = NestedFuel.parse program im cl hint p text := by
  unfold parse NestedFuel.parse NestedFuel.parseWith
  split
  · dsimp only
    rw [NestedFuel.bracket_exact,grammar_exact code NestedFuel.empty decoded im cl same p _
      (ClassFrames.erase_run program decoded cl defaultAddress p) _ (by rw [ClassRoute.boot_exact]; rfl)]
  · rfl

end RegexRel.SourceMatch.Trust.NativeQuantFuel
