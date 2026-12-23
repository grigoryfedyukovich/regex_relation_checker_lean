module
public import RegexRel.SourceMatch.Trust.BranchVectorCalls
public import RegexRel.SourceMatch.Trust.BranchRepeatCalls
public import RegexRel.SourceMatch.Trust.BranchAtomCalls
public import RegexRel.SourceMatch.Trust.NativeQuantFuel
/-! Simultaneous induction over the executable native vector layer.
The child never supplies its caller's exit PC or assumed register file. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchReachability
open BranchTrace
open NestedFrames (Trace Answer Layer)
open ParserFrames (Image)
open ParserReleases (canonical Program)
open BranchVectorCalls (Sequences Alternatives)
open MatchRelB2MirEndpoint (defaultAddress)
open RegexSourceLanguage (Policy)
open NativeVectorFrames (layer)
variable {mir : String}
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

structure Checked (text : String) (g : Layer) : Prop where
  leaf : ∀ i, ¬ BarConcat.stop text i → AtomOK i (g.leaf i)
  seq : Sequences text g.cat
  arms : Alternatives text g.branches
  alt : ∀ i, Alt text i (g.alt i)

theorem layers (dec : ParserReleases.decode mir = some canonical)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (n : Nat) :
    let atom := NestedFrames.atom canonical im defaultAddress p s
      (ClassFrames.run canonical cl defaultAddress p s)
    Checked s.state.input (layer canonical im p s atom n) := by
  let atom := NestedFrames.atom canonical im defaultAddress p s
    (ClassFrames.run canonical cl defaultAddress p s)
  have projected := NestedFrames.atom_exact dec im cl same defaultAddress p s _
    (ClassFrames.erase_run canonical dec cl defaultAddress p s)
  induction n with
  | zero =>
    exact ⟨fun i _ => zero_error _ _ _ _ _,fun _ _ _ _ => zero_error _ _ _ _ _,
      fun _ _ _ _ _ _ => zero_error _ _ _ _ _,fun _ => zero_error _ _ _ _ _⟩
  | succ n ih =>
    let prev := layer canonical im p s atom n
    let cur := LeafFrames.cursor im
    refine ⟨?_,BranchVectorCalls.sequence cur s _ _
      (fun i live => BranchRepeatCalls.lift im p s i _ (ih.leaf i live)) ih.seq,
      BranchVectorCalls.tails cur s _ _ ih.seq ih.arms,
      BranchVectorCalls.alternate cur s _ _ ih.seq ih.arms⟩
    intro i live
    apply BranchAtomCalls.atom dec im cl defaultAddress p s prev.alt ih.alt i live
    intro t log ran
    have hit := NativeVectorFrames.native_leaf_value dec im cl same defaultAddress p s atom
      projected (n+1) i t log ran
    exact (BranchSpanJoins.base_positions im.base defaultAddress p s (n+1) i t hit).1

theorem native_region (code : NativeQuantSpan.Code mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (start : s.state.pos = 0)
    (answer : Answer) (log : Trace)
    (ran : NativeQuantFuel.grammar code NestedFuel.empty prog im p (NestedFuel.bracket prog im cl p) s =
      some (answer,log)) : Region (5*s.state.pos) (5*s.state.pos+1) 2 answer log ∧
      Post (BarConcat.closed s.state.input) answer := by
  have eq := (ParserReleases.decode_exact dec).1
  subst prog
  have cls : NestedFrames.BracketSpec cl p (ClassFrames.run canonical cl defaultAddress p) :=
    ClassFrames.erase_run canonical dec cl defaultAddress p
  rw [NestedFuel.bracket_exact,NativeQuantFuel.grammar_exact _ _ dec im cl same p _ cls s start,
    NestedFuel.grammar_exact _ dec im cl same p _ cls s start] at ran
  exact (layers dec im cl same p s _).alt s.state.pos answer log ran

theorem native_grammar_clean (code : NativeQuantSpan.Code mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (start : s.state.pos = 0)
    (answer : Answer) (log : Trace)
    (ran : NativeQuantFuel.grammar code NestedFuel.empty prog im p (NestedFuel.bracket prog im cl p) s =
      some (answer,log)) : CleanTrace log :=
  (native_region code dec im cl same p s start answer log ran).1.clean
end RegexRel.SourceMatch.Trust.BranchReachability
