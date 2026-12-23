module
public import RegexRel.SourceMatch.Trust.NestedAtom
public import RegexRel.SourceMatch.Trust.NestedLedger

/-! All non-class atom exits, including the early unsupported prefix,
a failed child, both late diagnostics and the group transfer. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedLedger
open ParserFrames (Image)
open ParserReleases (canonical)
open NestedFrames (Attempt group groupEnd)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open LeafFrames (cursor selector)
variable {mir : String}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem group_finish (im : Image mir) (s : ClassRoute.Ready) (i : Nat)
    (tree : RustParserRecursive.Parsed) : Valid (groupEnd canonical im s i tree) := by
  unfold groupEnd
  split
  · exact recorded (Aligned.row rfl rfl (by simp))
  · apply valid_bind
    intro e
    split <;> exact recorded (Aligned.row rfl rfl (by simp))

theorem group_return (im : Image mir) (s : ClassRoute.Ready) (alt : Nat → Attempt)
    (ok : ∀ i, Valid (alt i)) (i : Nat) : Valid (group canonical im s alt i) := by
  rw [group]
  dsimp only
  split
  · unfold LeafFrames.localError
    apply valid_bind
    intro e
    exact recorded (Aligned.row rfl rfl (by simp))
  · rcases ran : alt (i+1) with _|⟨e|tree,log⟩
    · exact vacant
    · exact valid_if _ (valid_before (ok _ _ _ ran) (recorded (Aligned.row rfl rfl (by simp)))) vacant
    · exact valid_if _ (valid_before (ok _ _ _ ran) (group_finish im s i tree)) vacant
  · exact vacant

theorem dispatch_return (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (e : RustParserStream.Entry) (next : Nat) :
    Valid (LeafFrames.dispatch canonical im a p s i e next) := by
  have routes : (cursor im).lexical.parser.routes.atomSpan = 69 ∧
      (cursor im).lexical.parser.routes.atomReturn = 71 := by
    rw [(cursor im).lexical.parser.expected]
    exact ⟨rfl,rfl⟩
  unfold LeafFrames.dispatch
  apply valid_bind
  intro _
  apply valid_bind
  intro span
  split
  · simp only [LeafFrames.literal,routes.1,routes.2]
    apply valid_bind
    intro _
    apply valid_bind
    intro result
    exact recorded (Aligned.row rfl rfl (by simp))
  · unfold LeafFrames.localError
    apply valid_bind
    intro error
    exact recorded (Aligned.row rfl rfl (by simp))
  · unfold LeafFrames.localError
    apply valid_bind
    intro error
    exact recorded (Aligned.row rfl rfl (by simp))
  · exact recorded (Aligned.row rfl rfl (by simp))
  · exact recorded (Aligned.row rfl rfl (by simp))
  · simp only [LeafFrames.escape,routes.2]
    apply valid_bind
    intro result
    exact recorded (Aligned.row rfl rfl (by simp))
  · exact recorded (Aligned.row rfl rfl (by simp))
  · exact vacant

theorem atom (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (bracket alt : Nat → Attempt) (cls : ∀ i, Valid (bracket i)) (ok : ∀ i, Valid (alt i))
    (i : Nat) : Valid (NestedFrames.atom canonical im a p s bracket alt i) := by
  rw [NestedFrames.atom]
  split
  · exact vacant
  · simp only [LeafFrames.missing,LeafFrames.missing_edge,Bind.bind,Option.bind_some]
    apply valid_bind
    intro e
    exact recorded (Aligned.row rfl rfl (by simp))
  · rw [if_pos (LeafFrames.start_edge im)]
    dsimp only
    split
    · unfold NestedFrames.classCall
      rcases h : bracket i with _|⟨answer,log⟩
      · exact vacant
      · simp only [Bind.bind,Option.bind_some,(cursor im).lexical.parser.expected]
        apply valid_before (cls _ _ _ h)
        exact recorded (Aligned.row rfl rfl (by simp))
    · split
      · exact group_return im s alt ok i
      · exact dispatch_return im a p s i _ _

end RegexRel.SourceMatch.Trust.NestedLedger
