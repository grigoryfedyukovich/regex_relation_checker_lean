module

public import RegexRel.SourceMatch.Trust.CharsetAny13
public import RegexRel.SourceMatch.Trust.LeafDotFrames

/-! The Stage 13 dot-set decoder can execute its callees using the
already admitted alphabet and normalization programs, the actual
singleton constructor receipt, and the Stage 12 subtraction program.
No arbitrary normal-result equality is required at this interface. The
aligned singleton allocation witness and the environmental contracts
are still explicit. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetAnyBridge13

open RustCharsetPrimitives (alphabetIntervals)
open MatchRelB2MirEndpoint (Address)
open CharsetAny13 (Calls run canonical)
open RegexSourceLanguage (Policy)

def calls {mir : String} (image : CharsetMatch.Image mir) (a : Address)
    (program : CharsetAdmission12.Program) : Calls :=
  ⟨LeafDotFrames.alphabetRows image, some,
    ClassMatch.Normalization.run image.norm.program,
    fun n => if n = 10 then (LeafDotFrames.newlineSet a).toOption else none,
    fun lhs rhs => (program.subtract.val.run lhs rhs).toOption⟩

theorem domain_read {mir : String} (image : CharsetMatch.Image mir) (mode : Alphabet) :
    LeafDotFrames.alphabetRows image mode = some (alphabetIntervals mode) := by
  unfold LeafDotFrames.alphabetRows
  rw [image.norm.classes.sh.expected]
  cases mode <;> rfl

theorem normalize_read {mir : String} (image : CharsetMatch.Image mir) (mode : Alphabet) :
    ClassMatch.Normalization.run image.norm.program (alphabetIntervals mode) =
      some (alphabetIntervals mode) := by
  rw [image.norm.expected, ClassMatch.Normalization.run_exact,
    MatchRelA3Charset.pinned_normalize_exact, CharsetAny13.normalize_domain]

theorem exact {mir : String} (image : CharsetMatch.Image mir) (a : Address)
    (program : CharsetAdmission12.Program) (mode : Alphabet) (newline : Bool) (k : Nat) :
    run (calls image a program) canonical mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  apply CharsetAny13.canonical_calls
  · exact domain_read image mode
  · rfl
  · exact normalize_read image mode
  · change (LeafDotFrames.newlineSet a).toOption = _
    rw [LeafDotFrames.newline_exact]; rfl
  · change (program.subtract.val.run (alphabetIntervals mode)
        (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline)).toOption = _
    rw [program.complement_exact]; rfl

theorem Image_exact {mir : String} (im : CharsetAny13.Image (Artifact.rows mir))
    (image : CharsetMatch.Image mir) (a : Address) (program : CharsetAdmission12.Program)
    (mode : Alphabet) (newline : Bool) (k : Nat) :
    run (calls image a program) im.code.val mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  rw [im.code.property]
  exact exact image a program mode newline k

theorem receipt_agrees {mir : String} (im : CharsetAny13.Image (Artifact.rows mir))
    (image : CharsetMatch.Image mir) (a : Address) (program : CharsetAdmission12.Program)
    (p : Policy) (k : Nat) :
    run (calls image a program) im.code.val p.alphabet p.dotMatchesNewline (9+k) 0 {} =
      (LeafDotFrames.run image a p).map LeafDotFrames.Receipt.rows := by
  rw [Image_exact, LeafDotFrames.run_exact]
  simp only [Option.map_some, LeafDotFrames.expected_rows]

end RegexRel.SourceMatch.Trust.CharsetAnyBridge13
