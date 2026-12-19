module

public import RegexRel.MatchRelB2MirClassRefine
public import RegexRel.MatchRelA3CharsetMergeRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirClassNative

open MatchRelA3Charset
open MatchRelB2MirClassCaptured (captured)
open MatchRelB2MirClass
open RegexSourceLanguage (Policy)
open RustParserClass (ClassWalk)
open RustCharsetPrimitives (u32Max)

/-- The class loop supplies exactly the ordered entries needed by the captured
    vector operations. The same bound controls their intermediate allocation. -/
theorem captured_normalization_call (p : Policy) (input : String) (i : Nat) (negated : Bool)
    (scan : ClassWalk) (parsed : captured.entries p input i = .ok (negated, scan))
    (fits : classSlots (scan.entries.map (fun entry => RustCharsetAlphabet.encodeClass p.alphabet entry.2)) < 2^64) :
    pinnedClass.run pinnedAlphabet pinnedUnion pinnedNormalize (RustCharsetSubtract.subtract u32Max)
        RustCharsetIntersection.intersect p.alphabet negated
        (scan.entries.map (fun entry => RustCharsetAlphabet.encodeClass p.alphabet entry.2)) =
      .ok (RustParserClass.finish p negated scan.entries) ∧
        captured.bracket RustParserClass.finish p input i =
          .ok (RustParserClass.finish p negated scan.entries, scan.stop) := by
  have lawful := (MatchRelB2MirClassRefine.captured_class_entries p input i negated scan parsed).2
  exact ⟨pinned_class_calls_exact p negated scan.entries lawful fits,
    class_call_boundary captured RustParserClass.finish p input i negated scan parsed⟩


end RegexRel.MatchRelB2MirClassNative
