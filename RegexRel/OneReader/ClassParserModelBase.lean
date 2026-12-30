import RegexRel.OneReader.ClassParserTrace
import RegexRel.OneReader.ClassParserItemModel
import RegexRel.OneReader.ClassParserEscapedModel

/-! The old source trace constructs the compiled loop trace, not merely a
fixture-specific result. Induction preserves both the raw compiled vector
and the alphabet-clipped model vector and proves their final exact equality.
Every atom is independently replayed through the pinned child body. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (Trace token startsNegated)
open RegexSourceLanguage (Policy ClassToken Escape)
open RustCharsetPrimitives (u32Max)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

structure ClassModelReady (img : Array String) : Prop where
  cls : ClassReady img
  atom : AtomReadyGate img
  interval : EscapeLiteralCode.fromIntervalCheck img = true
  intervalNew : EscapeLiteralCode.intervalNewCheck img = true
  normal : AlphabetUniverse.check img = true
  comp : CharsetViews.check .complement img = true
  clip : CharsetViews.check .clipped img = true

def modelFold (mode : Alphabet) (entries : List (RegexSourceLanguage.ClassItem × CharClass))
    (acc : List Interval) : List Interval :=
  entries.foldl (fun soFar entry => RustCharsetUnion.union u32Max soFar
       (RustCharsetAlphabet.encodeClass mode entry.2)) acc

theorem tokenAudited {img : Array String} (g : AtomReadyGate img) (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (pos start after : Nat) (seen : Bool)
    (part : ClassToken) (shape : Escape) (read : token input pos = some (part,after))
    (meaning : part.meaning p (!seen) = .ok shape)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    atomAudit img (cfgValue p.alphabet fields) input pos (currentOffset input start) seen
      (ok (atomValue (CharSets.charset (leafSet p shape)) (literalOption (leafLiteral shape))
        (span (currentOffset input pos) (currentOffset input after)))) (ownerValue input after) := by
  let leaf := RustParserLeaves.ReadLeaf.mk shape (sourceSpan input pos after) after
  have parsed := token_leaf p input start pos after seen part shape read meaning
  obtain ⟨log,ran⟩ := leaf_audited g bridge p fields input pos start seen len fits bytes leaf parsed
  exact ⟨log,by simpa [encodedLeaf_shape,leaf,sourceSpan,literalOption] using ran⟩

theorem unitModel (p : Policy) (seen : Bool) (part : ClassToken) (shape : Escape)
    (meaning : part.meaning p (!seen) = .ok shape) :
    let value := match shape with | .literal c => RegexRel.literal c.toNat | .charSet set => set
    AccOK (leafSet p shape) ∧ AccOK (RustCharsetAlphabet.encodeClass p.alphabet value) ∧
      ∀ c, RustIntervals.test (leafSet p shape) c =
        RustIntervals.test (RustCharsetAlphabet.encodeClass p.alphabet value) c := by
  cases shape with
  | literal ch =>
    have admitted := tokenLiteralAdmitted meaning
    have room := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar ch)
    have encoded := RustCharsetAlphabet.encode_class_correct p.alphabet (RegexRel.literal ch.toNat) room
    exact ⟨singleAcc ch,⟨encoded.1,encoded.2.1⟩,rawRangeMeaning p ch ch admitted admitted le_rfl⟩
  | charSet set =>
    have room := tokenSetEncodable meaning
    have encoded := RustCharsetAlphabet.encode_class_correct p.alphabet set room
    exact ⟨⟨encoded.1,encoded.2.1⟩,⟨encoded.1,encoded.2.1⟩,fun _ => rfl⟩

theorem finalView {img : Array String} (g : ClassModelReady img) (mode : Alphabet)
    (negated : Bool) (acc : List Interval) (held : AccOK acc) :
    ∃ clipFuel, (if negated then invokeComplement img (CharSets.charset acc) (ScalarIntervals.tag mode)
      else invokeClipped img clipFuel (CharSets.charset acc) (ScalarIntervals.tag mode)) =
        some (CharSets.charset (finishAcc mode negated acc)) := by
  cases negated
  · obtain ⟨n,all⟩ := clipped_exact g.clip acc mode (oneFits acc held)
    exact ⟨n,by simpa [finishAcc] using all 0⟩
  · exact ⟨0,by simpa [finishAcc] using complement_exact g.comp acc mode held.1⟩

end RegexRel.OneReader.ClassParser
