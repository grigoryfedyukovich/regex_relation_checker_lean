import RegexRel.OneReader.ClassParserConcreteAtom
import RegexRel.OneReader.ClassParserSetModel

/-! A successful source-model leaf can be replayed with an explicit
atom-local owner-drop record. The literal payload stores a scalar singleton;
a character-set payload stores the compiled normalized set vector. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy Escape ClassToken acceptsChar)
open RustParserLeaves (ReadLeaf parseClassAtom)
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem token_leaf (p : Policy) (input : String) (start pos after : Nat) (seen : Bool)
    (token : ClassToken) (shape : Escape)
    (read : RustParserClass.token input pos = some (token,after))
    (meaning : token.meaning p (!seen) = .ok shape) :
    parseClassAtom p (!seen) input start pos = .ok ⟨shape,sourceSpan input pos after,after⟩ := by
  unfold RustParserClass.token at read
  cases h : peek input pos with
  | none => simp [h,bind,Option.bind] at read
  | some entry =>
    by_cases slash : entry.character = '\\'
    · cases next : peekN input pos 1 with
      | none => simp [h,slash,next,bind,Option.bind] at read
      | some e =>
        simp [h,slash,next,bind,Option.bind,pure] at read
        obtain ⟨rfl,rfl⟩ := read
        rw [RustParserLeaves.slash_class_atom p (!seen) input start pos entry h slash]
        have eq := show peek input (pos+1) = some e from next
        rw [RustParserLeaves.escape_dispatch p true input (pos+1) e eq]
        have index : pos+1-1 = pos := by omega
        rw [index]
        unfold ClassToken.meaning at meaning
        cases escaped : RegexSourceLanguage.escape true e.character with
        | error reason => simp [escaped,bind,Except.bind] at meaning
        | ok found =>
          cases found with
          | charSet set =>
            simp [escaped,bind,Except.bind,pure,Except.pure] at meaning
            subst shape
            simp [escaped]
          | literal c =>
            simp only [escaped,bind,Except.bind] at meaning
            by_cases admitted : acceptsChar p c = true
            · simp [admitted,pure,Except.pure] at meaning
              subst shape
              simp [escaped,RustParserLeaves.literal,admitted]
            · simp [admitted] at meaning
    · simp [h,slash,bind,Option.bind,pure] at read
      obtain ⟨rfl,rfl⟩ := read
      have allowed : entry.character ≠ ']' ∨ !seen = true := by
        by_cases closer : entry.character = ']'
        · right
          cases seen <;> simp_all [ClassToken.meaning,slash]
        · exact Or.inl closer
      rw [RustParserLeaves.plain_class_atom p (!seen) input start pos entry h slash allowed,meaning]

def leafSet (p : Policy) : Escape → List Interval
  | .literal c => RustCharsetPrimitives.singleton (RustDebugChar.ofChar c)
  | .charSet set => RustCharsetAlphabet.encodeClass p.alphabet set

def leafLiteral : Escape → Option Char
  | .literal c => some c
  | .charSet _ => none

theorem encodedLeaf_shape (p : Policy) (leaf : ReadLeaf) :
    encodedLeaf p leaf = ok (atomValue (CharSets.charset (leafSet p leaf.lexical))
      (opt ((leafLiteral leaf.lexical).map Val.char)) (span leaf.span.start leaf.span.stop)) := by
  cases leaf with
  | mk lexical sp next => cases lexical <;> rfl

theorem leafAcc (p : Policy) (shape : Escape)
    (bounded : match shape with | .literal _ => True | .charSet set => RustCharsetAlphabet.Encodable set) :
    AccOK (leafSet p shape) := by
  cases shape with
  | literal c => exact singleAcc c
  | charSet set =>
    have r := RustCharsetAlphabet.encode_class_correct p.alphabet set bounded
    exact ⟨r.1,r.2.1⟩

end RegexRel.OneReader.ClassParser
