import RegexRel.OneReader.ClassParserClassRange

/-! The range-endpoint tests and both diagnostic paths. An unsupported
class-valued endpoint and a reversed literal interval use distinct spans
and diagnostics in the actual MIR. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def literalOption (o : Option Char) : Val := opt (o.map Val.char)

theorem selectRange (img : Array String) (d : AtomDeps) (clipFuel : Nat)
    (s : Store) (input : String) (pos start hyphen : Nat) (cfg : Val) (negated : Bool)
    (acc : List Interval) (log : List Val) (lSet rSet lSpan rSpan : Val)
    (left right : Option Char)
    (held : LoopState s input pos start cfg negated true acc log)
    (first : s 34 = atomValue lSet (literalOption left) lSpan)
    (second : s 54 = .node "Continue" [atomValue rSet (literalOption right) rSpan])
    (dash : s 49 = .nat hyphen) (P : Store → Prop)
    (nonLiteral : ∀ t, LoopState t input pos start cfg negated true acc log →
      t 34 = atomValue lSet (literalOption left) lSpan → t 53 = atomValue rSet (literalOption right) rSpan →
      t 49 = .nat hyphen → (left = none ∨ right = none) →
      Returns (classWorld img d clipFuel) classCode 51 t P)
    (reversed : ∀ t a b, LoopState t input pos start cfg negated true acc log →
      t 34 = atomValue lSet (literalOption left) lSpan → t 53 = atomValue rSet (literalOption right) rSpan →
      t 59 = .char a → t 60 = .char b → left = some a → right = some b → b.toNat < a.toNat →
      Returns (classWorld img d clipFuel) classCode 56 t P)
    (ordered : ∀ t a b, LoopState t input pos start cfg negated true acc log →
      t 34 = atomValue lSet (literalOption left) lSpan → t 53 = atomValue rSet (literalOption right) rSpan →
      t 59 = .char a → t 60 = .char b → left = some a → right = some b → a.toNat ≤ b.toNat →
      Returns (classWorld img d clipFuel) classCode 57 t P) :
    Returns (classWorld img d clipFuel) classCode 49 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  cases left with
  | none =>
    class_step 49 [first,second,atomValue,literalOption]
    apply nonLiteral
    · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
    · simp [first]
    · simp [second] <;> rfl
    · simp [dash] <;> rfl
    · simp <;> rfl
  | some a =>
    class_step 49 [first,second,atomValue,literalOption]
    cases right with
    | none =>
      class_step 52 [literalOption]
      apply nonLiteral
      · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
      · simp [first]
      · simp <;> rfl
      · simp [dash] <;> rfl
      · simp <;> rfl
    | some b =>
      class_step 52 [literalOption]
      by_cases rev : b.toNat < a.toNat
      · class_step 53 [literalOption,rev]
        refine reversed _ a b ?_ ?_ ?_ ?_ ?_ rfl rfl rev
        · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
        · simp [first]
        · simp <;> rfl
        · simp <;> rfl
        · simp <;> rfl
      · class_step 53 [literalOption,rev]
        refine ordered _ a b ?_ ?_ ?_ ?_ ?_ rfl rfl (Nat.le_of_not_gt rev)
        · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
        · simp [first]
        · simp <;> rfl
        · simp <;> rfl
        · simp <;> rfl

end RegexRel.OneReader.ClassParser
