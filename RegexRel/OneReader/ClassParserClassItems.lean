import RegexRel.OneReader.ClassParserClassProof
import RegexRel.RustParserClass

/-! One loop iteration. The compiled atom and the standard-library
lookahead select the unit or range path. Every retired owner is explicit. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def atomFrameLog (start : Nat) (seen : Bool) (log : List Val) : Val :=
  .node "ClassAtomFrame" [parserRef,.nat start,.bool seen,.node "DropLog" log]

def dropped (r : Nat) (v : Val) : Val := .node "Drop" [.ref r [],v]

theorem loopOpen {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (s : Store) (input : String) (pos start : Nat)
    (cfg : Val) (negated seen : Bool) (acc : List Interval) (log : List Val) (e : Entry)
    (held : LoopState s input pos start cfg negated seen acc log)
    (read : peek input pos = some e) (openClass : e.character ≠ ']' ∨ seen = false)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input pos start cfg negated seen acc log →
      Returns (classWorld img d clipFuel) classCode 27 t P) :
    Returns (classWorld img d clipFuel) classCode 11 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have pe : invokePeek img (ownerValue input pos) = some (opt (some (Cursor.entry e))) := by
    simpa [read,Cursor.result,opt] using peekAt cursorOk input pos len fits
  class_step 11 [self,owner,pe]
  class_step 15 []
  by_cases close : e.character = ']'
  · have first : seen = false := openClass.resolve_left (by simp [close])
    class_step 16 [Cursor.entry,close]
    class_step 18 [saw,first]
    apply tail
    constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
  · have neq : (e.character.toNat == 93) = false := charNatNe close
    class_step 16 [Cursor.entry,neq]
    apply tail
    constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]

theorem firstAtomErr (img : Array String) (d : AtomDeps) (clipFuel : Nat) (s : Store)
    (input : String) (pos start : Nat) (cfg : Val) (negated seen : Bool)
    (acc : List Interval) (log atomLog : List Val) (reason next : Val)
    (held : LoopState s input pos start cfg negated seen acc log)
    (ran : runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (err reason,next,.node "DropLog" atomLog)) :
    Returns (classWorld img d clipFuel) classCode 27 s (classPost (err reason) next) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  class_step 27 [self,opening,saw,owner,config,drops,invokeAtom,nestedDrops,ran]
  class_step 28 []
  class_step 29 []
  class_step 32 []
  class_step 75 [set,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,err]

theorem firstAtomOk {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (s : Store)
    (input : String) (pos start after : Nat) (cfg : Val) (negated seen : Bool)
    (acc : List Interval) (log atomLog : List Val) (first : Val)
    (held : LoopState s input pos start cfg negated seen acc log)
    (ran : runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (ok first,ownerValue input after,.node "DropLog" atomLog))
    (len : (charIndices input).length < 2^64) (fits : after < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input after start cfg negated true acc (log ++ [atomFrameLog start seen atomLog]) →
      t 34 = first → t 42 = Cursor.result (peek input after) →
      Returns (classWorld img d clipFuel) classCode 33 t P) :
    Returns (classWorld img d clipFuel) classCode 27 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have pe := peekAt cursorOk input after len fits
  class_step 27 [self,opening,saw,owner,config,drops,invokeAtom,nestedDrops,ran]
  class_step 28 []
  class_step 29 []
  class_step 31 [self,pe]
  apply tail
  · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,atomFrameLog,self,opening,neg,saw,owner,config,set,drops]
  · simp
  · simp

theorem unitUnion {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (unionOk : Union.check img = true) (s : Store) (input : String) (pos start : Nat)
    (cfg : Val) (negated : Bool) (acc item : List Interval) (literal itemSpan : Val) (log : List Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (first : s 34 = atomValue (CharSets.charset item) literal itemSpan)
    (fits : acc.length+item.length < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input pos start cfg negated true (RustCharsetUnion.union u32Max acc item)
      (log ++ [dropped 9 (CharSets.charset acc),dropped 34 (atomValue (CharSets.charset item) literal itemSpan)]) →
      Returns (classWorld img d clipFuel) classCode 11 t P) :
    Returns (classWorld img d clipFuel) classCode 69 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have uni := union_exact unionOk acc item fits
  class_step 69 [set,first,atomValue,uni]
  class_step 70 [set,drops,CharSets.charset]
  class_step 71 []
  class_step 72 [first,atomValue]
  apply tail
  constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,dropped,atomValue,self,opening,neg,saw,owner,config,set,drops,List.append_assoc,CharSets.charset]

end RegexRel.OneReader.ClassParser
