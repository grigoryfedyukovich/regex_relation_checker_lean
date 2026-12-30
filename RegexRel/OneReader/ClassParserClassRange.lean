import RegexRel.OneReader.ClassParserClassSelect

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem secondAtomOk {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (s : Store) (input : String)
    (pos start hyphen after : Nat) (cfg : Val) (negated : Bool)
    (acc : List Interval) (log atomLog : List Val) (first second : Val)
    (held : LoopState s input pos start cfg negated true acc log) (item : s 34 = first)
    (read : peek input pos = some ⟨hyphen,'-'⟩)
    (ran : runAtomAudit img d (ownerValue input (pos+1)) cfg start true =
      some (ok second,ownerValue input after,.node "DropLog" atomLog))
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input after start cfg negated true acc (log ++ [atomFrameLog start true atomLog]) →
      t 34 = first → t 49 = .nat hyphen → t 54 = .node "Continue" [second] →
      Returns (classWorld img d clipFuel) classCode 49 t P) :
    Returns (classWorld img d clipFuel) classCode 44 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have bp : invokeBump img (ownerValue input pos) =
      some (opt (some (.node "" [.nat hyphen,.char '-'])),ownerValue input (pos+1)) := by
    simpa [bump,read,Cursor.result,Cursor.entry,opt] using bumpAt cursorOk input pos len fits
  class_step 44 [self,owner,bp]
  class_step 45 []
  class_step 46 [self,opening,config,drops,invokeAtom,nestedDrops,ran]
  class_step 47 []
  class_step 48 []
  apply tail
  · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,atomFrameLog,self,opening,neg,saw,config,set,drops]
  · simp [item]
  · simp
  · simp

theorem secondAtomErr {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (s : Store) (input : String)
    (pos start hyphen : Nat) (cfg : Val) (negated : Bool) (acc : List Interval)
    (log atomLog : List Val) (firstSet literal firstSpan reason next : Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (item : s 34 = atomValue firstSet literal firstSpan)
    (read : peek input pos = some ⟨hyphen,'-'⟩)
    (ran : runAtomAudit img d (ownerValue input (pos+1)) cfg start true =
      some (err reason,next,.node "DropLog" atomLog))
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    Returns (classWorld img d clipFuel) classCode 44 s (classPost (err reason) next) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have bp : invokeBump img (ownerValue input pos) =
      some (opt (some (.node "" [.nat hyphen,.char '-'])),ownerValue input (pos+1)) := by
    simpa [bump,read,Cursor.result,Cursor.entry,opt] using bumpAt cursorOk input pos len fits
  class_step 44 [self,owner,bp]
  class_step 45 []
  class_step 46 [self,opening,config,drops,invokeAtom,nestedDrops,ran]
  class_step 47 []
  class_step 48 []
  class_step 50 []
  class_step 74 [item,atomValue]
  class_step 75 [set,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,err]

theorem rangeUnion {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (unionOk : Union.check img = true) (s : Store) (input : String) (pos start : Nat)
    (cfg : Val) (negated : Bool) (acc range : List Interval) (log : List Val)
    (left right : Char) (lSet rSet lSpan rSpan : Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (first : s 34 = atomValue lSet (opt (some (.char left))) lSpan)
    (second : s 53 = atomValue rSet (opt (some (.char right))) rSpan)
    (lower : s 59 = .char left) (upper : s 60 = .char right)
    (interval : EscapeLiteral.ConstructorWorld.runFromInterval img left right = some (CharSets.charset range))
    (fits : acc.length+range.length < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input pos start cfg negated true (RustCharsetUnion.union u32Max acc range)
      (log ++ [dropped 9 (CharSets.charset acc),dropped 91 (CharSets.charset range),
      dropped 53 (atomValue rSet (opt (some (.char right))) rSpan),dropped 34 (atomValue lSet (opt (some (.char left))) lSpan)]) →
      Returns (classWorld img d clipFuel) classCode 11 t P) :
    Returns (classWorld img d clipFuel) classCode 57 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have uni := union_exact unionOk acc range fits
  class_step 57 [lower,upper,interval]
  class_step 65 [set,uni]
  class_step 66 [set,drops,CharSets.charset]
  class_step 67 [CharSets.charset]
  class_step 68 [second,atomValue]
  class_step 72 [first,atomValue]
  apply tail
  constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,dropped,atomValue,opt,self,opening,neg,saw,owner,config,set,drops,List.append_assoc,CharSets.charset]

end RegexRel.OneReader.ClassParser
