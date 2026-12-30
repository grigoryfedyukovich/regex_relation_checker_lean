import RegexRel.OneReader.ClassParserClassItems

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (canExtendRange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

/-! Full unit-vs-range dispatcher. A trailing hyphen, or hyphen immediately
followed by a closing bracket, does not consume a second atom. -/
theorem selectItem {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (lookOk : lookaheadCheck img = true) (s : Store)
    (input : String) (pos start : Nat) (cfg : Val) (negated : Bool)
    (acc : List Interval) (log : List Val) (first : Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (item : s 34 = first) (look : s 42 = Cursor.result (peek input pos))
    (fits : pos+1 < 2^64) (P : Store → Prop)
    (unitTail : ∀ t, LoopState t input pos start cfg negated true acc log →
      t 34 = first → canExtendRange input pos = false → Returns (classWorld img d clipFuel) classCode 69 t P)
    (rangeTail : ∀ t, LoopState t input pos start cfg negated true acc log →
      t 34 = first → canExtendRange input pos = true → Returns (classWorld img d clipFuel) classCode 44 t P) :
    Returns (classWorld img d clipFuel) classCode 33 s P := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  cases read : peek input pos with
  | none =>
    simp [read,Cursor.result] at look
    class_step 33 [look]
    class_step 34 []
    class_step 37 []
    apply unitTail
    · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
    · simp [item]
    · simp [canExtendRange,read]
  | some e =>
    simp [read,Cursor.result] at look
    class_step 33 [look]
    by_cases hyphen : e.character = '-'
    · class_step 35 [look,Cursor.entry,hyphen]
      class_step 36 []
      class_step 37 []
      have ahead : runLookahead img (ownerValue input pos) 1 = some (Cursor.result (peekN input pos 1)) :=
        peekN_exact lookOk input pos 1 configRef fits
      class_step 38 [self,owner,ahead]
      cases nextRead : peekN input pos 1 with
      | none =>
        class_step 39 [nextRead,Cursor.result]
        class_step 42 []
        class_step 43 []
        apply unitTail
        · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
        · simp [item]
        · simp [canExtendRange,read,nextRead]
      | some next =>
        class_step 39 [nextRead,Cursor.result]
        by_cases close : next.character = ']'
        · class_step 41 [Cursor.entry,close]
          class_step 42 []
          class_step 43 []
          apply unitTail
          · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
          · simp [item]
          · simp [canExtendRange,read,nextRead,hyphen,close]
        · have neq : 93 ≠ next.character.toNat := fun h => close (Char.toNat_inj.mp h.symm)
          class_step 41 [Cursor.entry,neq]
          class_step 40 []
          class_step 43 []
          apply rangeTail
          · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
          · simp [item]
          · simp [canExtendRange,read,nextRead,hyphen,close]
    · have neq : 45 ≠ e.character.toNat := fun h => hyphen (Char.toNat_inj.mp h.symm)
      class_step 35 [look,Cursor.entry,neq]
      class_step 34 []
      class_step 37 []
      apply unitTail
      · constructor <;> simp [ownerSlot,configSlot,dropSlot,parserRef,self,opening,neg,saw,owner,config,set,drops]
      · simp [item]
      · unfold canExtendRange
        rw [read]
        cases peekN input pos 1 <;> simp [hyphen]

end RegexRel.OneReader.ClassParser
