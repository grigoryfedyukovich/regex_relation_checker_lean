import RegexRel.OneReader.ClassParserClassWorld
import RegexRel.OneReader.ClassParserAtomProof

/-! Class-loop entry, terminal branches, and reusable loop invariant. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open Lean Elab Tactic
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

structure LoopState (s : Store) (input : String) (pos start : Nat) (cfg : Val)
    (negated seen : Bool) (acc : List Interval) (log : List Val) : Prop where
  self : s 1 = parserRef
  opening : s 2 = .nat start
  neg : s 3 = .bool negated
  saw : s 10 = .bool seen
  owner : s ownerSlot = ownerValue input pos
  config : s configSlot = cfg
  set : s 9 = CharSets.charset acc
  drops : s dropSlot = .node "DropLog" log

def classPost (out owner : Val) (s : Store) : Prop :=
  s 0 = out ∧ s ownerSlot = owner ∧ s 9 = .released

macro "class_step " n:num "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let at_ := mkIdent (Name.mkSimple ("classAt" ++ toString n.getNat))
  let bb := mkIdent (Name.mkSimple ("classBB" ++ toString n.getNat))
  let lmm ← `(Lean.Parser.Tactic.simpLemma| $bb:ident)
  `(tactic| refine Returns.back $at_ (by decide) (by
    simp [advance,$lmm,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
          End.next,dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,unaryValue,
          transfer,readRef,putRef,tags,tryBranch,residual,retire,opt,ok,err,
          parserRef,ownerSlot,configSlot,dropSlot,ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_)

theorem peekAt {img : Array String} (checked : LinkedBodies.check img = true)
    (input : String) (pos : Nat)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    invokePeek img (ownerValue input pos) = some (Cursor.result (peek input pos)) :=
  peek_exact checked input pos configRef len fits

theorem bumpAt {img : Array String} (checked : LinkedBodies.check img = true)
    (input : String) (pos : Nat)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    invokeBump img (ownerValue input pos) =
      some (Cursor.result (bump input pos).1,ownerValue input (bump input pos).2) :=
  bump_exact checked input pos configRef len fits

def hasCaret (input : String) (pos : Nat) : Bool :=
  (peek input pos).map Entry.character == some '^'

theorem classEntry {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (emptyOk : CharSets.checkEmpty img = true)
    (input : String) (pos start : Nat) (cfg : Val)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (P : Store → Prop)
    (tail : ∀ t, LoopState t input (if hasCaret input pos then pos+1 else pos) start cfg
      (hasCaret input pos) false [] [] → Returns (classWorld img d clipFuel) classCode 11 t P) :
    Returns (classWorld img d clipFuel) classCode 0 (classFrame (ownerValue input pos) cfg start) P := by
  have pe := peekAt cursorOk input pos len fits
  have em := CharSets.empty_exact img blank emptyOk
  cases read : peek input pos with
  | none =>
    have pe' : invokePeek img (ownerValue input pos) = some (opt none) := by simpa [read,Cursor.result,opt] using pe
    class_step 0 [classFrame,pe']
    class_step 1 []
    class_step 2 []
    class_step 5 []
    class_step 8 []
    class_step 9 [em]
    class_step 10 []
    apply tail
    constructor <;> simp [classFrame,ownerSlot,configSlot,dropSlot,parserRef,dropLogStart,hasCaret,read]
  | some e =>
    have pe' : invokePeek img (ownerValue input pos) = some (opt (some (Cursor.entry e))) := by
      simpa [read,Cursor.result,opt] using pe
    class_step 0 [classFrame,pe']
    class_step 1 []
    by_cases caret : e.character = '^'
    · have bp : invokeBump img (ownerValue input pos) =
        some (Cursor.result (some e),ownerValue input (pos+1)) := by
        simpa [bump,read] using bumpAt cursorOk input pos len fits
      class_step 3 [Cursor.entry,caret]
      class_step 4 []
      class_step 5 []
      class_step 6 [bp]
      class_step 7 []
      class_step 9 [em]
      class_step 10 []
      apply tail
      constructor <;> simp [classFrame,ownerSlot,configSlot,dropSlot,parserRef,dropLogStart,hasCaret,read,caret]
    · have scalar : 94 ≠ e.character.toNat := fun h => caret (Char.toNat_inj.mp h.symm)
      class_step 3 [Cursor.entry,scalar]
      class_step 2 []
      class_step 5 []
      class_step 8 []
      class_step 9 [em]
      class_step 10 []
      apply tail
      constructor <;> simp [classFrame,ownerSlot,configSlot,dropSlot,parserRef,dropLogStart,hasCaret,read,caret]

def unterminated := "unterminated character class"

theorem loopEof {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (newOk : FrontendErrors.newCheck img = true) (syntaxOk : FrontendErrors.syntaxCheck img = true)
    (s : Store) (input : String) (pos start : Nat) (cfg : Val)
    (negated seen : Bool) (acc : List Interval) (log : List Val)
    (held : LoopState s input pos start cfg negated seen acc log)
    (read : peek input pos = none)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    Returns (classWorld img d clipFuel) classCode 11 s
      (classPost (err (FrontendErrors.error (.node "Syntax" []) unterminated start input.utf8ByteSize FrontendErrors.absent))
        (ownerValue input pos)) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have pe : invokePeek img (ownerValue input pos) = some (opt none) := by
    simpa [read,Cursor.result,opt] using peekAt cursorOk input pos len fits
  have sp := span_exact spanOk start input.utf8ByteSize
  have reason : FrontendErrors.syntaxError img "unterminated character class" (span start input.utf8ByteSize) =
      some (FrontendErrors.error (.node "Syntax" []) unterminated start input.utf8ByteSize FrontendErrors.absent) :=
    FrontendErrors.syntax_exact newOk syntaxOk unterminated start input.utf8ByteSize
  class_step 11 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason]
  class_step 15 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason]
  class_step 17 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  class_step 12 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason,sp]
  class_step 13 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason,FrontendErrors.span,unterminated]
  class_step 14 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason]
  class_step 75 [self,opening,neg,saw,owner,config,set,drops,pe,sp,reason,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,err,FrontendErrors.span,unterminated,owner,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]

theorem closeTail {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (exprOk : Leaves.Id.exprNew.capture.check img = true) (s : Store)
    (start off : Nat) (owner : Val) (acc result : List Interval) (log : List Val)
    (opening : s 2 = .nat start) (closing : s 14 = .nat off)
    (held : s ownerSlot = owner) (set : s 9 = CharSets.charset acc)
    (finished : s 22 = CharSets.charset result) (drops : s dropSlot = .node "DropLog" log)
    (fits : off+1 < 2^64) :
    Returns (classWorld img d clipFuel) classCode 23 s
      (classPost (ok (expr (.node "CharSet" [CharSets.charset result]) start (off+1))) owner) := by
  change s 180 = owner at held
  change s 190 = _ at drops
  have sp := span_exact spanOk start (off+1)
  have ex := expr_exact exprOk (.node "CharSet" [CharSets.charset result]) (span start (off+1))
  class_step 23 [opening,closing,held,set,finished,drops,sp,ex,add_exact off 1 fits]
  class_step 24 [opening,closing,held,set,finished,drops,sp,ex,sp]
  class_step 25 [opening,closing,held,set,finished,drops,sp,ex,ex]
  class_step 26 [opening,closing,held,set,finished,drops,sp,ex]
  class_step 75 [opening,closing,held,set,finished,drops,sp,ex,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,ok,expr,held,CharSets.charset]

theorem loopClose {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (exprOk : Leaves.Id.exprNew.capture.check img = true)
    (s : Store) (input : String) (pos start off : Nat) (mode : Alphabet) (fields : List Val)
    (negated : Bool) (acc result : List Interval) (log : List Val)
    (held : LoopState s input pos start (.node "Config" (ScalarIntervals.tag mode :: fields)) negated true acc log)
    (read : peek input pos = some ⟨off,']'⟩)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (offFits : off+1 < 2^64)
    (view : (if negated then invokeComplement img (CharSets.charset acc) (ScalarIntervals.tag mode)
      else invokeClipped img clipFuel (CharSets.charset acc) (ScalarIntervals.tag mode)) =
      some (CharSets.charset result)) :
    Returns (classWorld img d clipFuel) classCode 11 s
      (classPost (ok (expr (.node "CharSet" [CharSets.charset result]) start (off+1))) (ownerValue input (pos+1))) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 1 = .ref 180 [] at self
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 190 = _ at drops
  have pe : invokePeek img (ownerValue input pos) = some (opt (some (.node "" [.nat off,.char ']']))) := by
    simpa [read,Cursor.result,Cursor.entry,opt] using peekAt cursorOk input pos len fits
  have bp : invokeBump img (ownerValue input pos) =
    some (opt (some (.node "" [.nat off,.char ']'])),ownerValue input (pos+1)) := by
    simpa [bump,read,Cursor.result,Cursor.entry,opt] using bumpAt cursorOk input pos len fits
  class_step 11 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
  class_step 15 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
  class_step 16 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
  class_step 18 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
  class_step 19 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
  cases negated with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at view
    class_step 20 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
    class_step 22 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,configRef,view]
    refine closeTail d clipFuel spanOk exprOk _ start off (ownerValue input (pos+1)) acc result log ?_ ?_ ?_ ?_ ?_ ?_ offFits
    all_goals simp [ownerSlot,configSlot,dropSlot, *] <;> rfl
  | true =>
    simp only [↓reduceIte] at view
    class_step 20 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view]
    class_step 21 [self,opening,neg,saw,owner,config,set,drops,pe,bp,view,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,configRef,view]
    refine closeTail d clipFuel spanOk exprOk _ start off (ownerValue input (pos+1)) acc result log ?_ ?_ ?_ ?_ ?_ ?_ offFits
    all_goals simp [ownerSlot,configSlot,dropSlot, *] <;> rfl

end RegexRel.OneReader.ClassParser
