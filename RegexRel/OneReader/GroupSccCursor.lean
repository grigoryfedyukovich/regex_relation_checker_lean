import RegexRel.OneReader.GroupSccFrames

/-! Typed cursor contracts proved by running the actual SCC cursor bodies.
The list option and byte-offset model are independent of recursive
invocation. The successful bump path checks the pinned u64 addition. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def ownerOf (input : Val) (chars : List Val) (pos : Nat) (config : Val) : Val :=
  .node "Parser" [input,.node "slice" chars,.nat pos,config]

theorem owner_encoded (input : String) (pos : Nat) (config : Val) :
    Owner input pos config = ownerOf (.str input) ((charIndices input).map Cursor.entry) pos config := rfl

private def peekBb0 : Code := { body := [((⟨4, []⟩),              Rhs.ref                (⟨1, [Step.deref, Step.field 1]⟩))],    last := End.call              (⟨3, []⟩)              "<Vec<(usize, char)> as Deref>::deref"              [Arg.at (⟨4, []⟩)]              1 }
private theorem peekAt0 : code53957[0]? = some peekBb0 := rfl
private def peekBb1 : Code := { body := [((⟨5, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 2]⟩)))],    last := End.call              (⟨2, []⟩)              "core::slice::<impl [(usize, char)]>::get::<usize>"              [Arg.at (⟨3, []⟩), Arg.at (⟨5, []⟩)]              2 }
private theorem peekAt1 : code53957[1]? = some peekBb1 := rfl
private def peekBb2 : Code := { body := [],    last := End.call              (⟨0, []⟩)              "std::option::Option::<&(usize, char)>::copied"              [Arg.at (⟨2, []⟩)]              3 }
private theorem peekAt2 : code53957[2]? = some peekBb2 := rfl
private def peekBb3 : Code := { body := [], last := End.ret }
private theorem peekAt3 : code53957[3]? = some peekBb3 := rfl
private def bumpBb0 : Code := { body := [((⟨2, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨0, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨2, []⟩)]              1 }
private theorem bumpAt0 : code54020[0]? = some bumpBb0 := rfl
private def bumpBb1 : Code := { body := [((⟨4, []⟩), Rhs.ref (⟨0, []⟩))],    last := End.call              (⟨3, []⟩)              "std::option::Option::<(usize, char)>::is_some"              [Arg.at (⟨4, []⟩)]              2 }
private theorem bumpAt1 : code54020[1]? = some bumpBb1 := rfl
private def bumpBb2 : Code := { body := [],    last := End.switch (Arg.at (⟨3, []⟩)) [(0, 5)] (some 3) }
private theorem bumpAt2 : code54020[2]? = some bumpBb2 := rfl
private def bumpBb3 : Code := { body := [((⟨5, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at                  (⟨1, [Step.deref, Step.field 2]⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨5, [Step.field 1]⟩))              4 }
private theorem bumpAt3 : code54020[3]? = some bumpBb3 := rfl
private def bumpBb4 : Code := { body := [((⟨1, [Step.deref, Step.field 2]⟩),              Rhs.use                (Arg.at (⟨5, [Step.field 0]⟩)))],    last := End.goto 5 }
private theorem bumpAt4 : code54020[4]? = some bumpBb4 := rfl
private def bumpBb5 : Code := { body := [], last := End.ret }
private theorem bumpAt5 : code54020[5]? = some bumpBb5 := rfl
private def offsetBb0 : Code := { body := [],    last := End.call              (⟨3, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨1, []⟩)]              1 }
private theorem offsetAt0 : code54060[0]? = some offsetBb0 := rfl
private def offsetBb1 : Code := { body := [],    last := End.call              (⟨2, []⟩)              "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>"              [Arg.at (⟨3, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:112:18: 112:31}"]              2 }
private theorem offsetAt1 : code54060[1]? = some offsetBb1 := rfl
private def offsetBb2 : Code := { body := [((⟨5, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩)))],    last := End.call              (⟨4, []⟩)              "core::str::<impl str>::len"              [Arg.at (⟨5, []⟩)]              3 }
private theorem offsetAt2 : code54060[2]? = some offsetBb2 := rfl
private def offsetBb3 : Code := { body := [],    last := End.call              (⟨0, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨2, []⟩), Arg.at (⟨4, []⟩)]              4 }
private theorem offsetAt3 : code54060[3]? = some offsetBb3 := rfl
private def offsetBb4 : Code := { body := [], last := End.ret }
private theorem offsetAt4 : code54060[4]? = some offsetBb4 := rfl

macro "cursorStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,world,identify,service,transfer,readRef,putRef,frame,parserOwner,ownerOf,option,unit,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

private theorem peekPath (invoke : Invoke) (input : Val) (chars : List Val)
    (pos : Nat) (config : Val) :
    Returns (world fixed {} invoke) code53957 0 (frame (ownerOf input chars pos config))
      (fun t => t 0 = option chars[pos]? ∧ t parserOwner = ownerOf input chars pos config) := by
  cursorStep peekAt0 [peekBb0]
  cases pick : chars[pos]? with
  | none =>
    cursorStep peekAt1 [peekBb1,pick]
    cursorStep peekAt2 [peekBb2,pick]
    refine Returns.done peekAt3 rfl rfl ?_
    simp [Store.set,parserOwner,frame,option,pick,ownerOf]
  | some x =>
    cursorStep peekAt1 [peekBb1,pick]
    cursorStep peekAt2 [peekBb2,pick]
    refine Returns.done peekAt3 rfl rfl ?_
    simp [Store.set,parserOwner,frame,option,pick,ownerOf]

theorem peekRun (input : String) (pos : Nat) (config : Val) :
    HasRun .peek (Owner input pos config) (Cursor.result (peek input pos)) (Owner input pos config) := by
  have body := peekPath (execute fixed {} 0 0) (.str input)
    ((charIndices input).map Cursor.entry) pos config
  have e : option (((charIndices input).map Cursor.entry)[pos]?) =
      Cursor.result (peek input pos) := by
    simp only [List.getElem?_map,peek]
    cases (charIndices input)[pos]? <;> rfl
  apply from_returns .peek input pos config _ _ 0 0
  rw [show fixed.main Id.peek = code53957 by rfl]
  simpa only [owner_encoded, e] using body

private theorem bumpAdd (pos : Nat) (fits : pos + 1 < 2^64) :
    wordBinary "AddWithOverflow" 64 pos 1 = some (.node "" [.nat (pos+1),.bool false]) := by
  change pos+1 < 18446744073709551616 at fits
  have small : pos < 18446744073709551616 := by omega
  simp [wordBinary,small,Nat.not_le_of_gt fits,Nat.mod_eq_of_lt fits]

private theorem bumpSome (invoke : Invoke) (input : Val) (chars : List Val)
    (pos : Nat) (config v : Val)
    (peeked : invoke .peek (ownerOf input chars pos config) =
      some (.node "Some" [v],ownerOf input chars pos config))
    (fits : pos + 1 < 2^64) :
    Returns (world fixed {} invoke) code54020 0 (frame (ownerOf input chars pos config))
      (fun t => t 0 = .node "Some" [v] ∧ t parserOwner = ownerOf input chars (pos+1) config) := by
  simp only [ownerOf] at peeked
  cursorStep bumpAt0 [bumpBb0,peeked]
  cursorStep bumpAt1 [bumpBb1]
  cursorStep bumpAt2 [bumpBb2]
  cursorStep bumpAt3 [bumpBb3,bumpAdd pos fits]
  cursorStep bumpAt4 [bumpBb4]
  refine Returns.done bumpAt5 rfl rfl ?_
  simp [Store.set,parserOwner,frame,ownerOf]

theorem bumpRun (input : String) (pos : Nat) (config : Val) (e : Entry)
    (here : peek input pos = some e) (fits : pos + 1 < 2^64) :
    HasRun .bump (Owner input pos config) (Cursor.result (some e))
      (Owner input (pos+1) config) := by
  obtain ⟨d,b,peeked⟩ := peekRun input pos config
  rw [here,owner_encoded] at peeked
  apply from_returns .bump input pos config _ _ d b
  simp only [owner_encoded,Cursor.result]
  exact bumpSome _ _ _ _ _ _ peeked fits

private theorem bumpNone (invoke : Invoke) (input : Val) (chars : List Val)
    (pos : Nat) (config : Val)
    (peeked : invoke .peek (ownerOf input chars pos config) =
      some (.node "None" [],ownerOf input chars pos config)) :
    Returns (world fixed {} invoke) code54020 0 (frame (ownerOf input chars pos config))
      (fun t => t 0 = .node "None" [] ∧ t parserOwner = ownerOf input chars pos config) := by
  simp only [ownerOf] at peeked
  cursorStep bumpAt0 [bumpBb0,peeked]
  cursorStep bumpAt1 [bumpBb1]
  cursorStep bumpAt2 [bumpBb2]
  refine Returns.done bumpAt5 rfl rfl ?_
  simp [Store.set,parserOwner,frame,ownerOf]

theorem bumpRunEof (input : String) (pos : Nat) (config : Val)
    (here : peek input pos = none) :
    HasRun .bump (Owner input pos config) (Cursor.result none) (Owner input pos config) := by
  obtain ⟨d,b,peeked⟩ := peekRun input pos config
  rw [here,owner_encoded] at peeked
  apply from_returns .bump input pos config _ _ d b
  simp only [owner_encoded,Cursor.result]
  exact bumpNone _ _ _ _ _ peeked

private theorem offsetLeaf (e : Entry) :
    executeLeaf fixed.offsetEnd [unit,Cursor.entry e] = some (.nat e.offset) := rfl

private theorem offsetSomePath (invoke : Invoke) (input : String) (chars : List Val)
    (pos : Nat) (config : Val) (e : Entry)
    (peeked : invoke .peek (ownerOf (.str input) chars pos config) =
      some (Cursor.result (some e),ownerOf (.str input) chars pos config)) :
    Returns (world fixed {} invoke) code54060 0 (frame (ownerOf (.str input) chars pos config))
      (fun t => t 0 = .nat e.offset ∧ t parserOwner = ownerOf (.str input) chars pos config) := by
  simp only [ownerOf] at peeked
  cursorStep offsetAt0 [offsetBb0,peeked]
  cursorStep offsetAt1 [offsetBb1,Cursor.result,constants,layoutName,offsetLeaf]
  cursorStep offsetAt2 [offsetBb2]
  cursorStep offsetAt3 [offsetBb3]
  refine Returns.done offsetAt4 rfl rfl ?_
  simp [Store.set,parserOwner,frame,ownerOf]

private theorem offsetNonePath (invoke : Invoke) (input : String) (chars : List Val)
    (pos : Nat) (config : Val)
    (peeked : invoke .peek (ownerOf (.str input) chars pos config) =
      some (Cursor.result none,ownerOf (.str input) chars pos config)) :
    Returns (world fixed {} invoke) code54060 0 (frame (ownerOf (.str input) chars pos config))
      (fun t => t 0 = .nat input.utf8ByteSize ∧ t parserOwner = ownerOf (.str input) chars pos config) := by
  simp only [ownerOf] at peeked
  cursorStep offsetAt0 [offsetBb0,peeked]
  cursorStep offsetAt1 [offsetBb1,Cursor.result,constants,layoutName]
  cursorStep offsetAt2 [offsetBb2]
  cursorStep offsetAt3 [offsetBb3]
  refine Returns.done offsetAt4 rfl rfl ?_
  simp [Store.set,parserOwner,frame,ownerOf]

theorem offsetRun (input : String) (pos : Nat) (config : Val) :
    HasRun .offset (Owner input pos config) (.nat (currentOffset input pos)) (Owner input pos config) := by
  obtain ⟨d,b,peeked⟩ := peekRun input pos config
  rw [owner_encoded] at peeked
  apply from_returns .offset input pos config _ _ d b
  rw [show fixed.main Id.offset = code54060 by rfl]
  cases h : peek input pos with
  | none =>
    simpa [owner_encoded,currentOffset,h] using
      offsetNonePath (execute fixed {} b d) input _ pos config (h ▸ peeked)
  | some e =>
    simpa [owner_encoded,currentOffset,h] using
      offsetSomePath (execute fixed {} b d) input _ pos config e (h ▸ peeked)

end RegexRel.OneReader.ParserGroup
