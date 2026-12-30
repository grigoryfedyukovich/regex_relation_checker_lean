import RegexRel.OneReader.BraceCode

namespace RegexRel.OneReader.Brace

open RustParserStream
open Decimal (blank bound syntaxValue)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def lowerMessage := "expected a decimal lower bound after '{'"
def lowerHint := "use forms such as {2}, {2,}, or {2,5}"
def unterminatedMessage := "unterminated repetition"

def missingFrame (input : String) (pos start : Nat) (cfg : Val) : Store :=
  ((blank.set 1 (.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 41 [], .ref 40 []])).set 41 (.nat start)).set 40 (Cursor.parser input pos cfg).encoded

def unterminatedFrame (input : String) (start : Nat) : Store :=
  (blank.set 1 (.node "{closure@src/parser.rs:228:58: 228:60}" [.ref 41 [],.str input])).set 41 (.nat start)

def closureWorld (img : Array String) : World :=
  { Decimal.leafWorld img with call := fun n args s =>
      match n,args with
       | "Parser::<'_>::current_offset",[.ref 40 []] => Decimal.offsetService img s
       | "core::str::<impl str>::len",[.str t] => some (.nat t.utf8ByteSize,s)
       | _,_ => (Decimal.leafWorld img).call n args s }

def runMissing (img : Array String) (input : String) (pos start : Nat) (cfg : Val) : Option Val := do
  guard (missingCheck img && Cursor.check img && Decimal.errorsCheck img)
  let g ← missingRead
  let t ← run (closureWorld img) g 5 0 (missingFrame input pos start cfg)
  return t 0

def runUnterminated (img : Array String) (input : String) (start : Nat) : Option Val := do
  guard (unterminatedCheck img && Decimal.errorsCheck img)
  let g ← unterminatedRead
  let t ← run (closureWorld img) g 4 0 (unterminatedFrame input start)
  return t 0

theorem offset_exact {img : Array String} (cur : Cursor.check img = true)
    (input : String) (pos : Nat) (cfg : Val) (s : Store)
    (held : s 40 = (Cursor.parser input pos cfg).encoded)
    (len : (charIndices input).length < bound) (fits : pos < bound) :
    Decimal.offsetService img s = some (.nat (currentOffset input pos),s) := by
  have eq := Cursor.linked cur input pos cfg (Decimal.ownerFrame s)
    (by simpa [Decimal.ownerFrame,Store.set] using held) len fits
  simp [Decimal.offsetService,eq]

theorem missing_linked {img : Array String}
    (ok : missingCheck img = true) (cur : Cursor.check img = true)
    (err : Decimal.errorsCheck img = true)
    (input : String) (pos start : Nat) (cfg : Val)
    (len : (charIndices input).length < bound) (fits : pos < bound) :
    runMissing img input pos start cfg =
      some (syntaxValue lowerMessage start (currentOffset input pos) (.node "Some" [.str lowerHint])) := by
  have er := err
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  obtain ⟨⟨⟨newOk,synOk⟩,hintOk⟩,spanOk⟩ := er
  have sp : Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
      ((blank.set 1 (.nat start)).set 2 (.nat (currentOffset input pos))) =
      some (.node "Span" [.nat start,.nat (currentOffset input pos)]) := by
    rw [Leaves.runChecked_eq _ _ _ _ spanOk, Leaves.spanNew_exact]
  have sy := FrontendErrors.syntax_exact newOk synOk lowerMessage start (currentOffset input pos)
  simp only [lowerMessage, FrontendErrors.span] at sy
  have hi := FrontendErrors.hint_exact hintOk (.node "Syntax" []) lowerMessage start
    (currentOffset input pos) FrontendErrors.absent lowerHint
  simp only [lowerMessage, lowerHint] at hi
  unfold runMissing
  rw [ok,cur,err,missingLowered ok]
  simp only [Bool.and_self, guard, ↓reduceIte, Option.bind_some]
  change (run (closureWorld img) missingCode 5 0 (missingFrame input pos start cfg)).bind (fun t => some (t 0)) = _
  rw [run]
  simp [missingCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,missingFrame,closureWorld]
  rw [offset_exact cur input pos cfg _ (by simp [Store.set]) len fits]
  simp [store,locate,walk,sub,put,Store.set]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,closureWorld,Decimal.leafWorld,sp]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,closureWorld,Decimal.leafWorld,show FrontendErrors.syntaxError img _ _ = _ from sy]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,closureWorld,Decimal.leafWorld,show FrontendErrors.withHint img _ _ = _ from hi]
  rfl

theorem unterminated_linked {img : Array String} (ok : unterminatedCheck img = true)
    (err : Decimal.errorsCheck img = true) (input : String) (start : Nat) :
    runUnterminated img input start = some (syntaxValue unterminatedMessage start input.utf8ByteSize) := by
  have er := err
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  obtain ⟨⟨⟨newOk,synOk⟩,hintOk⟩,spanOk⟩ := er
  have sp : Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
      ((blank.set 1 (.nat start)).set 2 (.nat input.utf8ByteSize)) =
      some (.node "Span" [.nat start,.nat input.utf8ByteSize]) := by
    rw [Leaves.runChecked_eq _ _ _ _ spanOk, Leaves.spanNew_exact]
  have sy := FrontendErrors.syntax_exact newOk synOk unterminatedMessage start input.utf8ByteSize
  simp only [unterminatedMessage, FrontendErrors.span] at sy
  unfold runUnterminated
  rw [ok,err,unterminatedLowered ok]
  simp only [Bool.and_self, guard, ↓reduceIte, Option.bind_some]
  change (run (closureWorld img) unterminatedCode 4 0 (unterminatedFrame input start)).bind (fun t => some (t 0)) = _
  rw [run]
  simp [unterminatedCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,unterminatedFrame,closureWorld]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,closureWorld,Decimal.leafWorld,sp]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,closureWorld,Decimal.leafWorld,show FrontendErrors.syntaxError img _ _ = _ from sy]
  rfl

end RegexRel.OneReader.Brace
