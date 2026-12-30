import RegexRel.OneReader.CursorModel

/-! Pinned parser construction and lookahead share the parser frame and
the source model of UTF-8 byte positions. -/
namespace RegexRel.OneReader.ParserSteps

open LinkedBodies (Capture ParserState)
open RustParserStream

def newCapture : Capture := ⟨53936, 53943,
  "fn parser::<impl at src/parser.rs:84:1: 84:20>::new(_1: &str, _2: &Config) -> Parser<'_> {",
  [([],
    "_4 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"),
   ([],
    "_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];"),
   (["_0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const 0_usize, config: copy _2 };"],
    "return;")]⟩

def peekNCapture : Capture := ⟨53984, 53995,
  "fn parser::<impl at src/parser.rs:84:1: 84:20>::peek_n(_1: &Parser<'_>, _2: usize) -> std::option::Option<(usize, char)> {",
  [(["_5 = &((*_1).1: std::vec::Vec<(usize, char)>);"],
    "_4 = <Vec<(usize, char)> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"),
   (["_7 = copy ((*_1).2: usize);", "_8 = AddWithOverflow(copy _7, copy _2);"],
    "assert(!move (_8.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _7, copy _2) -> [success: bb2, unwind unreachable];"),
   (["_6 = move (_8.0: usize);"],
    "_3 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _4, move _6) -> [return: bb3, unwind unreachable];"),
   ([],
    "_0 = std::option::Option::<&(usize, char)>::copied(move _3) -> [return: bb4, unwind unreachable];"),
   ([],
    "return;")]⟩

private def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n, path⟩
private def call (n : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ callee args next

private def charIndicesName := "core::str::<impl str>::char_indices"
private def collectName := "<CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>"
private def derefName := "<Vec<(usize, char)> as Deref>::deref"
private def getName := "core::slice::<impl [(usize, char)]>::get::<usize>"
private def copiedName := "std::option::Option::<&(usize, char)>::copied"

private def newCode : List Code :=
  [⟨[], call 4 charIndicesName [arg 1] 1⟩,
   ⟨[], call 3 collectName [arg 4] 2⟩,
   ⟨[(⟨0, []⟩, .make "Parser" [arg 1, arg 3, .nat 0, arg 2])], .ret⟩]

private def peek0 : Code :=
  ⟨[(⟨5, []⟩, .ref ⟨1, [.deref, .field 1]⟩)], call 4 derefName [arg 5] 1⟩
private def peek1 : Code :=
  ⟨[(⟨7, []⟩, .use (arg 1 [.deref, .field 2])),
    (⟨8, []⟩, .wordOp "AddWithOverflow" 64 (arg 7) (arg 2))],
    .check false (arg 8 [.field 1]) 2⟩
private def peek2 : Code :=
  ⟨[(⟨6, []⟩, .use (arg 8 [.field 0]))], call 3 getName [arg 4, arg 6] 3⟩
private def peek3 : Code := ⟨[], call 0 copiedName [arg 3] 4⟩
private def peekNCode : List Code := [peek0, peek1, peek2, peek3, ⟨[], .ret⟩]

private def readRef (s : Store) : Val → Option Val
  | .ref r path => sub (s r) path
  | _ => none

private def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = charIndicesName then
    match args with | [.str input] => some (.node "CharIndices" [.str input], s) | _ => none
  else if name = collectName then
    match args with
    | [.node "CharIndices" [.str input]] => some (.node "slice" ((charIndices input).map Cursor.entry), s)
    | _ => none
  else if name = derefName then
    match args with | [r@(.ref _ _)] => some (r, s) | _ => none
  else if name = getName then
    match args with
    | [.ref r path, .nat index] => do
      let .node "slice" entries ← sub (s r) path | none
      return (if entries[index]?.isSome then .node "Some" [.ref r (path ++ [index])] else .node "None" [], s)
    | _ => none
  else if name = copiedName then
    match args with
    | [.node "None" []] => some (.node "None" [], s)
    | [.node "Some" [r]] => do return (.node "Some" [← readRef s r], s)
    | _ => none
  else none

private def world : World := ⟨fun _ => 0, fun _ => none, service⟩

private def peekNLocal (n : Nat) : Option String :=
  if n = 2 || n = 7 then some "usize" else none

private def declared (image : Array String) : Bool :=
    image[53991]? == some "    let mut _7: usize;"

private def compileNew := compile newCapture.text
private def compilePeekN := compileTyped peekNLocal peekNCapture.text

def checkNew (image : Array String) : Bool :=
  newCapture.check image && decide (compileNew = some newCode)

def checkPeekN (image : Array String) : Bool :=
  peekNCapture.check image && declared image && decide (compilePeekN = some peekNCode)

private def execute (code : Option (List Code)) (fuel : Nat) (caller frame : Store) :
    Option (Val × Store) :=
  code.bind fun g => (run world g fuel 0 frame).map fun out => (out 0, caller)

def runNew (image : Array String) (s : Store) (input : String) (config : Val) :
    Option (Val × Store) :=
  if newCapture.check image then execute compileNew 3 s ((s.set 1 (.str input)).set 2 config)
  else none

private def peekFrame (s : Store) (p : ParserState) (distance : Nat) : Store :=
  ((s.set 10 p.encoded).set 1 (.ref 10 [])).set 2 (.nat distance)

def runPeekN (image : Array String) (s : Store) (p : ParserState) (distance : Nat) :
    Option (Val × Store) :=
  if peekNCapture.check image && declared image then execute compilePeekN 5 s (peekFrame s p distance)
  else none

theorem new_exact (image : Array String) (s : Store) (input : String) (config : Val)
    (admitted : checkNew image = true) :
    runNew image s input config = some ((Cursor.parser input 0 config).encoded, s) := by
  have h := Bool.and_eq_true_iff.mp admitted
  simp only [runNew, h.1, ite_true, of_decide_eq_true h.2]
  rfl

@[local simp] private theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {n m : Nat} (v : Val) (h : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, h]

private theorem runOne {k pc next : Nat}
    {b : Code} {s t : Store} (found : peekNCode[pc]? = some b) (live : b.last ≠ .ret)
    (stepped : advance world b s = some (next,t)) :
    run world peekNCode (k + 1) pc s = run world peekNCode k next t := by
  obtain ⟨mid, assignment, stepped⟩ := Option.bind_eq_some_iff.mp stepped
  simp [run, found, assignment, live, stepped]

private theorem add_exact (pos distance : Nat) (fits : pos + distance < 2 ^ 64) :
    wordBinary "AddWithOverflow" 64 pos distance =
      some (.node "" [.nat (pos + distance), .bool false]) := by
  change pos + distance < 18446744073709551616 at fits
  have posFits : pos < 18446744073709551616 := by omega
  have distanceFits : distance < 18446744073709551616 := by omega
  have noOverflow : ¬ 18446744073709551616 ≤ pos + distance := Nat.not_le_of_gt fits
  simp [wordBinary, posFits, distanceFits, noOverflow, Nat.mod_eq_of_lt fits]

private def ready (t : Store) (n : Nat) : Store :=
  t.set 8 (.node "" [.nat n, .bool false])

private theorem safe_cursor (t : Store) (p : ParserState) (distance : Nat)
    (owner : t 10 = p.encoded) (self : t 1 = .ref 10 []) (d : t 2 = .nat distance)
    (fits : p.pos + distance < 2 ^ 64) :
    advance world peek1 t = some (2, ready (t.set 7 (.nat p.pos)) (p.pos + distance)) := by
  simp [advance, peek1, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
    walk, put, sub, arg, owner, self, d, ready, ParserState.encoded, add_exact _ _ fits, truth]

private theorem read_entry (t : Store) (input : String) (pos : Nat) (v : Val)
    (held : t 10 = (Cursor.parser input pos v).encoded) (entries : t 4 = .ref 10 [1])
    (n : Nat) :
    (run world peekNCode 3 2 (ready t n)).map (· 0) =
      some (Cursor.result (peek input n)) := by
  cases hit : (charIndices input)[n]? with
  | none =>
    have eof := List.getElem?_eq_none_iff.mp hit
    have get : advance world peek2 (ready t n) = some
        (3, ((ready t n).set 6 (.nat n)).set 3 (.node "None" [])) := by
      simp [advance, peek2, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
        walk, put, sub, arg, call, ready, world, service, charIndicesName, collectName, derefName,
        getName, held, Cursor.parser, ParserState.encoded, entries, Nat.not_lt_of_ge eof]
    rw [runOne (pc := 2) (k := 2) rfl (by decide) get]
    rw [peek, hit, Cursor.result]
    rfl
  | some entry =>
    have inRange : n < (charIndices input).length := by
      by_contra h
      rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)] at hit
      contradiction
    let fetched := ((ready t n).set 6 (.nat n)).set 3 (.node "Some" [.ref 10 [1, n]])
    have get : advance world peek2 (ready t n) = some (3, fetched) := by
      simp [advance, peek2, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
        walk, put, sub, arg, call, ready, world, service, charIndicesName, collectName, derefName,
        getName, held, Cursor.parser, ParserState.encoded, entries, inRange, fetched]
    have copy : advance world peek3 fetched = some (4, fetched.set 0 (.node "Some" [Cursor.entry entry])) := by
      simp [advance, peek3, assignAll, End.next, Arg.eval, load, store, locate,
        put, sub, arg, call, ready, world, service, charIndicesName, collectName, derefName,
        getName, copiedName, readRef, held, Cursor.parser, ParserState.encoded, hit, fetched]
    rw [runOne (pc := 2) (k := 2) rfl (by decide) get,
      runOne (pc := 3) (k := 1) rfl (by decide) copy]
    simp [run, peekNCode, assignAll, Cursor.result, peek, hit]

theorem peekN_exact (image : Array String) (s : Store) (input : String)
    (pos distance : Nat) (config : Val) (admitted : checkPeekN image = true)
    (fits : pos + distance < 2 ^ 64) :
    runPeekN image s (Cursor.parser input pos config) distance =
      some (Cursor.result (peekN input pos distance), s) := by
  have h := Bool.and_eq_true_iff.mp admitted
  simp only [runPeekN, h.1, ite_true, of_decide_eq_true h.2, execute, Option.bind_some]
  let t := peekFrame s (Cursor.parser input pos config) distance
  let t1 := (t.set 5 (.ref 10 [1])).set 4 (.ref 10 [1])
  have enter : advance world peek0 t = some (1, t1) := rfl
  have added := safe_cursor t1 (Cursor.parser input pos config) distance rfl rfl rfl fits
  rw [runOne (pc := 0) (k := 4) rfl (by decide) enter,
    runOne (pc := 1) (k := 3) rfl (by decide) added]
  have read := read_entry (t1.set 7 (.nat pos)) input pos config rfl rfl (pos + distance)
  have final := congrArg (Option.map fun value => (value, s)) read
  simpa [Option.map_map, Function.comp_def, peekN, Cursor.parser] using final

end RegexRel.OneReader.ParserSteps
