import RegexRel.OneReader.CursorModel

namespace RegexRel.OneReader.Cursor
open RegexRel.RustParserStream
open LinkedBodies (Capture)
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def closText : List (List String × String) := [(["_0 = copy (_2.0: usize);"], "return;")]

def closCode : List Code := [{ body := [({ base := 0, path := [] }, Rhs.use (Arg.at { base := 2, path := [Step.field 0] }))], last := End.ret }]

def clos : Capture := ⟨54090, 54096, "fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset::{closure#0}(_1: {closure@src/parser.rs:112:18: 112:31}, _2: (usize, char)) -> usize {", closText⟩
def offsetText : List (List String × String) := [([], "_3 = Parser::<'_>::peek(copy _1) -> [return: bb1, unwind unreachable];"),
 ([],
  "_2 = std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: {closure@src/parser.rs:112:18: 112:31}) -> [return: bb2, unwind unreachable];"),
 (["_5 = no_retag copy ((*_1).0: &str);"],
  "_4 = core::str::<impl str>::len(copy _5) -> [return: bb3, unwind unreachable];"),
 ([], "_0 = std::option::Option::<usize>::unwrap_or(move _2, move _4) -> [return: bb4, unwind unreachable];"),
 ([], "return;")]

def offsetCode : List Code := [{ body := [], last := End.call { base := 3, path := [] } "Parser::<'_>::peek" [Arg.at { base := 1, path := [] }] 1 }, { body := [], last := End.call { base := 2, path := [] } "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>" [Arg.at { base := 3, path := [] }, Arg.named "ZeroSized: {closure@src/parser.rs:112:18: 112:31}"] 2 }, { body := [({ base := 5, path := [] }, Rhs.use (Arg.at { base := 1, path := [Step.deref, Step.field 0] }))], last := End.call { base := 4, path := [] } "core::str::<impl str>::len" [Arg.at { base := 5, path := [] }] 3 }, { body := [], last := End.call { base := 0, path := [] } "std::option::Option::<usize>::unwrap_or" [Arg.at { base := 2, path := [] }, Arg.at { base := 4, path := [] }] 4 }, { body := [], last := End.ret }]

def offset : Capture := ⟨54060, 54068, "fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset(_1: &Parser<'_>) -> usize {", offsetText⟩

def check (img : Array String) : Bool :=
  ((LinkedBodies.check img && clos.check img) && offset.check img) &&
  (decide (compile clos.text = some closCode) && decide (compile offset.text = some offsetCode))

def mapper (g : List Code) (v : Val) : Option Val :=
  let w : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩
  (run w g 1 0 (Store.set (fun _ => Val.released) 2 v)).map (· 0)

theorem mapper_exact (e : Entry) : mapper closCode (entry e) = some (.nat e.offset) := by rfl

/-- Use the checked peek body in a separate frame. The standard library's
Option.map calls the captured Rust closure. -/
def world (img : Array String) (g : List Code) : World where
  tagNumber _ := 0
  const n := if n == "ZeroSized: {closure@src/parser.rs:112:18: 112:31}" then some (.node "closure" []) else none
  call name args s :=
    match name, args with
    | "Parser::<'_>::peek", [.ref 6 []] => LinkedBodies.runPeek img s
    | "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>", [.node "Some" [v],_] =>
      (mapper g v).map fun r => (.node "Some" [r],s)
    | "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>", [.node "None" [],_] => some (.node "None" [],s)
    | "core::str::<impl str>::len", [.str str] => some (.nat str.utf8ByteSize,s)
    | "std::option::Option::<usize>::unwrap_or", [.node "None" [],d] => some (d,s)
    | "std::option::Option::<usize>::unwrap_or", [.node "Some" [v],_] => some (v,s)
    | _,_ => none

def runOffset (img : Array String) (s : Store) : Option (Val × Val) := do
  guard (check img)
  let g ← compile clos.text
  let code ← compile offset.text
  let out ← run (world img g) code 5 0 (s.set 1 (.ref 6 []))
  return (out 0, out 6)

theorem linked {img : Array String} (ok : check img = true) (str pos config) (s : Store)
    (held : s 6 = (parser str pos config).encoded)
    (len : (charIndices str).length < 2 ^ 64) (fits : pos < 2 ^ 64) :
    runOffset img s = some (.nat (currentOffset str pos),s 6) := by
  have h := ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,_⟩,_⟩,hc,ho⟩ := h
  have pk := peek_linked hp str pos config (s.set 1 (.ref 6 [])) held len fits
  unfold runOffset
  rw [ok,hc]
  simp only [guard,ite_true,Option.bind_some,ho]
  change (run (world img closCode) offsetCode 5 0 (s.set 1 (.ref 6 []))).bind
    (fun out => some (out 0, out 6)) = _
  let frame := s.set 1 (.ref 6 [])
  have first :
      run (world img closCode) offsetCode 5 0 frame =
        (LinkedBodies.runPeek img frame).bind fun v =>
          run (world img closCode) offsetCode 4 1 (v.2.set 3 v.1) := by
    rw [run]
    change (do
      let v ← LinkedBodies.runPeek img frame
      let t ← store v.2 ⟨3,[]⟩ v.1
      pure (1,t)).bind (fun a => run (world img closCode) offsetCode 4 a.1 a.2) = _
    simp [Option.bind_assoc, store, locate, put]
  rw [first,show LinkedBodies.runPeek img frame = _ from pk]
  have hs : s = s.set 6 (parser str pos config).encoded := by
    funext i
    by_cases h : i = 6 <;> simp [Store.set,h,held]
  unfold currentOffset
  rw [hs]
  cases peek str pos <;> rfl
end RegexRel.OneReader.Cursor
