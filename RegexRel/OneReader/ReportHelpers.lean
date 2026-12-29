import RegexRel.OneReader.LinkedBodies
import RegexRel.MatchRelA4BaseReport

/-! Four report helpers from the pinned image, evaluated by the shared
interpreter. The capture gates check the complete body and its lowered code.
The model bridges use the existing timing, witness and semantics contracts. -/
namespace RegexRel.OneReader.ReportHelpers

open LinkedBodies (Capture)
open MatchRelA4ReportLeaves (WitnessCalls standardWitnessCalls runWitness pinnedWitness witnessNew)
open MatchRelA4BaseReport (Runtime Value runDefault runSemantics)
open MatchJSON (Settings)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure CheckedBody where
  capture : Capture
  code : List Code

def CheckedBody.check (b : CheckedBody) (image : Array String) : Bool :=
  b.capture.check image && decide (compile b.capture.text = some b.code)

theorem CheckedBody.compiled {b : CheckedBody} {image : Array String} (ok : b.check image = true) :
    compile b.capture.text = some b.code := by
  have parts : b.capture.check image = true ∧ compile b.capture.text = some b.code := by
    simpa [CheckedBody.check] using ok
  exact parts.2

def observe (w : World) (code : List Code) (s : Store) : Option Val :=
  (run w code code.length 0 s).map (· 0)

def CheckedBody.invoke (b : CheckedBody) (image : Array String) (w : World) (s : Store) : Option Val :=
  if b.check image then (compile b.capture.text).bind (fun code => observe w code s) else none

theorem CheckedBody.invoke_eq {b : CheckedBody} {image : Array String} (ok : b.check image = true)
    (w : World) (s : Store) : b.invoke image w s = observe w b.code s := by
  simp [CheckedBody.invoke, ok, b.compiled ok]

private def slot (index : Nat) : Loc := ⟨index, []⟩
private def arg (index : Nat) : Arg := .at (slot index)
private def callee (name : String) (dest next : Nat) (args : List Arg := []) : Code :=
  ⟨[], .call (slot dest) name args next⟩

def defaultBody : CheckedBody where
  capture := ⟨65289, 65299,
    "fn report::<impl at src/report.rs:62:24: 62:31>::default() -> Timings {",
    [([], "_1 = <u128 as Default>::default() -> [return: bb1, unwind unreachable];"),
     ([], "_2 = <u128 as Default>::default() -> [return: bb2, unwind unreachable];"),
     ([], "_3 = <u128 as Default>::default() -> [return: bb3, unwind unreachable];"),
     ([], "_4 = <u128 as Default>::default() -> [return: bb4, unwind unreachable];"),
     ([], "_5 = <u128 as Default>::default() -> [return: bb5, unwind unreachable];"),
     ([], "_6 = <u128 as Default>::default() -> [return: bb6, unwind unreachable];"),
     ([], "_7 = <u128 as Default>::default() -> [return: bb7, unwind unreachable];"),
     (["_0 = Timings { parsing_ms: move _1, automata_build_ms: move _2, backend_ms: move _3, witness_extraction_ms: move _4, witness_validation_ms: move _5, rendering_ms: move _6, total_ms: move _7 };"],
       "return;")]⟩
  code :=
    [1, 2, 3, 4, 5, 6, 7].map (fun i => callee "<u128 as Default>::default" i i) ++
    [⟨[(slot 0, .make "Timings" ([1, 2, 3, 4, 5, 6, 7].map arg))], .ret⟩]

def defaultWorld (r : Runtime) : World where
  tagNumber _ := 0
  const _ := none
  call
    | "<u128 as Default>::default", [], s => some (.nat r.defaultU128, s)
    | _, _, _ => none

def timingValue : Value → Option Val
  | .row fields => (fields.mapM (fun (value : Value) => match value with
      | .number n => some (Val.nat n)
      | _ => none)).map (.node "Timings")
  | _ => none

/-- Whole default body with the standard-library default as a callee contract. -/
theorem default_exact {image : Array String} (ok : defaultBody.check image = true)
    (r : Runtime) (s : Store) :
    defaultBody.invoke image (defaultWorld r) s = (runDefault r).bind timingValue := by
  rw [defaultBody.invoke_eq ok, MatchRelA4BaseReport.default_timings_exact]
  rfl

def witnessBody : CheckedBody where
  capture := ⟨64521, 64534,
    "fn report::<impl at src/report.rs:40:1: 40:13>::new(_1: std::string::String, _2: impl Into<String>) -> Witness {",
    [(["_6 = &_1;"], "_5 = <std::string::String as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"),
     ([], "_4 = core::str::<impl str>::chars(copy _5) -> [return: bb2, unwind unreachable];"),
     ([], "_3 = <Chars<'_> as Iterator>::count(move _4) -> [return: bb3, unwind unreachable];"),
     ([], "_7 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb4, unwind unreachable];"),
     (["_0 = Witness { value: copy _1, relation: move _7, codepoints: copy _3 };"], "return;")]⟩
  code :=
    [⟨[(slot 6, .ref (slot 1))], .call (slot 5) "<std::string::String as Deref>::deref" [arg 6] 1⟩,
     callee "core::str::<impl str>::chars" 4 2 [arg 5],
     callee "<Chars<'_> as Iterator>::count" 3 3 [arg 4],
     callee "<impl Into<String> as Into<std::string::String>>::into" 7 4 [arg 2],
     ⟨[(slot 0, .make "Witness" [arg 1, arg 7, arg 3])], .ret⟩]

def witnessWorld (c : WitnessCalls) : World where
  tagNumber _ := 0
  const _ := none
  call
    | "<std::string::String as Deref>::deref", [.ref root path], s => do
      let .str value ← sub (s root) path | none
      return (.str (c.deref value), s)
    | "core::str::<impl str>::chars", [.str value], s =>
      some (.node "Chars" [.str (String.ofList (c.chars value))], s)
    | "<Chars<'_> as Iterator>::count", [.node "Chars" [.str value]], s =>
      some (.nat (c.count value.toList), s)
    | "<impl Into<String> as Into<std::string::String>>::into", [.str value], s =>
      some (.str (c.intoString value), s)
    | _, _, _ => none

def witnessInput (s : Store) (value relation : String) : Store :=
  (s.set 1 (.str value)).set 2 (.str relation)

def encodeWitness (w : MatchReport.Evidence) : Val :=
  .node "Witness" [.str w.value, .str w.relation, .nat w.codepoints]

private theorem witness_model (c : WitnessCalls) (s : Store) (value relation : String) :
    observe (witnessWorld c) witnessBody.code (witnessInput s value relation) =
      (runWitness pinnedWitness c value relation).map encodeWitness := by
  change some (Val.node "Witness" [.str value, .str (c.intoString relation),
    .nat (c.count (String.ofList (c.chars (c.deref value))).toList)]) =
    some (encodeWitness ⟨value, c.intoString relation, c.count (c.chars (c.deref value))⟩)
  rw [String.toList_ofList]
  rfl

/-- The constructor preserves the original value and uses the iterator and
generic conversion contracts on exactly their captured operands. -/
theorem witness_exact {image : Array String} (ok : witnessBody.check image = true)
    (c : WitnessCalls) (s : Store) (value relation : String) :
    witnessBody.invoke image (witnessWorld c) (witnessInput s value relation) =
      (runWitness pinnedWitness c value relation).map encodeWitness := by
  rw [witnessBody.invoke_eq ok, witness_model]

def closureBody : CheckedBody where
  capture := ⟨15365, 15369,
    "fn report_from_match_outcome::{closure#0}(_1: {closure@src/analysis.rs:1852:22: 1852:25}, _2: std::string::String) -> Witness {",
    [([], "_0 = Witness::new::<&str>(copy _2, const report::relation::IN_LANGUAGE) -> [return: bb1, unwind unreachable];"),
     ([], "return;")]⟩
  code := [callee "Witness::new::<&str>" 0 1 [arg 2, .named "report::relation::IN_LANGUAGE"], ⟨[], .ret⟩]

def closureWorld (image : Array String) : World where
  tagNumber _ := 0
  const name := if name == "report::relation::IN_LANGUAGE" then some (.str "in_language") else none
  call
    | "Witness::new::<&str>", [.str value, .str relation], s => do
      let evidence ← witnessBody.invoke image (witnessWorld standardWitnessCalls)
        (witnessInput s value relation)
      return (evidence, s)
    | _, _, _ => none

/-- The closure calls the same interpreter on the admitted witness
constructor with the named relation constant. -/
theorem closure_exact {image : Array String} (ok : closureBody.check image = true)
    (witnessOk : witnessBody.check image = true)
    (s : Store) (value : String) :
    closureBody.invoke image (closureWorld image) (s.set 2 (.str value)) =
      some (encodeWitness (MatchReport.makeWitness value)) := by
  rw [closureBody.invoke_eq ok]
  simp [observe, closureBody, closureWorld, callee, slot, arg, run, assignAll, End.next,
    Arg.eval, load, locate, sub, store, put, Store.set, witness_exact witnessOk,
    MatchRelA4ReportLeaves.witness_new_exact, MatchRelA4ReportLeaves.match_witness_new]

def semanticsBody : CheckedBody where
  capture := ⟨16448, 16455, "fn semantics(_1: &Config, _2: &dyn RelationBackend) -> Semantics {",
    [([], "_3 = <dyn RelationBackend as RelationBackend>::witness_order(copy _2) -> [return: bb1, unwind unreachable];"),
     (["_4 = copy ((*_1).4: bool);",
       "_0 = Semantics { match_mode: const \"full_string\", witness_order: move _3, shorthand_classes: const \"ascii_defined\", dot_matches_newline: move _4, bounded: const false };"],
      "return;")]⟩
  code :=
    [callee "<dyn RelationBackend as RelationBackend>::witness_order" 3 1 [arg 2],
     ⟨[(slot 4, .use (.at ⟨1, [.deref, .field 4]⟩)),
       (slot 0, .make "Semantics" [.str "full_string", arg 3, .str "ascii_defined", arg 4, .bool false])],
      .ret⟩]

def semanticsWorld (r : Runtime) : World where
  tagNumber _ := 0
  const _ := none
  call
    | "<dyn RelationBackend as RelationBackend>::witness_order", [.node "Backend" []], s =>
      some (.str r.witnessOrder, s)
    | _, _, _ => none

def semanticsInput (s : Store) (cfg : Settings) : Store :=
  ((s.set 5 (.node "Config" [.bool cfg.ascii, .nat cfg.cap, .nat cfg.timeout, .nat cfg.repeatBound,
    .bool cfg.dotNewline])).set 1 (.ref 5 [])).set 2 (.node "Backend" [])

def encodeSemantics : Value → Option Val
  | .row [.text mode, .text order, .text classes, .flag dots, .flag bounded] =>
    some (.node "Semantics" [.str mode, .str order, .str classes, .bool dots, .bool bounded])
  | _ => none

/-- The body calls the dynamic backend once for witness order and reads the
dot-newline setting from the supplied configuration. -/
theorem semantics_exact {image : Array String} (ok : semanticsBody.check image = true)
    (r : Runtime) (s : Store) (cfg : Settings) :
    semanticsBody.invoke image (semanticsWorld r) (semanticsInput s cfg) =
      (runSemantics r (MatchRelA4BaseReport.configValue cfg) .backend).bind encodeSemantics := by
  rw [semanticsBody.invoke_eq ok, MatchRelA4BaseReport.semantics_exact]
  rfl

def checkedBodies : List CheckedBody := [defaultBody, witnessBody, closureBody, semanticsBody]

end RegexRel.OneReader.ReportHelpers
