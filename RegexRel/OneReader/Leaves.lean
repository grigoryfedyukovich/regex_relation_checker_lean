import RegexRel.OneReader.LinkedBodies
import Init.Data.String.Lemmas

/-! One-block, non-promoted bodies from the relocated pin. Each theorem
runs the text through the same reader, lowering and evaluator. -/
namespace RegexRel.OneReader.Leaves

open LinkedBodies (Capture)

inductive Id where
  | orientationEq
  | inputError
  | orientation
  | selection
  | witnessOrder
  | backendName
  | backendVersion
  | spanNew
  | exprNew
  | intervalClone
  | intervalEndpoints
  | containsPartition
  | alphabetClone
  | alphabetEq
  | outgoingLabel
  | errorKindEq
  | currentOffset
  | altEnd
  | escapeOffset
  | verdictEq
  deriving DecidableEq, Repr

def ids : List Id :=
  [.orientationEq, .inputError, .orientation, .selection, .witnessOrder, .backendName, .backendVersion, .spanNew, .exprNew, .intervalClone,
   .intervalEndpoints, .containsPartition, .alphabetClone, .alphabetEq, .outgoingLabel, .errorKindEq, .currentOffset, .altEnd, .escapeOffset, .verdictEq]

def Id.capture : Id → Capture
  | .orientationEq => ⟨5613, 5620,
    "fn analysis::<impl at src/analysis.rs:31:43: 31:52>::eq(_1: &Orientation, _2: &Orientation) -> bool {",
    [(["_3 = discriminant((*_1));", "_4 = discriminant((*_2));", "_0 = Eq(move _3, move _4);"], "return;")]⟩
  | .inputError => ⟨5910, 5914,
    "fn analysis::<impl at src/analysis.rs:56:13: 56:17>::from(_1: FrontendError) -> AnalyzeError {",
    [(["_0 = AnalyzeError::Input(copy _1);"], "return;")]⟩
  | .orientation => ⟨6485, 6489,
    "fn RelationBackend::orientation(_1: &Self) -> &str {",
    [(["_0 = const \"forward\";"], "return;")]⟩
  | .selection => ⟨6499, 6503,
    "fn RelationBackend::orientation_selection(_1: &Self) -> std::option::Option<OrientationSelection> {",
    [(["_0 = std::option::Option::<OrientationSelection>::None;"], "return;")]⟩
  | .witnessOrder => ⟨6509, 6513,
    "fn RelationBackend::witness_order(_1: &Self) -> &str {",
    [(["_0 = const \"shortest_codepoint_length_then_lowest_scalar_value\";"], "return;")]⟩
  | .backendName => ⟨7015, 7019,
    "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::name(_1: &AutomataBackend) -> &str {",
    [(["_0 = const \"in_process_automata\";"], "return;")]⟩
  | .backendVersion => ⟨7030, 7034,
    "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::version(_1: &AutomataBackend) -> &str {",
    [(["_0 = const \"0.1.2\";"], "return;")]⟩
  | .spanNew => ⟨27974, 27979,
    "fn ast::<impl at src/ast.rs:10:1: 10:10>::new(_1: usize, _2: usize) -> Span {",
    [(["_0 = Span { start: copy _1, end: copy _2 };"], "return;")]⟩
  | .exprNew => ⟨28317, 28322,
    "fn ast::<impl at src/ast.rs:34:1: 34:10>::new(_1: ExprKind, _2: Span) -> Expr {",
    [(["_0 = Expr { kind: copy _1, span: copy _2 };"], "return;")]⟩
  | .intervalClone => ⟨28851, 28857,
    "fn charset::<impl at src/charset.rs:4:10: 4:15>::clone(_1: &Interval) -> Interval {",
    [(["_0 = copy (*_1);"], "return;")]⟩
  | .intervalEndpoints => ⟨29690, 29696,
    "fn charset::<impl at src/charset.rs:26:1: 26:13>::from_u32_intervals::{closure#0}(_1: &mut {closure@src/charset.rs:54:31: 54:41}, _2: &Interval) -> (u32, u32) {",
    [(["_3 = copy ((*_2).0: u32);", "_4 = copy ((*_2).1: u32);", "_0 = (move _3, move _4);"], "return;")]⟩
  | .containsPartition => ⟨30018, 30026,
    "fn charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}(_1: &mut {closure@src/charset.rs:104:30: 104:40}, _2: &Interval) -> bool {",
    [(["_3 = copy ((*_2).0: u32);", "_5 = no_retag copy ((*_1).0: &u32);", "_4 = copy (*_5);", "_0 = Le(move _3, move _4);"], "return;")]⟩
  | .alphabetClone => ⟨32513, 32517,
    "fn config::<impl at src/config.rs:7:10: 7:15>::clone(_1: &Alphabet) -> Alphabet {",
    [(["_0 = copy (*_1);"], "return;")]⟩
  | .alphabetEq => ⟨33053, 33060,
    "fn config::<impl at src/config.rs:7:56: 7:65>::eq(_1: &Alphabet, _2: &Alphabet) -> bool {",
    [(["_3 = discriminant((*_1));", "_4 = discriminant((*_2));", "_0 = Eq(move _3, move _4);"], "return;")]⟩
  | .outgoingLabel => ⟨51822, 51826,
    "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}(_1: &mut {closure@src/nfa.rs:103:22: 103:34}, _2: &Transition) -> &CharSet {",
    [(["_0 = &((*_2).0: charset::CharSet);"], "return;")]⟩
  | .errorKindEq => ⟨52975, 52982,
    "fn parser::<impl at src/parser.rs:7:34: 7:43>::eq(_1: &FrontendErrorKind, _2: &FrontendErrorKind) -> bool {",
    [(["_3 = discriminant((*_1));", "_4 = discriminant((*_2));", "_0 = Eq(move _3, move _4);"], "return;")]⟩
  | .currentOffset => ⟨54090, 54096,
    "fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset::{closure#0}(_1: {closure@src/parser.rs:112:18: 112:31}, _2: (usize, char)) -> usize {",
    [(["_0 = copy (_2.0: usize);"], "return;")]⟩
  | .altEnd => ⟨54401, 54405,
    "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt::{closure#0}(_1: {closure@src/parser.rs:123:39: 123:45}, _2: &Expr) -> usize {",
    [(["_0 = copy (((*_2).1: ast::Span).1: usize);"], "return;")]⟩
  | .escapeOffset => ⟨57145, 57152,
    "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_escape::{closure#0}(_1: {closure@src/parser.rs:359:18: 359:31}, _2: &(usize, char)) -> usize {",
    [(["_3 = &((*_2).0: usize);", "_0 = copy (*_3);"], "return;")]⟩
  | .verdictEq => ⟨64098, 64105,
    "fn report::<impl at src/report.rs:13:34: 13:43>::eq(_1: &Verdict, _2: &Verdict) -> bool {",
    [(["_3 = discriminant((*_1));", "_4 = discriminant((*_2));", "_0 = Eq(move _3, move _4);"], "return;")]⟩

private def localArg (n : Nat) : Arg := .at ⟨n, []⟩
private def ret (rhs : Rhs) : Code := ⟨[(⟨0, []⟩, rhs)], .ret⟩

private def eqCode : Code :=
  ⟨[(⟨3, []⟩, .disc ⟨1, [.deref]⟩), (⟨4, []⟩, .disc ⟨2, [.deref]⟩),
    (⟨0, []⟩, .op "Eq" [localArg 3, localArg 4])], .ret⟩

private def cloneCode : Code := ret (.use (.at ⟨1, [.deref]⟩))

private def Id.code : Id → Code
  | .orientationEq => eqCode
  | .inputError => ret (.make "Input" [localArg 1])
  | .orientation => ret (.use (.str "forward"))
  | .selection => ret (.make "None" [])
  | .witnessOrder => ret (.use (.str "shortest_codepoint_length_then_lowest_scalar_value"))
  | .backendName => ret (.use (.str "in_process_automata"))
  | .backendVersion => ret (.use (.str "0.1.2"))
  | .spanNew => ret (.make "Span" [localArg 1, localArg 2])
  | .exprNew => ret (.make "Expr" [localArg 1, localArg 2])
  | .intervalClone => cloneCode
  | .intervalEndpoints => ⟨[(⟨3, []⟩, .use (.at ⟨2, [.deref, .field 0]⟩)),
      (⟨4, []⟩, .use (.at ⟨2, [.deref, .field 1]⟩)),
      (⟨0, []⟩, .make "" [localArg 3, localArg 4])], .ret⟩
  | .containsPartition => ⟨[(⟨3, []⟩, .use (.at ⟨2, [.deref, .field 0]⟩)),
      (⟨5, []⟩, .use (.at ⟨1, [.deref, .field 0]⟩)),
      (⟨4, []⟩, .use (.at ⟨5, [.deref]⟩)),
      (⟨0, []⟩, .op "Le" [localArg 3, localArg 4])], .ret⟩
  | .alphabetClone => cloneCode
  | .alphabetEq => eqCode
  | .outgoingLabel => ret (.ref ⟨2, [.deref, .field 0]⟩)
  | .errorKindEq => eqCode
  | .currentOffset => ret (.use (.at ⟨2, [.field 0]⟩))
  | .altEnd => ret (.use (.at ⟨2, [.deref, .field 1, .field 1]⟩))
  | .escapeOffset => ⟨[(⟨3, []⟩, .ref ⟨2, [.deref, .field 0]⟩),
      (⟨0, []⟩, .use (.at ⟨3, [.deref]⟩))], .ret⟩
  | .verdictEq => eqCode

def runText (body : Capture) (w : World) (s : Store) : Option Val :=
  (compile body.text).bind fun code => (run w code 1 0 s).map (· 0)

def runChecked (body : Capture) (pin : Array String) (w : World) (s : Store) : Option Val :=
  if body.check pin then runText body w s else none

theorem runChecked_eq (body : Capture) (pin : Array String) (w : World) (s : Store)
    (accepted : body.check pin = true) :
    runChecked body pin w s = runText body w s := by
  simp [runChecked, accepted]

private theorem dropFast (pre source : String) :
    drop? pre source =
      if pre.toList.isPrefixOf source.toList then some (String.ofList (source.toList.drop pre.length))
      else none := by
  have condition : source.startsWith pre = pre.toList.isPrefixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    exact String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm
  have rest : (source.drop pre.length).copy = String.ofList (source.toList.drop pre.length) := by
    rw [← String.toList_copy_drop, String.ofList_toList]
  simp only [drop?, condition, rest]

private theorem cutFast (suf source : String) :
    cut? suf source =
      if suf.toList.isSuffixOf source.toList then
        some (String.ofList (source.toList.take (source.length - suf.length)))
      else none := by
  have condition : source.endsWith suf = suf.toList.isSuffixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
    simp
  have rest : (source.dropEnd suf.length).copy =
      String.ofList (source.toList.take (source.length - suf.length)) := by
    rw [← @String.length_toList source, ← String.toList_copy_dropEnd, String.ofList_toList]
  simp only [cut?, condition, rest]

attribute [local cbv_eval] dropFast cutFast

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
set_option cbv.maxSteps 5000000 in
private theorem compiled (id : Id) : compile id.capture.text = some [id.code] := by
  have eqCompiled : compile Id.orientationEq.capture.text = some [Id.orientationEq.code] := by cbv
  have cloneCompiled : compile Id.intervalClone.capture.text = some [Id.intervalClone.code] := by cbv
  cases id <;> first | exact eqCompiled | exact cloneCompiled | cbv

private theorem runText_exact (id : Id) (w : World) (s : Store) :
    runText id.capture w s = (run w [id.code] 1 0 s).map (· 0) := by
  simp only [runText, compiled, Option.bind_some]

def world (tags : String → Nat := fun _ => 0) : World :=
  ⟨tags, fun _ => none, fun _ _ _ => none⟩

def orientationTag : String → Nat
  | "Forward" => 0 | "Reversed" => 1 | "Auto" => 2 | _ => 0

def alphabetTag : String → Nat
  | "Ascii" => 0 | "Unicode" => 1 | _ => 0

def errorKindTag : String → Nat
  | "Syntax" => 0 | "Unsupported" => 1 | _ => 0

def verdictTag : String → Nat
  | "Yes" => 0 | "No" => 1 | "Unknown" => 2 | "Unsupported" => 3 | _ => 0

def pairFrame (s : Store) (a b : Val) : Store :=
  (((s.set 10 a).set 11 b).set 1 (.ref 10 [])).set 2 (.ref 11 [])

theorem orientationEq_exact (s : Store) (a b : String) :
    runText Id.orientationEq.capture (world orientationTag)
      (pairFrame s (.node a []) (.node b [])) =
      some (.bool (orientationTag a == orientationTag b)) := by
  rw [runText_exact]
  rfl

theorem inputError_exact (s : Store) (err : Val) :
    runText Id.inputError.capture (world) (s.set 1 err) = some (.node "Input" [err]) := by
  rw [runText_exact]
  rfl

theorem orientation_exact (s : Store) :
    runText Id.orientation.capture (world) s = some (.str "forward") := by
  rw [runText_exact]
  rfl

theorem selection_exact (s : Store) :
    runText Id.selection.capture (world) s = some (.node "None" []) := by
  rw [runText_exact]
  rfl

theorem witnessOrder_exact (s : Store) :
    runText Id.witnessOrder.capture (world) s =
      some (.str "shortest_codepoint_length_then_lowest_scalar_value") := by
  rw [runText_exact]
  rfl

theorem backendName_exact (s : Store) :
    runText Id.backendName.capture (world) s = some (.str "in_process_automata") := by
  rw [runText_exact]
  rfl

theorem backendVersion_exact (s : Store) :
    runText Id.backendVersion.capture (world) s = some (.str "0.1.2") := by
  rw [runText_exact]
  rfl

theorem spanNew_exact (s : Store) (start stop : Nat) :
    runText Id.spanNew.capture (world) ((s.set 1 (.nat start)).set 2 (.nat stop)) =
      some (.node "Span" [.nat start, .nat stop]) := by
  rw [runText_exact]
  rfl

theorem exprNew_exact (s : Store) (kind span : Val) :
    runText Id.exprNew.capture (world) ((s.set 1 kind).set 2 span) =
      some (.node "Expr" [kind, span]) := by
  rw [runText_exact]
  rfl

def refFrame (s : Store) (loc : Nat) (v : Val) : Store :=
  (s.set 10 v).set loc (.ref 10 [])

theorem intervalClone_exact (s : Store) (lo hi : Nat) :
    runText Id.intervalClone.capture (world) (refFrame s 1 (.node "Interval" [.nat lo, .nat hi])) =
      some (.node "Interval" [.nat lo, .nat hi]) := by
  rw [runText_exact]
  rfl

theorem intervalEndpoints_exact (s : Store) (lo hi : Nat) :
    runText Id.intervalEndpoints.capture (world) (refFrame s 2 (.node "Interval" [.nat lo, .nat hi])) =
      some (.node "" [.nat lo, .nat hi]) := by
  rw [runText_exact]
  rfl

def partitionFrame (s : Store) (lo hi scalar : Nat) : Store :=
  (pairFrame s (.node "Closure" [.ref 12 []]) (.node "Interval" [.nat lo, .nat hi])).set 12 (.nat scalar)

theorem containsPartition_exact (s : Store) (lo hi scalar : Nat) :
    runText Id.containsPartition.capture (world) (partitionFrame s lo hi scalar) =
      some (.bool (decide (lo ≤ scalar))) := by
  rw [runText_exact]
  rfl

theorem alphabetClone_exact (s : Store) (name : String) :
    runText Id.alphabetClone.capture (world) (refFrame s 1 (.node name [])) =
      some (.node name []) := by
  rw [runText_exact]
  rfl

theorem alphabetEq_exact (s : Store) (a b : String) :
    runText Id.alphabetEq.capture (world alphabetTag)
      (pairFrame s (.node a []) (.node b [])) =
      some (.bool (alphabetTag a == alphabetTag b)) := by
  rw [runText_exact]
  rfl

theorem outgoingLabel_exact (s : Store) (label destination : Val) :
    let frame := refFrame s 2 (.node "Transition" [label, destination])
    runText Id.outgoingLabel.capture (world) frame = some (.ref 10 [0]) ∧
      sub (frame 10) [0] = some label := by
  dsimp only
  rw [runText_exact]
  exact ⟨rfl, rfl⟩

theorem errorKindEq_exact (s : Store) (a b : String) :
    runText Id.errorKindEq.capture (world errorKindTag)
      (pairFrame s (.node a []) (.node b [])) =
      some (.bool (errorKindTag a == errorKindTag b)) := by
  rw [runText_exact]
  rfl

theorem currentOffset_exact (s : Store) (offset : Nat) (c : Char) :
    runText Id.currentOffset.capture (world) (s.set 2 (.node "" [.nat offset, .char c])) =
      some (.nat offset) := by
  rw [runText_exact]
  rfl

theorem altEnd_exact (s : Store) (kind : Val) (start stop : Nat) :
    runText Id.altEnd.capture (world)
      (refFrame s 2 (.node "Expr" [kind, .node "Span" [.nat start, .nat stop]])) =
      some (.nat stop) := by
  rw [runText_exact]
  rfl

theorem escapeOffset_exact (s : Store) (offset : Nat) (c : Char) :
    runText Id.escapeOffset.capture (world) (refFrame s 2 (.node "" [.nat offset, .char c])) =
      some (.nat offset) := by
  rw [runText_exact]
  rfl

theorem verdictEq_exact (s : Store) (a b : String) :
    runText Id.verdictEq.capture (world verdictTag)
      (pairFrame s (.node a []) (.node b [])) =
      some (.bool (verdictTag a == verdictTag b)) := by
  rw [runText_exact]
  rfl

end RegexRel.OneReader.Leaves
