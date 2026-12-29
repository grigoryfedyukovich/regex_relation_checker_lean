import RegexRel.OneReader.LinkedBodies

/-! Execute each promoted constant in an individual logical frame. Its returned
reference names local one in that frame. Dereferencing the reference requires
the returned store, which keeps its owner live. -/
namespace RegexRel.OneReader.Promotions

open LinkedBodies (Capture)

inductive Id where
  | emptyOrientation
  | binaryBackend
  | binaryLeftError
  | binaryRightError
  | emptyBackend
  | emptyError
  | validationVerdict
  | matchBackend
  | matchError
  | reportVerdict
  | cliBackend
  | literalAlphabet
  | groupLimit
  deriving DecidableEq, Repr

def ids : List Id :=
  [.emptyOrientation, .binaryBackend, .binaryLeftError, .binaryRightError, .emptyBackend, .emptyError, .validationVerdict, .matchBackend, .matchError, .reportVerdict, .cliBackend, .literalAlphabet, .groupLimit]

def Id.isCli : Id → Bool
  | .cliBackend => true
  | _ => false

def Id.capture : Id → Capture
  | .emptyOrientation => ⟨9021, 9025,
    "const analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr::promoted[0]: &Orientation = {",
    [(["_1 = Orientation::Auto;", "_0 = &_1;"], "return;")]⟩
  | .binaryBackend => ⟨10707, 10711,
    "const analyze_binary::promoted[0]: &AutomataBackend = {",
    [(["_1 = AutomataBackend;", "_0 = &_1;"], "return;")]⟩
  | .binaryLeftError => ⟨11135, 11139,
    "const analyze_binary_with_backend::promoted[0]: &FrontendErrorKind = {",
    [(["_1 = FrontendErrorKind::Unsupported;", "_0 = &_1;"], "return;")]⟩
  | .binaryRightError => ⟨11146, 11150,
    "const analyze_binary_with_backend::promoted[1]: &FrontendErrorKind = {",
    [(["_1 = FrontendErrorKind::Unsupported;", "_0 = &_1;"], "return;")]⟩
  | .emptyBackend => ⟨11175, 11179,
    "const analyze_empty::promoted[0]: &AutomataBackend = {",
    [(["_1 = AutomataBackend;", "_0 = &_1;"], "return;")]⟩
  | .emptyError => ⟨11410, 11414,
    "const analyze_empty_with_backend::promoted[0]: &FrontendErrorKind = {",
    [(["_1 = FrontendErrorKind::Unsupported;", "_0 = &_1;"], "return;")]⟩
  | .validationVerdict => ⟨14879, 14883,
    "const validate_match_witness::promoted[0]: &Verdict = {",
    [(["_1 = Verdict::Yes;", "_0 = &_1;"], "return;")]⟩
  | .matchBackend => ⟨14909, 14913,
    "const analyze_match::promoted[0]: &AutomataBackend = {",
    [(["_1 = AutomataBackend;", "_0 = &_1;"], "return;")]⟩
  | .matchError => ⟨15145, 15149,
    "const analyze_match_with_backend::promoted[0]: &FrontendErrorKind = {",
    [(["_1 = FrontendErrorKind::Unsupported;", "_0 = &_1;"], "return;")]⟩
  | .reportVerdict => ⟨15354, 15358,
    "const report_from_match_outcome::promoted[0]: &Verdict = {",
    [(["_1 = Verdict::No;", "_0 = &_1;"], "return;")]⟩
  | .cliBackend => ⟨17871, 17875,
    "const run::promoted[8]: &AutomataBackend = {",
    [(["_1 = AutomataBackend;", "_0 = &_1;"], "return;")]⟩
  | .literalAlphabet => ⟨57271, 57275,
    "const parser::<impl at src/parser.rs:84:1: 84:20>::literal_expr::promoted[0]: &Alphabet = {",
    [(["_1 = Alphabet::Ascii;", "_0 = &_1;"], "return;")]⟩
  | .groupLimit => ⟨79556, 79559,
    "const check_group_depth::promoted[0]: &usize = {",
    [(["_1 = const parser::MAX_GROUP_DEPTH;", "_0 = &_1;"], "return;")]⟩

def Id.value : Id → Val
  | .emptyOrientation => (.node "Auto" [])
  | .binaryBackend => (.node "AutomataBackend" [])
  | .binaryLeftError => (.node "Unsupported" [])
  | .binaryRightError => (.node "Unsupported" [])
  | .emptyBackend => (.node "AutomataBackend" [])
  | .emptyError => (.node "Unsupported" [])
  | .validationVerdict => (.node "Yes" [])
  | .matchBackend => (.node "AutomataBackend" [])
  | .matchError => (.node "Unsupported" [])
  | .reportVerdict => (.node "No" [])
  | .cliBackend => (.node "AutomataBackend" [])
  | .literalAlphabet => (.node "Ascii" [])
  | .groupLimit => .nat 128

private def Id.rhs : Id → Rhs
  | .groupLimit => .use (.named "parser::MAX_GROUP_DEPTH")
  | id => match id.value with
    | .node name [] => .make name []
    | _ => .use .unit

private def Id.code (id : Id) : List Code :=
  [⟨[(⟨1, []⟩, id.rhs), (⟨0, []⟩, .ref ⟨1, []⟩)], .ret⟩]

def world : World :=
  ⟨fun _ => 0, fun name => if name = "parser::MAX_GROUP_DEPTH" then some (.nat 128) else none,
    fun _ _ _ => none⟩

def Id.admitted (id : Id) (pin cli : Array String) : Bool :=
  id.capture.check (if id.isCli then cli else pin) &&
    (if id = .groupLimit then pin[79286]? == some "const MAX_GROUP_DEPTH: usize = const 128_usize;" else true)

def check (pin cli : Array String) (id : Id) : Bool :=
  id.admitted pin cli && decide (compile id.capture.text = some id.code)

def runChecked (pin cli : Array String) (id : Id) (s : Store) : Option Store :=
  if id.admitted pin cli then (compile id.capture.text).bind (fun code => run world code 1 0 s)
  else none

def observe (s : Store) : Val × Val × Option Val :=
  (s 1, s 0, load s ⟨0, [.deref]⟩)

/-- The shared runner writes the captured value, returns its owner path and
can read that value along this path in the returned store. -/
theorem checked_exact (pin cli : Array String) (id : Id) (s : Store)
    (accepted : check pin cli id = true) :
    (runChecked pin cli id s).map observe = some (id.value, .ref 1 [], some id.value) := by
  have h := Bool.and_eq_true_iff.mp accepted
  have compiled := of_decide_eq_true h.2
  simp only [runChecked, h.1, ite_true, compiled, Option.bind_some]
  cases id <;> rfl

end RegexRel.OneReader.Promotions
