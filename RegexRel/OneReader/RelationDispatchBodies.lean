import RegexRel.OneReader.Promotions
import RegexRel.OneReader.RelationValidatorCallerCode

/-! Exact captures of the default public, trait and Automata dispatch bodies on
the pinned forward relation routes. The literal lowering is independently checked. -/
namespace RegexRel.OneReader.RelationDispatch
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)

def arg (n : Nat) : Arg := .at ⟨n,[]⟩
def invoke (name : String) (args : List Nat) : End := .call ⟨0,[]⟩ name (args.map arg) 1

def binaryTraitCapture : Capture := ⟨6557, 6567,
  "fn RelationBackend::analyze_binary_expr(_1: &Self, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {",
  [([],"_0 = <Self as RelationBackend>::analyze_binary(copy _1, copy _2, copy _5, copy _6, copy _7) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def binaryTraitCode : List Code := [⟨[], invoke "<Self as RelationBackend>::analyze_binary" [1, 2, 5, 6, 7]⟩, ⟨[],.ret⟩]
def binaryTrait : CheckedBody := ⟨binaryTraitCapture,binaryTraitCode⟩
#guard decide (compile binaryTraitCapture.text = some binaryTraitCode)

def emptyTraitCapture : Capture := ⟨6576, 6583,
  "fn RelationBackend::analyze_empty_expr(_1: &Self, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {",
  [([],"_0 = <Self as RelationBackend>::analyze_empty(copy _1, copy _3, copy _4) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def emptyTraitCode : List Code := [⟨[], invoke "<Self as RelationBackend>::analyze_empty" [1, 3, 4]⟩, ⟨[],.ret⟩]
def emptyTrait : CheckedBody := ⟨emptyTraitCapture,emptyTraitCode⟩
#guard decide (compile emptyTraitCapture.text = some emptyTraitCode)

def binaryAutomataCapture : Capture := ⟨7044, 7052,
  "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_binary(_1: &AutomataBackend, _2: Query, _3: &Nfa, _4: &Nfa, _5: &Config) -> BackendResult {",
  [([],"_0 = analysis::search_product(copy _2, copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def binaryAutomataCode : List Code := [⟨[], invoke "analysis::search_product" [2, 3, 4, 5]⟩, ⟨[],.ret⟩]
def binaryAutomata : CheckedBody := ⟨binaryAutomataCapture,binaryAutomataCode⟩
#guard decide (compile binaryAutomataCapture.text = some binaryAutomataCode)

def emptyAutomataCapture : Capture := ⟨7093, 7099,
  "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_empty(_1: &AutomataBackend, _2: &Nfa, _3: &Config) -> BackendResult {",
  [([],"_0 = analysis::search_single(copy _2, copy _3) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def emptyAutomataCode : List Code := [⟨[], invoke "analysis::search_single" [2, 3]⟩, ⟨[],.ret⟩]
def emptyAutomata : CheckedBody := ⟨emptyAutomataCapture,emptyAutomataCode⟩
#guard decide (compile emptyAutomataCapture.text = some emptyAutomataCode)

def binaryPublicCapture : Capture := ⟨10687, 10696,
  "fn analyze_binary(_1: Query, _2: &str, _3: &str, _4: &Config) -> Result<report::Report, AnalyzeError> {",
  [(["_6 = const analysis::analyze_binary::promoted[0];", "_5 = copy _6 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"],"_0 = analyze_binary_with_backend(copy _1, copy _2, copy _3, copy _4, move _5) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def binaryPublicCode : List Code := [⟨[(⟨6,[]⟩,.use (.named "analysis::analyze_binary::promoted[0]")),
    (⟨5,[]⟩,.cast (.unsize "analysis::RelationBackend") (arg 6))],
    invoke "analyze_binary_with_backend" [1, 2, 3, 4, 5]⟩, ⟨[],.ret⟩]
def binaryPublic : CheckedBody := ⟨binaryPublicCapture,binaryPublicCode⟩
#guard decide (compile binaryPublicCapture.text = some binaryPublicCode)

def emptyPublicCapture : Capture := ⟨11157, 11164,
  "fn analyze_empty(_1: &str, _2: &Config) -> Result<report::Report, AnalyzeError> {",
  [(["_4 = const analysis::analyze_empty::promoted[0];", "_3 = copy _4 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"],"_0 = analyze_empty_with_backend(copy _1, copy _2, move _3) -> [return: bb1, unwind unreachable];"), ([], "return;")]⟩
def emptyPublicCode : List Code := [⟨[(⟨4,[]⟩,.use (.named "analysis::analyze_empty::promoted[0]")),
    (⟨3,[]⟩,.cast (.unsize "analysis::RelationBackend") (arg 4))],
    invoke "analyze_empty_with_backend" [1, 2, 3]⟩, ⟨[],.ret⟩]
def emptyPublic : CheckedBody := ⟨emptyPublicCapture,emptyPublicCode⟩
#guard decide (compile emptyPublicCapture.text = some emptyPublicCode)

def gate (image : Array String) : Bool :=
  binaryTrait.check image && emptyTrait.check image && binaryAutomata.check image &&
  emptyAutomata.check image && binaryPublic.check image && emptyPublic.check image &&
  Promotions.check image #[] .binaryBackend && Promotions.check image #[] .emptyBackend

end RegexRel.OneReader.RelationDispatch
