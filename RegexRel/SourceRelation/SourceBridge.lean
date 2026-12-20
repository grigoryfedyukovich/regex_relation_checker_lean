module

public import RegexRel.SourceRelation.AnalysisEntry

/-! Wrapper decoding for the two convenience entry points. The decoder
selects their actual function and block text. It recognizes the promoted
receiver, argument order, callee, continuation and unmodified return. -/

@[expose] public section
namespace RegexRel.SourceRelation.SourceBridge

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustSearchMachine (ProductQuery)
open RustSearchExpand (ObservationSupply)
open SourceMatch.Artifact (rows)

inductive Entry where
  | binary | empty
  deriving DecidableEq

def Entry.body : Entry → Pin.Body
  | .binary => Pin.analysisBodies[0]'(by decide)
  | .empty => Pin.analysisBodies[2]'(by decide)

def Entry.start (entry : Entry) : Pin.Block :=
  match entry with
  | .binary => Entry.binary.body.blocks[1]'(by decide)
  | .empty => Entry.empty.body.blocks[1]'(by decide)

def Entry.returning (entry : Entry) : Pin.Block :=
  match entry with
  | .binary => Entry.binary.body.blocks[0]'(by decide)
  | .empty => Entry.empty.body.blocks[0]'(by decide)

theorem entry_present (entry : Entry) : entry.body ∈ Pin.analysisBodies := by
  cases entry <;> exact List.getElem_mem _

theorem wrapper_start_present (entry : Entry) : entry.start ∈ entry.body.blocks := by
  cases entry <;> exact List.getElem_mem _

theorem wrapper_return_present (entry : Entry) : entry.returning ∈ entry.body.blocks := by
  cases entry <;> exact List.getElem_mem _

inductive Call where
  | binaryAutomata | emptyAutomata
  deriving DecidableEq

/-- The selected receiver points to the promoted AutomataBackend object.
These instruction forms preserve both pattern arguments and the shared
configuration. Other forms fail decoding. -/
def decodeCall (text : String) : Option Call :=
  if text == r###"        _6 = const analysis::analyze_binary::promoted[0];
        _5 = copy _6 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));
        _0 = analyze_binary_with_backend(copy _1, copy _2, copy _3, copy _4, move _5) -> [return: bb1, unwind unreachable];
"### then some .binaryAutomata
  else if text == r###"        _4 = const analysis::analyze_empty::promoted[0];
        _3 = copy _4 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));
        _0 = analyze_empty_with_backend(copy _1, copy _2, move _3) -> [return: bb1, unwind unreachable];
"### then some .emptyAutomata
  else none

def decodeWrapper (mir : String) (entry : Entry) : Option Call := do
  let body ← entry.body.select (rows mir)
  let returned ← entry.returning.select (rows body)
  if returned == "        return;\n" then
    let start ← entry.start.select (rows body)
    decodeCall start
  else none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem decode_wrapper_checked {mir : String} (pin : Pin.check mir = true) (entry : Entry) :
    decodeWrapper mir entry = some (match entry with
      | .binary => .binaryAutomata
      | .empty => .emptyAutomata) := by
  obtain ⟨body, selected, beginning⟩ := Pin.admitted_block pin
    (entry_present entry) (wrapper_start_present entry)
  obtain ⟨returnedBody, selectedAgain, ending⟩ := Pin.admitted_block pin
    (entry_present entry) (wrapper_return_present entry)
  rw [selected] at selectedAgain
  cases Option.some.inj selectedAgain
  simp only [decodeWrapper, selected, ending, beginning, Bind.bind, Option.bind]
  cases entry <;> decide +kernel

inductive Input where
  | binary (kind : ProductQuery) (left right : String) (leftReserve rightReserve : Resources)
  | empty (pattern : String) (reserve : Resources)

def Input.entry : Input → Entry
  | .binary .. => .binary
  | .empty .. => .empty

def callAnalyzer (mir : String) (route : Route) (cfg : NativeConfig) (clock : ObservationSupply) :
    Call → Input → Option AnalysisReturn
  | .binaryAutomata, .binary kind left right l r => analyzeBinary mir route cfg kind left right l r clock
  | .emptyAutomata, .empty pattern rs => analyzeEmpty mir route cfg pattern rs clock
  | _, _ => none

def selectedAnalyzer (mir : String) (route : Route) (cfg : NativeConfig)
    (clock : ObservationSupply) (input : Input) : Option AnalysisReturn :=
  match input with
  | .binary .. => callAnalyzer mir route cfg clock .binaryAutomata input
  | .empty .. => callAnalyzer mir route cfg clock .emptyAutomata input

def runWrapper (mir : String) (cfg : NativeConfig) (clock : ObservationSupply)
    (input : Input) : Option AnalysisReturn := do
  if Pin.check mir then
    let code ← decodeWrapper mir input.entry
    callAnalyzer mir canonical cfg clock code input
  else none

/-- The forwarding block returns the callee's result. The equivalence
includes frontend and witness-validation errors. -/
theorem wrapper_selected_equiv (mir : String) (cfg : NativeConfig) (clock : ObservationSupply)
    (input : Input) :
    runWrapper mir cfg clock input = selectedAnalyzer mir canonical cfg clock input := by
  cases checked : Pin.check mir with
  | false =>
    cases input with
    | binary kind left right l r =>
      have h := gate_failure mir canonical cfg (by simp [checked]) kind left right l r clock
      simp [runWrapper, checked, selectedAnalyzer, callAnalyzer, h.1]
    | empty pattern rs =>
      have h := gate_failure mir canonical cfg (by simp [checked]) .inclusion pattern "" rs rs clock
      simp [runWrapper, checked, selectedAnalyzer, callAnalyzer, h.2]
  | true =>
    cases input <;> simp [runWrapper, checked, selectedAnalyzer, Input.entry, decode_wrapper_checked checked]

theorem rejects_wrapper_pin {mir : String} (mismatch : Pin.check mir = false)
    (cfg : NativeConfig) (clock : ObservationSupply) (input : Input) :
    runWrapper mir cfg clock input = none := by simp [runWrapper, mismatch]

theorem preserves_frontend_error {mir : String} {cfg : NativeConfig} {clock : ObservationSupply}
    {input : Input} {error : FrontendFailure}
    (returned : selectedAnalyzer mir canonical cfg clock input = some (.frontend error)) :
    runWrapper mir cfg clock input = some (.frontend error) :=
  (wrapper_selected_equiv mir cfg clock input).trans returned

theorem preserves_validation_error {mir : String} {cfg : NativeConfig} {clock : ObservationSupply}
    {input : Input} {word : String}
    (returned : selectedAnalyzer mir canonical cfg clock input = some (.invalidWitness word)) :
    runWrapper mir cfg clock input = some (.invalidWitness word) :=
  (wrapper_selected_equiv mir cfg clock input).trans returned

end RegexRel.SourceRelation.SourceBridge
