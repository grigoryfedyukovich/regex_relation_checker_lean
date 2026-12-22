module

public import RegexRel.SourceMatch.Trust.MatchCleanup

/-! The diagnostic input slot is initialized even when its Rust optional
value is empty. MIR drops that slot before moving in an owned subject. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PublicMatchOwnership

open MatchRelA4Matches (Operand)
open MatchReport (Record)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa)
open MatchRelC3Timed (BackendResult)
open MatchJSON (Measured)

structure Program where
  bypass : Nat
  edit : Nat
  ownedAt : Nat
  lift : Operand
  dropAt : Nat
  assignment : Operand
  returnAt : Nat
  takeReport : Operand
  deriving DecidableEq, Repr

def canonical : Program := ⟨16,13,14,.move 35,15,.move 34,16,.move 26⟩

def fieldPlace : String := "((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>)"

def readCandidate (image : List String) : Option Program := do
  let code ← stripSuffix "\n}\n" (PublicPin.pin15156.codeAt image)
  let blocks ← (code.splitOn "\n\n").zipIdx.mapM fun (raw, pc) => MatchExecution.readBlock raw pc
  let .branch (.move 31) [(0,bypass)] edit ← decodeBranch (← blocks[12]?).terminator | none
  let own ← stripPrefix "_35 = <str as ToOwned>::to_owned(copy _2) -> " (← blocks[13]?).terminator
  let [lift] := (← blocks[14]?).statements | none
  let source ← between "_34 = std::option::Option::<std::string::String>::Some(" ");" lift
  let drop ← stripPrefix ("drop(" ++ fieldPlace ++ ") -> ") (← blocks[14]?).terminator
  let [assign] := (← blocks[15]?).statements | none
  let rhs ← between (fieldPlace ++ " = ") ";" assign
  let next ← between "goto -> " ";" (← blocks[15]?).terminator
  let [result] := (← blocks[16]?).statements | none
  let moved ← between "_0 = " ";" result
  return ⟨bypass,edit,← decodeSuccessor own,← decodeOperand source,← decodeSuccessor drop,
    ← decodeOperand rhs,← label next,← decodeOperand moved⟩

def candidate (mir : String) : Option Program := readCandidate (Artifact.rows mir)

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let p ← readCandidate image
  if PublicPin.pin15156.check image && PublicPin.pin15354.check image &&
      decide (p = canonical) then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) :
    (PublicPin.Bound PublicPin.pin15156 (Artifact.rows mir) ∧
      PublicPin.Bound PublicPin.pin15354 (Artifact.rows mir)) ∧ p = canonical := by
  obtain ⟨q, _, accepted⟩ := Option.bind_eq_some_iff.mp ok
  split at accepted
  · rename_i checked
    cases accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨⟨PublicPin.Body.check_iff.mp checked.1.1, PublicPin.Body.check_iff.mp checked.1.2⟩,
      checked.2⟩
  · contradiction

structure Frame where
  payload : Option Record
  input : Option (Option String)
  subject : Option String := none
  wrapped : Option (Option String) := none
  released : List (Option String) := []

def Frame.wrap (s : Frame) (source : Operand) : Option Frame := do
  guard (source == .move 35 && s.wrapped.isNone)
  let fresh ← s.subject
  return {s with subject := none, wrapped := some (some fresh)}

def Frame.dropInput (s : Frame) : Option Frame := do
  let old ← s.input
  return {s with input := none, released := s.released ++ [old]}

def Frame.write (s : Frame) (source : Operand) : Option Frame := do
  guard (source == .move 34 && s.input.isNone)
  let fresh ← s.wrapped
  return {s with input := some fresh, wrapped := none}

def Frame.take (s : Frame) (source : Operand) : Option (Record × Frame) := do
  guard (source == .move 26 && s.subject.isNone && s.wrapped.isNone)
  let report ← s.payload
  let input ← s.input
  return ({report with input}, {s with payload := none, input := none})

def attach (p : Program) (subject : String) (base : Record) :
    Option (Record × List (Option String)) := do
  let init : Frame := ⟨some {base with input := none}, some base.input, none, none, []⟩
  let after ← if base.verdict = .no then do
    guard (p.edit == 13 && p.ownedAt == 14)
    let lifted ← ({init with subject := some subject}).wrap p.lift
    let dropped ← lifted.dropInput
    guard (p.dropAt == 15 && p.returnAt == 16)
    dropped.write p.assignment
  else do
    guard (p.bypass == 16)
    pure init
  let (report, gone) ← after.take p.takeReport
  guard (gone.payload.isNone && gone.input.isNone)
  return (report, gone.released)

theorem input_released (subject : String) (base : Record) (no : base.verdict = .no) :
    attach canonical subject base = some ({base with input := some subject}, [base.input]) := by
  unfold attach
  rw [ite_eq_left no]
  cases base
  rfl

theorem input_retained (subject : String) (base : Record) (other : base.verdict ≠ .no) :
    attach canonical subject base = some (base, []) := by
  unfold attach
  rw [ite_eq_right other]
  cases base
  rfl

theorem replacement_requires_drop (base : Record) (subject : String) :
    (⟨some base,some base.input,none,some (some subject),[]⟩ : Frame).write (.move 34) = none :=
  rfl

theorem report_move_disables_reuse (base : Record) :
    (do let (_,after) ← (⟨some base,some base.input,none,none,[]⟩ : Frame).take (.move 26)
        after.take (.move 26)) = none := rfl

/-- Execute the existing interpreted base report, then the diagnostic arm. -/
def draft (p : Program) (cfg : NativeConfig) (time : Measured) (graph : Nfa)
    (subject : String) (backend : BackendResult) : Option (Record × List (Option String)) := do
  let image := MatchRelA4MatchReport.capturedReport
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward
  let worker := MatchRelG3ApiEntry.defaultBackend
  let witness ← MatchRelA4MatchReport.executeWitness image backend.raw
  let args := MatchRelA4MatchReport.arguments image MatchRelA4MatchReport.modelCalls graph
    backend.raw cfg.settings time.parsingMs time.buildMs worker
  let base ← (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase runtime
    {args with witness}).bind (MatchRelA4BaseReport.project cfg.settings)
  attach p subject base

theorem draft_exact {mir : String} {p : Program} (checked : decode mir = some p)
    (cfg : NativeConfig) (time : Measured) (graph : Nfa) (subject : String) (backend : BackendResult) :
    (draft p cfg time graph subject backend).map Prod.fst =
      Report.draft cfg time graph subject backend := by
  unfold draft Report.draft MatchRelA4BaseReport.executeWithBase
  rw [(admitted checked).2]
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  congr
  funext witness
  congr
  funext report
  change (attach canonical subject report).map Prod.fst =
    some (if report.verdict = .no then {report with input := some subject} else report)
  by_cases no : report.verdict = .no
  · rw [input_released _ _ no, ite_eq_left no]
    rfl
  · rw [input_retained _ _ no, ite_eq_right no]
    rfl

end RegexRel.SourceMatch.Trust.PublicMatchOwnership
