module

public import RegexRel.SourceMatch.Trust.LeafAnalyzeReturns

/-! Decode the validator Result discrimination and the distinct AnalyzeError
residual under the pinned analyzer body. The entire error becomes the
returned Result before the cleanup program releases report, graph and Expr. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafAnalyzeValidation

open LeafDotFrames (fields)
open LeafAnalyzeReturns (NativeError)
open MatchRelA4ValidateDecode (Error)
open MatchRelG3CliControl (AnalysisError)
open MatchRelG3Lift (Out Wire)
open MatchRelG3RawNfa (NativeConfig)
open PublicMatchExecution (ImageText)
open PublicPin (Block)
open MatchRoute (analyzeBody)
open RustNfaArena (Nfa)
open RustParserRecursive (Parsed)

structure Code where
  tryReturn : Nat
  continued : Nat
  rejected : Nat
  dead : Nat
  afterResidual : Nat
  deriving DecidableEq, Repr

def canonical : Code := ⟨27,28,29,3,30⟩

def read (blocks : List Block) : Option Code := do
  let tryBranch ← blocks[26]?
  let [] := tryBranch.statements | none
  let [tryReturn] ← fields tryBranch.terminator
    "_57 = <Result<(), AnalyzeError> as Try>::branch(move _58) -> [return: bb§, unwind unreachable];" | none
  let branch ← blocks[tryReturn]?
  guard (branch.statements == ["_61 = discriminant(_57);"])
  let [continued,rejected,dead] ← fields branch.terminator
    "switchInt(move _61) -> [0: bb§, 1: bb§, otherwise: bb§];" | none
  let broken ← blocks[rejected]?
  guard (broken.statements ==
    ["_62 = move ((_57 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"])
  let [afterResidual] ← fields broken.terminator
    "_0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _62) -> [return: bb§, unwind unreachable];" | none
  guard ((← blocks[dead]?).terminator == "unreachable;")
  return ⟨tryReturn,continued,rejected,dead,afterResidual⟩

def pinned : Option Code := read analyzeBody.blocks

set_option maxRecDepth 8192 in
theorem pinned_exact : pinned = some canonical := by decide +kernel

def decode (mir : String) : Option Code := do
  guard (analyzeBody.check (Artifact.rows mir))
  pinned

def branch : Except NativeError Unit → Option (Except NativeError Empty)
  | .ok () => none
  | .error error => some (.error error)

def fromResidual : Except NativeError Empty → Except NativeError Unit
  | .error error => .error error
  | .ok impossible => nomatch impossible

def encode : Error → NativeError
  | .internal message => .internal message

structure Receipt where
  result : Except NativeError Unit
  blocks : List Nat
  cleanupEntry : Nat

def execute (code : Code) (validation : Except Error Unit) : Option Receipt := do
  guard (code.tryReturn == 27)
  match branch (validation.mapError encode) with
  | none =>
    guard (code.continued == 28)
    return ⟨.ok (),[26,27,28],28⟩
  | some residual =>
    guard (code.rejected == 29 && code.afterResidual == 30)
    let published := fromResidual residual
    return ⟨published,[26,27,29],code.afterResidual⟩

def run (validation : Except Error Unit) : Option Receipt :=
  pinned.bind fun code => execute code validation

theorem run_exact (validation : Except Error Unit) :
    run validation =
      some (match validation with
        | .ok () => ⟨.ok (),[26,27,28],28⟩
        | .error error => ⟨.error (encode error),[26,27,29],30⟩) := by
  rw [run,pinned_exact]
  cases validation with
  | ok done => cases done; rfl
  | error error => rfl

def finishValidation (cleanup : MatchCleanup.Program) (tree : Parsed) (graph : Nfa)
    (report : MatchReport.Record) (validation : Except Error Unit) : Wire := do
  let checked ← run validation
  MatchCleanup.cleanup cleanup ⟨some tree,some graph,some (.inl report : Out),[]⟩
    (checked.result.mapError NativeError.project)

theorem finishValidation_exact (cleanup : MatchCleanup.Program) (tree : Parsed) (graph : Nfa)
    (report : MatchReport.Record) (validation : Except Error Unit) :
    finishValidation cleanup tree graph report validation =
      MatchCleanup.finish cleanup tree graph report validation := by
  unfold finishValidation
  rw [run_exact]
  cases validation with
  | ok done => cases done; rfl
  | error error => cases error; rfl

set_option maxRecDepth 8192 in
theorem library_decode (c : ForwardMatch.Certificate files) :
    decode (ImageText c.base.charset) = pinned := by
  have body := (ForwardMatch.library_image c).read
    (List.mem_of_getElem? (i := 30) (a := analyzeBody) rfl)
  simp [decode,PublicPin.Body.check_iff.mpr body,guard]

theorem finishValidation_decoded (c : ForwardMatch.Certificate files) (cleanup : MatchCleanup.Program)
    (tree : Parsed) (graph : Nfa) (report : MatchReport.Record) (validation : Except Error Unit) :
    finishValidation cleanup tree graph report validation = (do
      let code ← decode (ImageText c.base.charset)
      let checked ← execute code validation
      MatchCleanup.cleanup cleanup ⟨some tree,some graph,some (.inl report : Out),[]⟩
        (checked.result.mapError NativeError.project)) := by
  rw [library_decode c, finishValidation, run]
  cases pinned <;> rfl

end RegexRel.SourceMatch.Trust.LeafAnalyzeValidation
