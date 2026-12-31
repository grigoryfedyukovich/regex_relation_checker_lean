import RegexRel.OneReader.ParserAtomNextReportCall
import RegexRel.OneReader.Leaves

namespace RegexRel.OneReader.ParserOuter
open MatchRelA4Unsupported (FrontendError ErrorKind)
open OneReader.Leaves

def errorLeafGate (img : Array String) : Bool :=
  Id.errorKindEq.capture.check img && Id.inputError.capture.check img

def validKind (name : String) : Bool := name == "Syntax" || name == "Unsupported"

def validHint : Val → Bool
  | .node "None" [] | .node "Some" [.str _] => true
  | _ => false

/-- The discriminator is computed by the captured derived PartialEq body,
not by the outer world's arbitrary string-comparison callback. -/
def checkedErrorKindEq (img : Array String) (a b : Val) (s : Store) : Option Val := do
  let .node x [] := a | none
  let .node y [] := b | none
  guard (validKind x && validKind y)
  runChecked Id.errorKindEq.capture img (Leaves.world Leaves.errorKindTag) (pairFrame s a b)

/-- Into dispatches to the pinned From<FrontendError> body (library trait
glue is E3). A malformed legacy two-field FrontendError is refused. -/
def checkedErrorInto (img : Array String) (error : Val) (s : Store) : Option Val := do
  let .node "FrontendError" [.node k [],.str _,.nat _,.nat _,hint] := error | none
  guard (validKind k && validHint hint)
  runChecked Id.inputError.capture img (Leaves.world) (s.set 1 error)

theorem checkedErrorKindEq_model {img : Array String}
    (gate : Id.errorKindEq.capture.check img = true) (a b : ErrorKind) (s : Store) :
    checkedErrorKindEq img (FrontendErrors.kindVal a) (FrontendErrors.kindVal b) s =
      some (.bool (decide (a = b))) := by
  cases a <;> cases b <;>
    simp [checkedErrorKindEq,FrontendErrors.kindVal,validKind,guard,
      runChecked_eq _ _ _ _ gate,errorKindEq_exact,errorKindTag]

theorem checkedErrorInto_model {img : Array String}
    (gate : Id.inputError.capture.check img = true) (e : FrontendError) (s : Store) :
    checkedErrorInto img (FrontendErrors.encoded e) s =
      some (.node "Input" [FrontendErrors.encoded e]) := by
  rcases e with ⟨kind,msg,loc,hint⟩
  cases kind <;> cases hint <;>
    simp [checkedErrorInto,FrontendErrors.encoded,FrontendErrors.error,
      FrontendErrors.kindVal,FrontendErrors.hintVal,FrontendErrors.absent,FrontendErrors.present,
      validKind,validHint,guard,runChecked_eq _ _ _ _ gate,inputError_exact]

theorem checkedErrorInto_legacyRefused (img : Array String) (kind : String)
    (payload : Val) (s : Store) :
    checkedErrorInto img (.node "FrontendError" [.node kind [],payload]) s = none := by
  simp [checkedErrorInto]

/-- The actual Match core uses these two call shapes. Their local frames
do not change the caller store. Refused or wrongly shaped call arguments
cannot fall through to a permissive historical callback. -/
def installReportErrorLeaves (base : World) (img : Array String) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "<FrontendErrorKind as PartialEq>::eq" then
      match args with
      | [.ref 7 [0,0],.ref 72 []] => do
        let a ← sub (s 7) [0,0]
        let b := s 72
        let result ← checkedErrorKindEq img a b s
        return (result,s)
      | _ => none
    else if name = "<FrontendError as Into<AnalyzeError>>::into" then
      match args with
      | [error] => do
        let result ← checkedErrorInto img error s
        return (result,s)
      | _ => none
    else base.call name args s

theorem installedKindEq_exact {img : Array String} (gate : errorLeafGate img = true)
    (base : World) (s : Store) (e : FrontendError)
    (fromParse : s 7 = .node "Err" [FrontendErrors.encoded e])
    (promoted : s 72 = .node "Unsupported" []) :
    (installReportErrorLeaves base img).call "<FrontendErrorKind as PartialEq>::eq"
      [.ref 7 [0,0],.ref 72 []] s =
      some (.bool (decide (e.kind = .unsupported)),s) := by
  simp only [errorLeafGate,Bool.and_eq_true] at gate
  have eqGate := gate.1
  have kindField : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] =
      some (FrontendErrors.kindVal e.kind) := rfl
  have compare := checkedErrorKindEq_model eqGate e.kind .unsupported s
  simp [installReportErrorLeaves,fromParse,kindField,promoted,
    ← show FrontendErrors.kindVal .unsupported = .node "Unsupported" [] from rfl,compare]

theorem installedErrorInto_exact {img : Array String} (gate : errorLeafGate img = true)
    (base : World) (s : Store) (e : FrontendError) :
    (installReportErrorLeaves base img).call "<FrontendError as Into<AnalyzeError>>::into"
      [FrontendErrors.encoded e] s =
      some (.node "Input" [FrontendErrors.encoded e],s) := by
  simp only [errorLeafGate,Bool.and_eq_true] at gate
  have intoGate := gate.2
  simp [installReportErrorLeaves,checkedErrorInto_model intoGate]

theorem installedErrorOther (base : World) (img : Array String) (name : String)
    (notEq : name ≠ "<FrontendErrorKind as PartialEq>::eq")
    (notInto : name ≠ "<FrontendError as Into<AnalyzeError>>::into")
    (args : List Val) (s : Store) :
    (installReportErrorLeaves base img).call name args s = base.call name args s := by
  simp [installReportErrorLeaves,notEq,notInto]

end RegexRel.OneReader.ParserOuter
