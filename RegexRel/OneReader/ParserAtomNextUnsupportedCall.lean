import RegexRel.OneReader.ParserAtomNextReportError

namespace RegexRel.OneReader.ParserOuter
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)

def decodeErrorKind : Val → Option ErrorKind
  | .node "Syntax" [] => some .syntax
  | .node "Unsupported" [] => some .unsupported
  | _ => none

def decodeErrorHint : Val → Option (Option String)
  | .node "None" [] => some none
  | .node "Some" [.str hint] => some (some hint)
  | _ => none

/-- This is an exact decoder of the actual five native fields. It does
not construct a default hint, infer a kind from a message, or change the
reported byte span. -/
def decodeFrontendError : Val → Option FrontendError
  | .node "FrontendError" [kind,.str message,.nat first,.nat last,hint] => do
    let k ← decodeErrorKind kind
    let h ← decodeErrorHint hint
    return ⟨k,message,⟨first,last⟩,h⟩
  | _ => none

theorem decodeFrontendError_exact (e : FrontendError) :
    decodeFrontendError (FrontendErrors.encoded e) = some e := by
  rcases e with ⟨kind,msg,loc,hint⟩
  rcases loc with ⟨first,last⟩
  cases kind <;> cases hint <;> rfl

theorem decodeFrontendError_report (e : FrontendError) :
    decodeFrontendError (UnsupportedReport.failureValue e) = some e := by
  rw [← reportError_full,decodeFrontendError_exact]

theorem decodeFrontendError_legacyRefused (kind : String) (payload : Val) :
    decodeFrontendError (.node "FrontendError" [.node kind [],payload]) = none := by
  simp [decodeFrontendError]

def matchReceiver : Val := .dynRef "analysis::RelationBackend" 71 []

/-- Actual unsupported_report callback, invoked from the captured Match
body. The report proof uses the existing five-field reporting projection
of Config (its code never reads CI status); the original native packet,
if chosen, is checked before projection. The entire frontend error is
decoded and passed to the checked body, without a supplied report. -/
def checkedUnsupportedCall (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query input error config elapsed receiver owner : Val) : Option Val := do
  guard (ValueEquality.same query (.node "Match" []))
  let .str subject := input | none
  guard (subject == "regex")
  let e ← decodeFrontendError error
  guard (ValueEquality.same config (form.packet cfg))
  let .nat parse := elapsed | none
  guard (decide (parse < 2^128))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  UnsupportedReport.invoke img rt enc (UnsupportedReport.frame query subject e cfg.settings parse)

theorem checkedUnsupportedCall_exact {img : Array String} (gate : UnsupportedReport.check img = true)
    (rt : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (e : FrontendError) (parse : Nat) (fits : parse < 2^128) :
    checkedUnsupportedCall img rt enc cfg form (.node "Match" []) (.str "regex")
      (FrontendErrors.encoded e) (form.packet cfg) (.nat parse) matchReceiver (.node "AutomataBackend" []) =
      some (UnsupportedReport.expected rt enc (.node "Match" []) "regex" e cfg.settings parse) := by
  have f : parse < 340282366920938463463374607431768211456 := fits
  simp [checkedUnsupportedCall,guard,decodeFrontendError_exact,f,
    UnsupportedReport.exact img gate rt enc _ _ e cfg.settings parse fits]

theorem checkedUnsupportedCall_model {img : Array String} (gate : UnsupportedReport.check img = true)
    (rt : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (e : FrontendError) (parse : Nat) (fits : parse < 2^128) :
    checkedUnsupportedCall img rt enc cfg form (.node "Match" []) (.str "regex")
      (FrontendErrors.encoded e) (form.packet cfg) (.nat parse) matchReceiver (.node "AutomataBackend" []) =
      (MatchRelA4Unsupported.runUnsupported MatchRelA4Unsupported.pinnedUnsupported rt
        "regex" e cfg.settings parse).bind (UnsupportedReport.packOld enc) := by
  have f : parse < 340282366920938463463374607431768211456 := fits
  simp [checkedUnsupportedCall,guard,decodeFrontendError_exact,f,
    UnsupportedReport.model_exact img gate rt enc "regex" e cfg.settings parse fits]

def installUnsupportedCall (base : World) (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "unsupported_report" then
      match args with
      | [query,input,error,.ref 70 [],elapsed,receiver] => do
        let value ← checkedUnsupportedCall img rt enc cfg form query input error (s 70) elapsed receiver (s 71)
        return (value,s)
      | _ => none
    else base.call name args s

theorem installedUnsupported_exact {img : Array String} (gate : UnsupportedReport.check img = true)
    (base : World) (rt : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (e : FrontendError) (parse : Nat) (fits : parse < 2^128) (s : Store)
    (config : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (installUnsupportedCall base img rt enc cfg form).call "unsupported_report"
      [.node "Match" [],.str "regex",FrontendErrors.encoded e,.ref 70 [],.nat parse,matchReceiver] s =
      some (UnsupportedReport.expected rt enc (.node "Match" []) "regex" e cfg.settings parse,s) := by
  simp [installUnsupportedCall,config,owner,checkedUnsupportedCall_exact gate rt enc cfg form e parse fits]

theorem installedUnsupported_other (base : World) (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (name : String) (other : name ≠ "unsupported_report")
    (args : List Val) (s : Store) :
    (installUnsupportedCall base img rt enc cfg form).call name args s = base.call name args s := by
  simp [installUnsupportedCall,other]

end RegexRel.OneReader.ParserOuter
