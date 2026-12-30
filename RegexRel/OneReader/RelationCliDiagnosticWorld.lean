import RegexRel.OneReader.RelationCliDiagnosticCode
import RegexRel.OneReader.FrontendErrorModel
import RegexRel.SourceRelation.Diagnostics

/-! Actual input-error arm of render_analysis_error. The internal-error
arm needs Args/Debug services and is intentionally refused on this
certified parser-error path. -/
namespace RegexRel.OneReader.RelationCliDiagnostic
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchJSON (lit dec)
open MatchRelA4CliDraft (layout)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def unitVal : Val := .node "()" []
def parseFmt : String := "b\"\\rinput error [\\xc0\\x0b] at bytes \\xc0\\x02..\\xc0\\x02: \\xc0\\x00"
def hintFmt : String := "b\"\\x07\\nhint: \\xc0\\x00"
-- The reader preserves the opening marker but strips the final quote.
def parseLiteral := parseFmt
def hintLiteral := hintFmt
def firstText (kind : String) (a b : Nat) (message : String) : String :=
  String.ofList (layout ["input error [", "] at bytes ", "..", ": ", ""] [lit kind,dec a,dec b,lit message])
def hintText (hint : String) : String := String.ofList (layout ["\nhint: ", ""] [lit hint])
def errorText (e : FrontendError) : String :=
  let first := firstText e.kind.label e.location.start e.location.stop e.message
  match e.hint with | none => first | some hint => first ++ hintText hint

def journal : Nat := 900
def dropEntry (log : Val) (owner : Nat) (path : List Nat) (v : Val) : Val :=
  .node "DiagnosticDrop" [.ref owner path,v,log]
def world : World where
  tagNumber := fun tag => if tag == "Input" || tag == "Syntax" || tag == "None" then 0 else 1
  const := fun k => if k == "INPUT_ERROR_EXIT" then some (.nat 2) else none
  call name xs s := match name,xs with
    | "core::fmt::rt::Argument::<'_>::new_display::<&str>",[v] |
      "core::fmt::rt::Argument::<'_>::new_display::<usize>",[v] |
      "core::fmt::rt::Argument::<'_>::new_display::<std::string::String>",[v] => do
        let (none,x) ← receiver s v | none
        return (.node "Display" [x],s)
    | "Arguments::<'_>::new::<37, 4>",[.str fmt,v] => do
        guard (fmt == parseLiteral)
        let (none,.node "[]" [.node "Display" [.str kind],.node "Display" [.nat a],
          .node "Display" [.nat b],.node "Display" [.str msg]]) ← receiver s v | none
        return (.node "Arguments" [.str (firstText kind a b msg)],s)
    | "Arguments::<'_>::new::<10, 1>",[.str fmt,v] => do
        guard (fmt == hintLiteral)
        let (none,.node "[]" [.node "Display" [.str hint]]) ← receiver s v | none
        return (.node "Arguments" [.str (hintText hint)],s)
    | "format",[.node "Arguments" [.str text]] | "must_use::<std::string::String>",[.str text] => some (.str text,s)
    | "<std::string::String as Deref>::deref",[v] => do
        let (none,.str text) ← receiver s v | none
        return (.str text,s)
    | "std::string::String::push_str",[.ref k path,.str text] => do
        let .str current ← sub (s k) path | none
        let next ← put (.str (current ++ text)) (s k) path
        return (unitVal,s.set k next)
    | "@drop",[.ref owner path,v] => some (unitVal,s.set journal (dropEntry (s journal) owner path v))
    | _,_ => none

def check (cli : Array String) : Bool :=
  diagnosticBody.check cli && cli[3]? == some "const INPUT_ERROR_EXIT: u8 = const 2_u8;"
def frame (seed : Store) (v : Val) : Store := seed.set 1 v
def invoke (cli : Array String) (seed : Store) (v : Val) : Option (Val × Val) := do
  guard (check cli)
  let code ← compile diagnosticCapture.text
  let t ← run world code 30 0 (frame seed v)
  return (t 0,t journal)
def expected (e : FrontendError) : Val := .node "" [.nat 2,.str (errorText e)]
def expectedLog (seed : Store) (e : FrontendError) : Val :=
  let log := match e.hint with
    | none => seed journal
    | some hint => dropEntry (dropEntry (seed journal) 27 [] (.str (hintText hint))) 22 [] (.str hint)
  dropEntry log 3 [1] (.str e.message)

theorem input_exact {cli : Array String} (gate : check cli = true) (seed : Store) (e : FrontendError) :
    invoke cli seed (.node "Input" [FrontendErrors.encoded e]) = some (expected e,expectedLog seed e) := by
  have g := (Bool.and_eq_true_iff.mp gate).1
  have lowered : compile diagnosticCapture.text = some diagnosticCode := ReportHelpers.CheckedBody.compiled g
  simp only [invoke,guard,gate,ite_true,lowered,Bind.bind,Option.bind_some,pure]
  rcases e with ⟨kind,msg,⟨a,b⟩,hint⟩
  cases kind <;> cases hint <;> rfl

theorem errorText_model (e : FrontendError) :
    errorText e = String.ofList (SourceMatch.TextOut.diagnosticError [] (SourceRelation.Diagnostics.diagnosticError e)).message := by
  rcases e with ⟨kind,msg,loc,hint⟩
  cases kind <;> cases hint <;>
    simp [errorText,firstText,hintText,SourceRelation.Diagnostics.diagnosticError,
      SourceMatch.TextOut.diagnosticError,SourceMatch.TextOut.frontendMessage,String.ofList_append,ErrorKind.label]

end RegexRel.OneReader.RelationCliDiagnostic
