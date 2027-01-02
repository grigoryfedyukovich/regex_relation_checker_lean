import RegexRel.OneReader.RelationCliExit
import RegexRel.OneReader.RelationCliPatchWorld
import RegexRel.OneReader.BaseReport
import RegexRel.OneReader.MatchWorkerBoundaryRun
import RegexRel.OneReader.ValidateCode

/-! Successful JSON continuation of the original CLI. The only external
content input is serde's serialization of the *actual* live report.
First-party total-refresh and both numeric edits execute their own
captured bodies. The checked path records both clock observations,
both patch-local destructor receipts, publication and String retirement. -/
namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
open MatchWorkerBoundary (runUntil)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def stdoutSlot : Nat := 981
def clockSlot : Nat := 982
def patchSlot : Nat := 983
def lineFmt : String := "b\"\\xc0\\x01\\n\\x00"
def unitVal : Val := .node "()" []
def ok (v : Val) := Val.node "Ok" [v]
def cont (v : Val) := Val.node "Continue" [v]
def startValue (n : Nat) : Val := .node "Instant" [.nat n]
def clockRecord (s : Store) (event : String) (n : Nat) :=
  s.set clockSlot (.node event [.nat n,s clockSlot])
def patchRecord (s : Store) (event : Val) :=
  s.set patchSlot (.node "PatchReceipt" [event,s patchSlot])

/-- E3: serde, monotone render clock, formatting and stdout. The caller
does not supply a patch result, a refreshed timing packet, or a verdict. -/
structure Services where
  serialize : Val → Option String
  start : Nat
  finish : Nat

def world (cli img : Array String) (e : Services) : World where
  tagNumber t := if t == "Break" then 1 else 0
  const name :=
    if name == "render_analysis_error" || name == "ZeroSized: {closure@src/main.rs:554:70: 554:77}" then
      some (.node "Function" [.str name]) else none
  call name xs s :=
    match name,xs with
    | "Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>",
        [.node "Ok" [v],.node "Function" [.str "render_analysis_error"]] => some (ok v,s)
    | "Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>",
        [.node "Ok" [.str v],.node "Function" [.str "ZeroSized: {closure@src/main.rs:554:70: 554:77}"]] => some (ok (.str v),s)
    | "<Result<regexrel::Report, (u8, std::string::String)> as Try>::branch",[.node "Ok" [v]] => some (cont v,s)
    | "<Result<std::string::String, (u8, std::string::String)> as Try>::branch",[.node "Ok" [.str v]] => some (cont (.str v),s)
    | "<Result<(), (u8, std::string::String)> as Try>::branch",[.node "Ok" [.node "()" []]] => some (cont unitVal,s)
    | "Instant::now",[] => some (startValue e.start,clockRecord s "RenderStart" e.start)
    | "Instant::elapsed",[r] => do
      let (none,.node "Instant" [.nat start]) ← receiver s r | none
      guard (start == e.start && decide (start ≤ e.finish))
      return (.nat (e.finish-start),clockRecord s "RenderFinish" e.finish)
    | "Duration::as_millis",[r] => do
      let (none,.nat n) ← receiver s r | none
      guard (decide (n < 2^128))
      return (.nat n,s)
    | "serde_json::to_string_pretty::<regexrel::Report>",[r] => do
      let (none,report) ← receiver s r | none
      let text ← e.serialize report
      return (ok (.str text),s)
    | "Timings::refresh_total",[.ref owner path] => do
      guard (BaseReport.refreshLayout img)
      let time ← sub (s owner) path
      let next ← BaseReport.refreshValue img time
      let updated ← put next (s owner) path
      return (unitVal,s.set owner updated)
    | "patch_json_number",[.ref owner [],.str field,.nat old,.nat new] => do
      let .str draft := s owner | none
      let (status,next,receipt) ← RelationCliPatch.invoke cli draft field old new
      return (status,patchRecord (s.set owner next) receipt)
    | "core::fmt::rt::Argument::<'_>::new_display::<std::string::String>",[r] => do
      let (none,.str value) ← receiver s r | none
      return (.node "Display" [.str value],s)
    | "Arguments::<'_>::new::<4, 1>",[.str fmt,r] => do
      guard (fmt == lineFmt)
      let (none,.node "[]" [.node "Display" [.str value]]) ← receiver s r | none
      return (.node "Arguments" [.str (value ++ "\n")],s)
    | "std::io::_print",[.node "Arguments" [.str text]] =>
      some (unitVal,s.set stdoutSlot (.str text))
    | _,_ => (RelationCliExit.world cli img).call name xs s

def render (cli img : Array String) (e : Services) (s : Store) : Option Store := do
  guard (runnerBody.check cli)
  let code ← compile runnerBody.capture.text
  runUntil (world cli img e) code 125 24 83 s

/-- The external serializer has only seen the report before timing update.
The observed fresh output is a string exactly equal to its patched text
plus one native newline. -/
def rendering (e : Services) := e.finish-e.start
def beforeTime (a b c d e old prior : Nat) := Refresh.timings a b c d e old (.nat prior)
def newTime (a b c d e : Nat) (svc : Services) :=
  Refresh.timings a b c d e (rendering svc) (.nat (Refresh.total a b c d e (rendering svc)))

theorem refresh_exact {img : Array String} (gate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (a b c d e f : Nat) (prior : Val) (fit : Refresh.total a b c d e f < 2^128) :
    BaseReport.refreshValue img (Refresh.timings a b c d e f prior) =
      some (Refresh.timings a b c d e f (.nat (Refresh.total a b c d e f))) := by
  have lowered : Refresh.admitted BaseReport.refreshCapture.text = true := typed
  unfold BaseReport.refreshValue
  rw [if_pos gate,Refresh.runTyped_eq lowered]
  have exactRun := Refresh.exact ⟨fun _ => 0,fun _ => none,fun _ _ _ => none⟩
    BaseReport.scratch a b c d e f prior fit
  have projected := congrArg (Option.map Prod.snd) exactRun
  change (Refresh.runBody ⟨fun _ => 0,fun _ => none,fun _ _ _ => none⟩
    (Refresh.entered BaseReport.scratch (Refresh.timings a b c d e f prior))).map (· 17) = _
  simpa [Option.map_map,Function.comp_def] using projected

end RegexRel.OneReader.RelationCliJson
