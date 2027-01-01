import RegexRel.OneReader.ParserAtomNextMatchRefusal
import RegexRel.OneReader.BuildRefusalFacts
import RegexRel.OneReader.MatchSizeBuilderEdges

namespace RegexRel.OneReader.MatchSizeRefusal
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open SourceMatch.Size (Refusal)
open BuilderErrorMessage (Kind)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def kindOf : Refusal → Kind
  | .stateLimit => .stateLimit
  | .depthLimit => .depthLimit

def decodeKind : Val → Option Kind
  | .node "StateLimit" [] => some .stateLimit
  | .node "DepthLimit" [] => some .depthLimit
  | .node "Timeout" [] => some .timeout
  | _ => none

theorem decodeKind_exact (k : Kind) : decodeKind (BuilderErrorMessage.tag k) = some k := by cases k <;> rfl

def input (cfg : NativeConfig) (k : Kind) (left parse build : Nat) : BuildRefusal.Input :=
  ⟨k,"regex",left,none,cfg.settings,parse,build⟩

def counts (left : Nat) : Val := .node "" [.nat left,.node "None" []]
def times (parse build : Nat) : Val := .node "" [.nat parse,.nat build]

/-- Match's actual seven build_refusal_report arguments. This handles both
size refusals (0 states and zero build time) and later budget timeouts.
The report's existing five-field settings projection follows a checked
native/legacy Config equality. The child returns its actual report and
its explicit local drop journal, not a supplied report. -/
def checkedBuildRefusal (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query role kind count config elapsed receiver owner : Val)
    (s : Store) : Option (Val × Val) := do
  guard (ValueEquality.same query (.node "Match" []))
  guard (ValueEquality.same role (.str "regex"))
  let k ← decodeKind kind
  let .node "" [.nat left,.node "None" []] := count | none
  let .node "" [.nat parse,.nat build] := elapsed | none
  guard (ValueEquality.same config (form.packet cfg))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  guard (decide (parse + build < 2^128))
  BuildRefusal.runRefusal img r enc s (input cfg k left parse build)

theorem checkedBuildRefusal_exact {img : Array String} (gate : BuildRefusal.gate img = true)
    (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (k : Kind) (left parse build : Nat) (fits : parse+build < 2^128) (s : Store) :
    checkedBuildRefusal img r enc cfg form (.node "Match" []) (.str "regex") (BuilderErrorMessage.tag k)
      (counts left) (form.packet cfg) (times parse build) matchReceiver (.node "AutomataBackend" []) s =
      some (BuildRefusal.shaped r enc (input cfg k left parse build)
        (.node "Some" [.str "regex"]) (.node "None" []), BuildRefusal.expectedLog r enc) := by
  have f : parse+build < 340282366920938463463374607431768211456 := fits
  have accepted := BuildRefusal.accepted gate r enc s (input cfg k left parse build) fits
  simp [checkedBuildRefusal,guard,decodeKind_exact,counts,times,f,accepted]
  rfl

/-- The separate slot 74 carries actual report-local drop evidence;
the caller's drops remain slot 73. The caller's expression drop is
handled here too, recording the old owned value before the evaluator
marks the place released. Other calls delegate without change. -/
def installRefusal (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "build_refusal_report" then
      match args with
      | [q,role,k,c,.ref 70 [],t,receiver] => do
        let (report,log) ← checkedBuildRefusal img r enc cfg form q role k c (s 70) t receiver (s 71) s
        return (report,s.set 74 log)
      | _ => none
    else if name = "@drop" then
      match args with
      | [.ref 6 [],expr] => some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr))
      | _ => base.call name args s
    else base.call name args s

theorem installedRefusal_exact {img : Array String} (gate : BuildRefusal.gate img = true)
    (base : World) (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (k : Kind) (left parse build : Nat) (fits : parse+build < 2^128) (s : Store)
    (conf : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (installRefusal base img r enc cfg form).call "build_refusal_report"
      [.node "Match" [],.str "regex",BuilderErrorMessage.tag k,counts left,.ref 70 [],times parse build,matchReceiver] s =
      some (BuildRefusal.shaped r enc (input cfg k left parse build)
        (.node "Some" [.str "regex"]) (.node "None" []),s.set 74 (BuildRefusal.expectedLog r enc)) := by
  simp [installRefusal,conf,owner,checkedBuildRefusal_exact gate r enc cfg form k left parse build fits]

theorem installedRefusal_drop (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (s : Store) (expr : Val) :
    (installRefusal base img r enc cfg form).call "@drop" [.ref 6 [],expr] s =
      some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr)) := rfl

theorem installedRefusal_other (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (name : String) (args : List Val) (s : Store)
    (other : name ≠ "build_refusal_report") (notDrop : name ≠ "@drop") :
    (installRefusal base img r enc cfg form).call name args s = base.call name args s := by
  simp [installRefusal,other,notDrop]

end RegexRel.OneReader.MatchSizeRefusal
