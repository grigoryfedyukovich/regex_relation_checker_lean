import RegexRel.OneReader.ValidateCode
import RegexRel.OneReader.NfaClosureLinked
import RegexRel.OneReader.WorkerGraphFrontend
import RegexRel.OneReader.BaseReport

/-! The Match recheck independently consumes the actual live Nfa packet.  Its
matcher and timing refresh are partial interpreter calls, not supplied values.
A failed reached call is refused; a nondefinite verdict does not call them. -/
namespace RegexRel.OneReader.MatchValidatorService
open RustNfaArena (Nfa NfaWF)
open TimedWorker

structure ReplayChecks (image : Array String) : Prop where
  matches_ : NfaMatches.check image = true
  start : NfaStart.check image = true
  step : NfaStep.check image = true
  accept : NfaAccept.check image = true
  contains : CharSets.checkContains image = true
  closure : NfaClosure.check image = true

/-- The decoder is applied to the raw argument of the actual validator call,
not to a parallel graph supplied by a refinement witness. -/
def replay (image : Array String) (raw : Val) (subject : String) : Option Val := do
  let g ← decodeBuilderGraph raw
  let checked ← checkedBuilderGraph (graphReserve g) g.states.length raw
  let blank : Store := fun _ => .released
  let frame : Store := (blank.set 1 raw).set 2 (.str subject)
  NfaMatches.runChecked image (NfaBridge.linkedClosureWorld image checked g.states.length) subject frame

theorem replay_exact {image : Array String} (ok : ReplayChecks image) (g : Nfa)
    (wf : NfaWF (graphReserve g) g) (subject : String) :
    replay image (BuilderEntry.encodeNfa g) subject =
      (RustNfaStep.«matches» g g.states.length (NfaBridge.word subject)).map Val.bool := by
  simp [replay,decodeBuilderGraph_exact,
    checkedBuilderGraph_exact _ _ _ wf (Nat.le_refl _)]
  exact NfaBridge.checked_linked_closure_matches ok.matches_ ok.start ok.step ok.accept
    ok.contains ok.closure wf _ (Nat.le_refl _) _ _ _ rfl rfl

/-- The old value-model's environment is only the E3 library call surface.
Neither of its two first-party callback fields is used by the actual world. -/
def e3 (elapsed : Nat) : Validate.Env :=
  ⟨fun _ _ => false,fun _ => .released,.nat 0,fun _ => elapsed,"in_language"⟩

def world (image : Array String) (elapsed : Nat) : World :=
  let base := Validate.world (e3 elapsed)
  { base with call := fun name args s => match name with
    | "Nfa::matches" => match args with
      | [raw,.str subject] => do
        let .bool actual ← replay image raw subject | none
        return (.bool actual,s)
      | _ => none
    | "Timings::refresh_total" => match args with
      | [.ref owner path] => do
        let current ← sub (s owner) path
        let value ← BaseReport.refreshValue image current
        let updated ← put value (s owner) path
        return (.node "()" [],s.set owner updated)
      | _ => none
    | _ => base.call name args s }

def start (report raw : Val) (subject : String) : Store
  | 1 => .ref 800 []
  | 2 => raw
  | 3 => .str subject
  | 800 => report
  | 900 => .node "Yes" []
  | _ => .released

theorem matcher_denied {image elapsed raw subject s}
    (failed : replay image raw subject = none) :
    (world image elapsed).call "Nfa::matches" [raw,.str subject] s = none := by
  simp [world,failed]

theorem matcher_live {image elapsed raw subject hit s}
    (accepted : replay image raw subject = some (.bool hit)) :
    (world image elapsed).call "Nfa::matches" [raw,.str subject] s = some (.bool hit,s) := by
  simp [world,accepted]

theorem refresh_denied {image elapsed owner path old} {s : Store}
    (atPath : sub (s owner) path = some old)
    (failed : BaseReport.refreshValue image old = none) :
    (world image elapsed).call "Timings::refresh_total" [.ref owner path] s = none := by
  simp [world,atPath,failed]

end RegexRel.OneReader.MatchValidatorService
