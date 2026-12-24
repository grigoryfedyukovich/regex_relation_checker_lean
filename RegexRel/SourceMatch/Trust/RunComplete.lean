module
public import RegexRel.SourceMatch.Trust.RunOwners

/-! Exact first refusal or a complete Match decision. The unbounded
specification is not consulted by the executable. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42
open LiveBuild (Plan Receipt Built FirstDenial)
open MatchRelG3RawNfa (NativeConfig)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {files : PublicPin.Files} {cfg : NativeConfig} {time : Public.Time} {text input : String}

theorem live_owners (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64)
    {paid : List Cut} {cut : Cut}
    (stopped : run c limits bytes time cfg text input = ⟨paid,.error (.denied cut)⟩) :
    LiveOwners c limits bytes cfg text paid cut := by
  have prior := front_cases c (parserLimits limits) bytes (policy cfg bytes) cfg text width
  unfold run at stopped
  cases stage : front c (parserLimits limits) bytes (policy cfg bytes) cfg text with
  | mk es out =>
    rw [stage] at prior stopped
    cases out with
    | error f =>
      cases f with
      | invalidDomain => cases stopped
      | denied op =>
        cases stopped
        exact .inl ⟨es,op,rfl,rfl,prior⟩
    | ok value =>
      change ((after c time cfg input value).run (denied cfg limits bytes)).prepend
        (es.map Cut.prepare) = _ at stopped
      cases step : (after c time cfg input value).run (denied cfg limits bytes) with
      | mk ys result =>
        rw [step] at stopped
        cases result with
        | ok => cases stopped
        | error f =>
          cases f with
          | invalidDomain => cases stopped
          | denied op =>
            cases stopped
            exact .inr ⟨es,value,ys,stage,prior,
              front_handoff c (parserLimits limits) bytes (policy cfg bytes) cfg text width stage,
              rfl,after_owners _ _ _ _ _ _ step⟩

def Outcome (cfg : NativeConfig) (text input : String) (time : Public.Time) :
    Except (LiveBuild.Fault Cut) Reply → Prop
  | .error (.denied _) => True
  | .error .invalidDomain => False
  | .ok value => Decision cfg text input time value

theorem outcome (c : Live.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : time.Valid input.length) (limits : Site → Nat) (bytes : Nat) :
    Outcome cfg text input time (run c limits bytes time cfg text input).output := by
  have width : text.utf8ByteSize < 2^64 :=
    Nat.lt_of_le_of_lt (scope.bytes text (by simp)) (by decide)
  have prior := front_cases c (parserLimits limits) bytes (policy cfg bytes) cfg text width
  unfold run
  cases stage : front c (parserLimits limits) bytes (policy cfg bytes) cfg text with
  | mk es out =>
    rw [stage] at prior
    cases out with
    | error f =>
      cases f with
      | invalidDomain => exact prior
      | denied _ => exact True.intro
    | ok v =>
      obtain ⟨answer,full,valid⟩ := after_decision c scope clock v prior
      change Outcome cfg text input time ((after c time cfg input v).run (denied cfg limits bytes)).output
      rcases (after c time cfg input v).run_result (denied cfg limits bytes) with
        ⟨_,_,stopped,_⟩ | ⟨ok,_⟩
      · rw [stopped]
        exact True.intro
      · rw [ok,full]
        exact valid

/-- A reference list indexed by the canonical request. No logical premise
about successful parsing, room, machine width or the worker is supplied. -/
def reference (c : Live.Certificate files) (bytes : Nat) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) : List Cut :=
  if width : text.utf8ByteSize < 2^64 then
    (schedule c bytes time cfg text input width).reference
  else []

def Contract (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) : Prop :=
  let actual := run c limits bytes time cfg text input
  let full := reference c bytes time cfg text input
  (∃ paid cut, actual = ⟨paid,.error (.denied cut)⟩ ∧
    FirstDenial (denied cfg limits bytes) full paid cut ∧
    LiveOwners c limits bytes cfg text paid cut) ∨
  (∃ reply, actual = ⟨full,.ok reply⟩ ∧
    (∀ cut ∈ full, denied cfg limits bytes cut = false) ∧ Decision cfg text input time reply)

theorem execution (c : Live.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : time.Valid input.length) (limits : Site → Nat) (bytes : Nat) :
    Contract c limits bytes time cfg text input := by
  have width : text.utf8ByteSize < 2^64 :=
    Nat.lt_of_le_of_lt (scope.bytes text (by simp)) (by decide)
  have valid := outcome c scope clock limits bytes
  simp only [Contract,reference,dite_eq_left width]
  cases ran : run c limits bytes time cfg text input with
  | mk paid out =>
    rw [ran] at valid
    cases out with
    | error f =>
      cases f with
      | invalidDomain => exact False.elim valid
      | denied cut =>
        exact .inl ⟨paid,cut,rfl,(first_denial _ _ _ _ _ _ _ width _ _).mp ran,
          live_owners _ _ _ _ _ _ _ width ran⟩
    | ok answer =>
      rw [run_exact _ _ _ _ _ _ _ width] at ran
      obtain ⟨paidEq,all⟩ := Plan.run_success ran
      subst paid
      exact .inr ⟨answer,rfl,all,valid⟩

end RegexRel.SourceMatch.Trust.Match42
