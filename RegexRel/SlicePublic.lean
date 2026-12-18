module

public import RegexRel.SliceBackend
public import RegexRel.MatchSourceEntry

@[expose] public section
namespace RegexRel.SlicePublic

open RustNfaArena RustNfaMatch MatchReportValidation
open RustSearchExpand (ObservationSupply)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open SliceReplay (Code original)
open MatchSourceEntry (Result Spec Decisive)
open SliceBundle (extract pinned load)

def validateWith (p : Code) (debug : Bool) (g : Nfa) (slots : Nat)
    (s : String) (fields : Fields) : Option Bool :=
  match claim fields.verdict with
  | none => some true
  | some b => (SliceReplay.run p debug g slots s).map (fun pair => decide (pair.1 = b))

def publishWith (p : Code) (debug : Bool) (g : Nfa) (slots cap d : Nat)
    (clock : ObservationSupply) (s : String) : Option PublicReport := do
  let r ← SliceBackend.backend p debug g slots cap d clock s
  let valid ← validateWith p debug g slots s (output s r.stop)
  if valid then some (render g cap d s r) else none

theorem publish_eq {resources g slots} (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (debug : Bool) (cap d : Nat) (clock : ObservationSupply) (s : String) :
    publishWith original debug g slots cap d clock s = publish g slots cap d clock s := by
  have valid (f : Fields) : validateWith original debug g slots s f = validate g slots s f := by
    unfold validateWith validate
    cases claim f.verdict with
    | none => rfl
    | some b => simp only [SliceReplay.refines wf room]
  simp only [publishWith, publish, SliceBackend.refines wf room, valid]

def dispatch (p : Code) (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) : Option Result :=
  match checkedWhole policy pattern with
  | .error err =>
    match err.reason.category with
    | .unsupported => some (.unsupported err (MatchSourceEntry.unsupportedReport cap d))
    | .syntax => some (.syntaxError err)
  | .ok out => do
    let g ← RustNfaCompile.fromExpr resources out.expr
    let result ← publishWith p debug g resources.stateSlots cap d clock s
    return .returned result

/-- The outer error means the selected Rust fragments failed the check.
An inner none denotes an undefined model operation. Timeouts and state limits
remain regular reports. -/
def check (charset nfa : String) (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) :
    Except Unit (Option Result) :=
  match load (extract charset nfa) with
  | none => .error ()
  | some p => .ok (dispatch p debug policy resources pattern s cap d clock)

theorem gate (charset nfa : String) (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) :
    check charset nfa debug policy resources pattern s cap d clock =
      if extract charset nfa = pinned then
        .ok (dispatch original debug policy resources pattern s cap d clock)
      else .error () := by
  unfold check
  generalize extract charset nfa = x
  by_cases ok : x = pinned
  · have parsed := (SliceBundle.load_iff x original).mpr ⟨ok,rfl⟩
    rw [ite_eq_left ok, parsed]
  · rw [ite_eq_right ok, SliceBundle.refused ok]

theorem rejection {charset nfa policy pattern err} (bound : extract charset nfa = pinned)
    (failed : checkedWhole policy pattern = .error err)
    (debug : Bool) (resources : Resources) (s : String) (cap d : Nat) (clock : ObservationSupply) :
    check charset nfa debug policy resources pattern s cap d clock =
      .ok (MatchSourceEntry.entry policy resources pattern s cap d clock) := by
  rw [gate, ite_eq_left bound, dispatch, MatchSourceEntry.entry, failed]
  rfl

def Fits (keys : List Key) (s : String) (cap d : Nat) (clock : ObservationSupply) : Prop :=
  keys.toFinset.card ≤ max 1 cap ∧ ∀ i, i < s.length → clock i < d

theorem classify {f : Fields} {s : String} {member fits : Prop}
    (spec : Spec s member f) (complete : Decisive f ↔ fits) :
    (f.verdict = .yes ↔ member ∧ fits) ∧
    (f.verdict = .no ↔ ¬ member ∧ fits) ∧
    (f.verdict = .unknown ↔ ¬ fits) := by
  rw [← complete]
  unfold Spec at spec
  unfold Decisive
  cases h : f.verdict <;> simp [h] at spec ⊢ <;> tauto

theorem contract (charset nfa : String) (bound : extract charset nfa = pinned)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (clock : ObservationSupply) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr) :
    ∃ g start keys r,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      SliceBackend.backend original debug g resources.stateSlots cap d clock s = some r ∧
      check charset nfa debug policy resources pattern s cap d clock =
        .ok (some (.returned (render g cap d s r))) ∧
      MatchExactAdmission.Charges s.length r ∧
      r.position.seen.card ≤ s.length + 1 ∧ r.transitions ≤ s.length ∧
      Spec s (sourceWord s ∈ PatternLanguage policy pattern.toList) (output s r.stop) ∧
      ((output s r.stop).verdict = .yes ↔
        sourceWord s ∈ PatternLanguage policy pattern.toList ∧ Fits keys s cap d clock) ∧
      ((output s r.stop).verdict = .no ↔
        sourceWord s ∉ PatternLanguage policy pattern.toList ∧ Fits keys s cap d clock) ∧
      ((output s r.stop).verdict = .unknown ↔ ¬ Fits keys s cap d clock) := by
  obtain ⟨g,start,keys,r,built,first,route,ran,reported,charges,vis,gen,spec,complete,_⟩ :=
    MatchSourceEntry.entry_contract policy resources pattern s cap d clock out
      sameWord positiveWord repeatFits parsed room
  obtain ⟨graph,made,wf,_⟩ := RustParserSound.parsed_compilation policy pattern out
    resources sameWord positiveWord repeatFits parsed room
  have same := Option.some.inj (made.symm.trans built)
  subst graph
  refine ⟨g,start,keys,r,built,first,route,?_,?_,charges,vis,gen,spec,classify spec complete⟩
  · rwa [SliceBackend.refines wf wf.stateSlots]
  · rw [gate, ite_eq_left bound]
    apply congrArg Except.ok
    rw [← reported, dispatch, MatchSourceEntry.entry, parsed]
    simp only [built, Option.bind_eq_bind, Option.bind_some, publish_eq wf wf.stateSlots]

end RegexRel.SlicePublic
