module

public import RegexRel.AnalysisFiles
public import RegexRel.SlicePublic

@[expose] public section
namespace RegexRel.AnalysisContract

open RustNfaArena RustNfaMatch
open RustSearchExpand (ObservationSupply)
open RustParserAnchors (checkedWhole)
open RustPublicParsedMatch (sourceWord)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (Input Code extract load pinned original)
open AnalysisGateway (Result project)
open AnalysisFirstStop (Earliest tests)
open AnalysisReport (Kind readToken wire)
open SlicePublic (Fits)

def replay (p : Code) (debug : Bool) (slots : Nat) : AnalysisGateway.Replay :=
  fun g s => SliceReplay.run p.1 debug g slots s

def select (dispatch : Code → Option Result) : Option Code → Except Unit (Option Result)
  | none => .error ()
  | some p => .ok (dispatch p)

/-- The outer error is a source mismatch. Front-end failures, refusals and
actual answers are distinguished by the inner result. -/
def check (x : Input) (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) : Except Unit (Option Result) :=
  select (fun p => AnalysisGateway.entry p.2 (replay p debug resources.stateSlots)
      policy resources pattern s cap d clock) (load x)

theorem accepted {x : Input} (ok : x = pinned)
    (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) :
    check x debug policy resources pattern s cap d clock =
      .ok (AnalysisGateway.entry AnalysisGateway.original (replay original debug resources.stateSlots)
        policy resources pattern s cap d clock) := by
  exact congrArg (select (fun p => AnalysisGateway.entry p.2 (replay p debug resources.stateSlots)
    policy resources pattern s cap d clock)) ((AnalysisFiles.load_iff x original).mpr ⟨ok,rfl⟩)

theorem source_error (x : Input) (debug : Bool) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) :
    check x debug policy resources pattern s cap d clock = .error () ↔ x ≠ pinned := by
  by_cases h : x = pinned
  · rw [accepted h]
    simp [h]
  · exact iff_of_true (congrArg (select (fun p => AnalysisGateway.entry p.2
      (replay p debug resources.stateSlots) policy resources pattern s cap d clock))
      (AnalysisFiles.refused h)) h

theorem rejection {x policy pattern err} (ok : x = pinned)
    (failed : checkedWhole policy pattern = .error err)
    (debug : Bool) (resources : Resources) (s : String) (cap d : Nat) (clock : ObservationSupply) :
    check x debug policy resources pattern s cap d clock =
      .ok (some (match err.reason.category with
        | .unsupported => Result.unsupported err "in_process_automata"
            ⟨.unsupported,none,"RR_UNSUPPORTED",some "regex",0,0,0,cap,d⟩
        | .syntax => Result.syntaxError err)) := by
  rw [accepted ok, AnalysisGateway.rejection failed]
  cases err.reason.category <;> rfl

theorem agrees {resources g cap d clock s r} (wf : NfaWF resources g) (debug : Bool)
    (ran : SliceBackend.backend SliceReplay.original debug g resources.stateSlots cap d clock s =
      some r) (b : Bool) (decided : r.stop = .decided b) :
    ∃ k, replay original debug resources.stateSlots g s = some (b,k) := by
  rw [SliceBackend.refines wf wf.stateSlots] at ran
  obtain ⟨_,_,_,_,sound⟩ := MatchReportValidation.checked_report wf wf.stateSlots ran
  obtain ⟨actual,k,done,meaning,_⟩ := SliceReplay.correct wf wf.stateSlots debug s
  have eq : actual = b := Bool.eq_iff_iff.mpr (meaning.trans (sound b decided).symm)
  subst actual
  exact ⟨k,done⟩

def kind : MatchReportValidation.Verdict → Kind
  | .yes => .yes
  | .no => .no
  | .unknown => .unknown
  | .unsupported => .unsupported

def convert (o : MatchReportValidation.PublicReport) : AnalysisDispatch.Output :=
  ⟨kind o.fields.verdict, o.fields.witness.map (fun w => ⟨w.value,w.relation,w.codepoints⟩),
    o.fields.id,o.fields.input,o.leftStates,o.visited,o.generated,o.cap,o.timeout⟩

theorem fields_eq (g : Nfa) (cap d : Nat) (s : String) (r : Report) :
    project g.states.length cap d s r = convert (MatchReportValidation.render g cap d s r) := by
  rcases r with ⟨stop,pos,polls,gen⟩
  cases stop with
  | timeout | stateLimit => rfl
  | decided b =>
    cases b
    · rfl
    · simp only [project, AnalysisGateway.original, AnalysisDispatch.render, AnalysisDispatch.fields,
        AnalysisDispatch.original, AnalysisReport.exact_witness]
      rfl

def Answers (v : Kind) (member fits : Prop) : Prop :=
  (v = .yes ↔ member ∧ fits) ∧ (v = .no ↔ ¬ member ∧ fits) ∧ (v = .unknown ↔ ¬ fits)

theorem classify (g : Nfa) (cap d : Nat) (s : String) (r : Report) {member fits : Prop}
    (yes : (MatchReportValidation.output s r.stop).verdict = .yes ↔ member ∧ fits)
    (no : (MatchReportValidation.output s r.stop).verdict = .no ↔ ¬ member ∧ fits)
    (unknown : (MatchReportValidation.output s r.stop).verdict = .unknown ↔ ¬ fits) :
    Answers (project g.states.length cap d s r).verdict member fits := by
  rw [fields_eq]
  change Answers (kind (MatchReportValidation.output s r.stop).verdict) member fits
  generalize (MatchReportValidation.output s r.stop).verdict = v at *
  cases v <;> simp only [Answers,kind,← yes,← no,← unknown] <;> simp

/-- Both the decoded HashSet backend and the decoded analysis loop produce
the same report. The unrestricted prefix path also determines its first stop. -/
theorem contract (cs ns a t : String) (ok : extract cs ns a t = pinned)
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
      SliceBackend.backend SliceReplay.original debug g resources.stateSlots cap d clock s = some r ∧
      AnalysisExecute.backend AnalysisPoll.original g resources.stateSlots cap d clock
        (sourceWord s) = some r ∧
      check (extract cs ns a t) debug policy resources pattern s cap d clock =
        .ok (some (.returned "in_process_automata" (project g.states.length cap d s r))) ∧
      Earliest cap d 0 (tests clock 0 {start} keys.tail) r.position.cursor
        (AnalysisExecute.reason r.stop) ∧
      MatchExactAdmission.Charges s.length r ∧
      r.position.seen.card ≤ s.length + 1 ∧ r.transitions ≤ s.length ∧
      (∀ b, r.stop = .decided b → ∃ k, replay original debug resources.stateSlots g s = some (b,k)) ∧
      (let o := project g.states.length cap d s r
       o = convert (MatchReportValidation.render g cap d s r) ∧
       readToken (wire AnalysisReport.original o.verdict) = some o.verdict ∧
       Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d clock)) := by
  have base : SliceBundle.extract cs ns = SliceBundle.pinned := congrArg Input.machine ok
  obtain ⟨g,start,keys,r,built,first,route,ran,_,charges,vis,gen,_,yes,no,unknown⟩ :=
    SlicePublic.contract cs ns base debug policy resources pattern s cap d clock out
      sameWord positiveWord repeatFits parsed room
  obtain ⟨graph,made,wf,_⟩ := RustParserSound.parsed_compilation policy pattern out
    resources sameWord positiveWord repeatFits parsed room
  have same := Option.some.inj (made.symm.trans built)
  subst graph
  have valid := agrees wf debug ran
  have exec := ran
  rw [SliceBackend.refines wf wf.stateSlots,MatchPolledLoop.backend_eq,
    ← AnalysisExecute.refines] at exec
  obtain ⟨init,began,sorted,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  have initial_eq := Option.some.inj (began.symm.trans first)
  subst init
  obtain ⟨states,computed,path,_⟩ :=
    checked_prefix_states (word := sourceWord s) wf wf.stateSlots sorted
  have states_eq := Option.some.inj (computed.symm.trans route)
  subst states
  refine ⟨g,start,keys,r,built,first,route,ran,exec,?_,AnalysisExecute.earliest first path exec,
    charges,vis,gen,valid,fields_eq _ _ _ _ _,AnalysisReport.wire_roundtrip _,
    classify _ _ _ _ _ yes no unknown⟩
  rw [accepted ok]
  exact congrArg Except.ok (AnalysisGateway.success parsed built exec valid)

end RegexRel.AnalysisContract
