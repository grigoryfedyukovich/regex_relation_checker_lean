module

public import RegexRel.MatchEarlyExit
public import RegexRel.RustNfaMatch
public import RegexRel.MatchRelC2

@[expose] public section
namespace RegexRel.MatchRelA4

open RustNfaArena RustNfaStep

/-- The validator exits via the empty-subset branch even when that branch
is taken on the last symbol. A negative final test has a different origin. -/
inductive Exit where
  | emptied
  | tested (accepted : Bool)
  deriving DecidableEq

def Exit.bit : Exit → Bool
  | .emptied => false
  | .tested b => b

structure Observation where
  exit : Exit
  visits : Nat
  deriving DecidableEq

def Observation.erase (o : Observation) := (o.exit.bit, o.visits)

def Observation.tick (o : Observation) : Observation := { o with visits := o.visits + 1 }

/-- Uses the stored graph directly. There is no cap, time source, worker
report or reference verdict among the inputs. -/
def scan (g : Nfa) (slots : Nat) : List Scalar → List Nat → Option Observation
  | [], ids => (RustNfaSubset.accepting g ids).map fun b => ⟨.tested b, 0⟩
  | c :: cs, ids => do
    let next ← step g slots ids c
    if next.isEmpty then return ⟨.emptied, 1⟩
    else (scan g slots cs next).map Observation.tick

def validate (g : Nfa) (slots : Nat) (w : List Scalar) : Option Observation :=
  (startSubset g slots).bind (scan g slots w)

theorem erase_scan (g : Nfa) (slots : Nat) (w : List Scalar) (ids : List Nat) :
    (scan g slots w ids).map Observation.erase = MatchEarlyExit.walk g slots w ids := by
  induction w generalizing ids with
  | nil =>
    rw [scan, MatchEarlyExit.walk]
    cases RustNfaSubset.accepting g ids <;> rfl
  | cons c cs ih =>
    rw [scan, MatchEarlyExit.walk, MatchClosureStep.move_eq]
    cases step g slots ids c with
    | none => rfl
    | some next =>
      cases next with
      | nil => rfl
      | cons a rest =>
        simp only [Option.bind_eq_bind, Option.bind_some, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, ← ih]
        cases scan g slots cs (a :: rest) <;> rfl

/-- Exact stopping certificate. No empty successor was seen in the part of
the subject preceding the last observed move. At the terminal test every
successor was nonempty. This includes a visit count of zero. -/
def Reason (g : Nfa) (slots : Nat) (w : List Scalar) (ids : List Nat) (o : Observation) : Prop :=
  o.visits ≤ w.length ∧
  (∀ j, 0 < j → j < o.visits → runFrom g slots (w.take j) ids ≠ some []) ∧
  match o.exit with
  | .emptied => 0 < o.visits ∧ runFrom g slots (w.take o.visits) ids = some []
  | .tested b => o.visits = w.length ∧
      (0 < o.visits → runFrom g slots w ids ≠ some []) ∧
      (runFrom g slots w ids).bind (RustNfaSubset.accepting g) = some b

theorem scan_reason {g slots w ids o} (ran : scan g slots w ids = some o) :
    Reason g slots w ids o := by
  induction w generalizing ids o with
  | nil =>
    rw [scan] at ran
    obtain ⟨b, test, rfl⟩ := Option.map_eq_some_iff.mp ran
    simp [Reason, runFrom, test]
  | cons c cs ih =>
    rw [scan] at ran
    obtain ⟨next, moved, h⟩ := Option.bind_eq_some_iff.mp ran
    cases next with
    | nil =>
      change some (Observation.mk .emptied 1) = some o at h
      cases h
      simp [Reason, runFrom, moved]
    | cons a rest =>
      change (scan g slots cs (a :: rest)).map Observation.tick = some o at h
      obtain ⟨q, recursed, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨bound, earlier, final⟩ := ih recursed
      refine ⟨Nat.succ_le_succ bound, ?_, ?_⟩
      · intro j pos before
        cases j with
        | zero => omega
        | succ j =>
          simp only [List.take_succ_cons, runFrom, moved, Option.bind_some]
          cases j with
          | zero => simp [runFrom]
          | succ j => exact earlier _ (by omega) (Nat.lt_of_succ_lt_succ before)
      · cases last : q.exit with
        | emptied =>
          rw [last] at final
          simp [Observation.tick, last, runFrom, moved, final.2]
        | tested b =>
          rw [last] at final
          simp only [Observation.tick, last, List.length_cons, runFrom, moved, Option.bind_some]
          refine ⟨congrArg Nat.succ final.1, ?_, final.2.2⟩
          intro _
          by_cases short : cs = []
          · simp [short, runFrom]
          · exact final.2.1 (by rw [final.1]; exact List.length_pos_of_ne_nil short)

theorem validate_projection (g : Nfa) (slots : Nat) (w : List Scalar) :
    (validate g slots w).map Observation.erase = MatchEarlyExit.replay g slots w ∧
    (validate g slots w).map (fun o => o.exit.bit) = RustNfaStep.«matches» g slots w := by
  have eq : (validate g slots w).map Observation.erase = MatchEarlyExit.replay g slots w := by
    rw [validate, MatchEarlyExit.replay, MatchClosureStep.close_eq]
    unfold startSubset
    cases RustNfaSubset.closureSubset g slots [g.start] with
    | none => rfl
    | some ids => exact erase_scan g slots w ids
  refine ⟨eq, ?_⟩
  rw [← MatchEarlyExit.replay_answer, ← eq]
  cases validate g slots w <;> rfl

/-- The independent validator returns a unique answer and visit count for
every adequately provisioned stored graph. Its stopping reason is witnessed
by an unbounded fold of the original word, independently of the worker. -/
theorem validator_refines_model {r g slots} (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (w : List Scalar) :
    ∃! o : Observation, validate g slots w = some o ∧
      (o.exit.bit = true ↔ w ∈ (interpret g wf).toMathlib.accepts) ∧
      ∃ initial, startSubset g slots = some initial ∧ Reason g slots w initial o := by
  obtain ⟨init, started, _, _, _, all⟩ := MatchRelC2.graph_steps_refine wf slots room
  obtain ⟨_, b, _, _, _, _, matched, correct⟩ := all w
  have projection := (validate_projection g slots w).2.trans matched
  obtain ⟨o, ran, result⟩ := Option.map_eq_some_iff.mp projection
  have loop : scan g slots w init = some o := by simpa [validate, started] using ran
  exact ⟨o, ⟨ran, result.symm ▸ correct, init, started, scan_reason loop⟩,
    fun _ h => Option.some.inj (h.1.symm.trans ran)⟩

/-- A deciding worker processes every scalar. The independent validator can
return the same Boolean after strictly fewer transitions. -/
theorem worker_agrees {r g slots cap d clock w report answer}
    (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (ran : RustNfaMatch.run g slots cap d clock w = some report)
    (decided : report.stop = .decided answer) :
    ∃ o, validate g slots w = some o ∧ o.exit.bit = answer ∧
      o.visits ≤ report.transitions ∧ report.transitions = w.length ∧
      (o.visits < report.transitions → o.exit = .emptied ∧ answer = false) := by
  obtain ⟨o, ⟨valid, sem, init, _, bound, _, reason⟩, _⟩ :=
    validator_refines_model wf room w
  have semantics := ((RustNfaMatch.match_input_contract wf room ran).2.2.2.2.2 answer decided).1
  have agree : o.exit.bit = answer := by
    have bits := sem.trans semantics.symm
    cases e : o.exit.bit <;> cases answer <;> simp [e] at bits ⊢
  obtain ⟨initial, _, progress⟩ := Option.bind_eq_some_iff.mp ran
  have charges := (RustNfaMatch.trace_resource_contract
    ((RustNfaMatch.loop_trace ..).mp progress)).2.2.2.2
  rw [decided] at charges
  have full : report.transitions = w.length := by
    simpa only [RustNfaMatch.initial, Nat.zero_add] using charges.2.2.trans charges.1
  refine ⟨o, valid, agree, full.symm ▸ bound, full, ?_⟩
  intro early
  cases last : o.exit with
  | emptied => exact ⟨rfl, by rw [← agree, last]; rfl⟩
  | tested b =>
    rw [last] at reason
    exact False.elim ((Nat.ne_of_lt early) (reason.1.trans full.symm))

namespace Controls

open RustNfaStep.Controls (ascii snow)

/-- T03. Two states with a cycle, a duplicate epsilon edge, no labels
and an accepting start. Every nonempty word moves into the empty subset. -/
def cycle : Nfa := ⟨[⟨[1,1], []⟩, ⟨[0], []⟩], 0, 0⟩

theorem t03 :
    checkNfa ⟨2,3,16⟩ cycle = true ∧
    startSubset cycle 2 = some [0,1] ∧
    validate cycle 2 [] = some ⟨.tested true, 0⟩ ∧
    validate cycle 2 [ascii] = some ⟨.emptied, 1⟩ ∧
    validate cycle 2 [ascii, snow] = some ⟨.emptied, 1⟩ ∧
    (RustNfaMatch.run cycle 2 2 1 (fun _ => 0) [ascii, snow]).map
      (fun r => (r.stop, r.polls, r.transitions)) = some (.decided false, 2, 2) ∧
    (RustNfaMatch.run cycle 2 2 1 (fun i => i) [ascii, snow]).map
      (fun r => (r.stop, r.polls, r.transitions)) = some (.timeout, 2, 1) ∧
    validate RustNfaStep.Controls.graph 3 [] = some ⟨.tested false, 0⟩ ∧
    validate RustNfaStep.Controls.graph 3 [snow] = some ⟨.tested true, 1⟩ := by
  decide +kernel

end Controls
end RegexRel.MatchRelA4
