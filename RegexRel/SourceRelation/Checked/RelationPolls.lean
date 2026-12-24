module

public import RegexRel.RelationEvidence.StopEvidence
public import RegexRel.RelationEvidence.Observations

/-! The relation FIFO can return its terminal report and evidence rows in
one traversal. Only nonempty heads and iterator steps produce clock reads. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open RustSearchMachine (Query)
open RustSearchDriver (Report)
open RustSearchExpand (ObservationSupply poll)
open RelationEvidence
open RelationEvidence.StopEvidence (Steps state)

set_option maxHeartbeats 3500000

variable {q : Query}

def recordRunFrom (i : Input q) (current : Cursor q) : Option (Report q × List Row) :=
  match _advanced : next i current with
  | none => none
  | some (.inl report) => some (report,[recordStep i current, terminal i report])
  | some (.inr later) =>
    (recordRunFrom i later).map fun (report, rows) => (report, recordStep i current :: rows)
termination_by current.rank
decreasing_by exact decreases i current later _advanced

def recordRun (i : Input q) : Option (Report q × List Row) :=
  if 0 < i.cap then (first i).bind (recordRunFrom i) else none

theorem record_run_from_exact (i : Input q) (cursor : Cursor q) (report : Report q)
    (rows : List Row) :
    recordRunFrom i cursor = some (report,rows) ↔ verify i rows cursor = some report := by
  rw [recordRunFrom]
  cases step : next i cursor with
  | none => cases rows <;> simp [verify,step]
  | some result =>
    cases result with
    | inl final =>
      cases rows with
      | nil => simp [verify]
      | cons row rest =>
        by_cases head : row = recordStep i cursor
        · subst row
          simp [verify,step,eq_comm,and_comm]
        · simp [verify,head,Ne.symm head]
    | inr later =>
      cases rows with
      | nil =>
        cases recordRunFrom i later with
        | none => simp [verify]
        | some pair => cases pair; simp [verify]
      | cons row rest =>
        by_cases head : row = recordStep i cursor
        · subst row
          simp only [verify,step,ite_true]
          rw [← record_run_from_exact i later report rest]
          cases recordRunFrom i later with
          | none => simp
          | some pair => cases pair; simp
        · simp [verify,head,Ne.symm head]
termination_by cursor.rank
decreasing_by exact decreases i cursor later step

theorem record_run_exact (i : Input q) (report : Report q) (rows : List Row) :
    recordRun i = some (report,rows) ↔ check i rows = some report := by
  unfold recordRun check
  by_cases positive : 0 < i.cap
  · rw [ite_eq_left positive,ite_eq_left positive]
    cases start : first i with
    | none => simp
    | some cursor => simpa only [Option.bind_some] using record_run_from_exact i cursor report rows
  · simp [positive]

private theorem step_poll_value (i : Input q) (cursor : Cursor q) :
    (Observed.pollOf (recordStep i cursor)).map Prod.snd = (recordStep i cursor).elapsed := by
  cases cursor with
  | head fuel before => cases h : before.store.queue.isEmpty <;> simp [Observed.pollOf,recordStep,snapshot,h]
  | edges fuel parent letters before => cases letters <;> simp [Observed.pollOf,recordStep,snapshot]

private theorem terminal_poll (i : Input q) (report : Report q) :
    Observed.pollOf (terminal i report) = none := by
  cases report.reason <;> rfl

private theorem path_poll_values {i : Input q} {src dst : Cursor q} {rows : List Row}
    (path : Steps i src rows dst) :
    (rows.filterMap Observed.pollOf).map Prod.snd = rows.filterMap Row.elapsed := by
  induction path with
  | nil => rfl
  | @cons a b z rest advanced tail ih =>
    simp only [List.filterMap_cons, ← step_poll_value i a]
    cases Observed.pollOf (recordStep i a) <;> simp [ih]

private theorem path_poll_bounds {i : Input q} {src dst : Cursor q} {rows : List Row}
    (path : Steps i src rows dst) :
    ∀ row ∈ rows, row.elapsed ≠ none → row.index < (state dst).observations := by
  induction path with
  | nil => simp
  | @cons a b z rest advanced tail ih =>
    intro row mem polled
    rcases List.mem_cons.mp mem with rfl | later
    · rcases (StopEvidence.progress advanced).1 with ⟨silent,_⟩ | ⟨_,_,inc⟩
      · exact (polled silent).elim
      · have bound : (state b).observations ≤ (state z).observations := by
          rw [tail.clocks.1]
          exact Nat.le_add_right _ _
        have idx : (recordStep i a).index = (state a).observations := by cases a <;> rfl
        omega
    · exact ih row later polled

theorem checked_polls {i : Input q} {rows : List Row} {report : Report q}
    (accepted : check i rows = some report) :
    (rows.filterMap Observed.pollOf).map Prod.snd = (List.range report.after.observations).map i.clock ∧
    (∀ row ∈ rows, row.elapsed ≠ none → row.index < report.after.observations) := by
  have positive := (check_sound accepted).1
  rw [check,ite_eq_left positive] at accepted
  obtain ⟨seed,start,verified⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨earlier,last,path,stop,rfl⟩ := StopEvidence.split_verify verified
  have initial := (StopEvidence.seed_state start).1
  obtain ⟨count,clock,_⟩ := path.clocks
  rw [initial,Nat.zero_add] at count
  rw [initial,← List.range_eq_range',← count] at clock
  have final : (state last).observations ≤ report.after.observations ∧
      ((recordStep i last).elapsed ≠ none → (recordStep i last).index < report.after.observations) := by
    cases StopEvidence.terminal_shape stop with
    | empty _ _ done => simp [state,recordStep,snapshot,done]
    | witness | head => simp [state,StopEvidence.popped,poll,recordStep,snapshot]
    | edge => simp [state,poll,recordStep,snapshot]
    | limit => simp [state,StopEvidence.refused,recordStep,snapshot]
  refine ⟨?_,?_⟩
  · rw [List.filterMap_append,List.map_append,path_poll_values path,clock]
    simp only [List.filterMap_cons, terminal_poll, List.filterMap_nil]
    cases StopEvidence.terminal_shape stop with
    | empty fuel s queue =>
      simp [state,recordStep,snapshot,queue,Observed.pollOf]
    | witness gas id s tail w fifo early | head gas id s tail fifo early =>
      simp [state,recordStep,snapshot,fifo,StopEvidence.popped,poll,List.range_succ,Observed.pollOf]
    | edge => simp [state,recordStep,snapshot,poll,List.range_succ,Observed.pollOf]
    | limit => simp [state,recordStep,snapshot,StopEvidence.refused,List.range_succ,Observed.pollOf]
  · intro row mem polled
    rcases List.mem_append.mp mem with prior | terminalRows
    · exact (path_poll_bounds path row prior polled).trans_le final.1
    · simp at terminalRows
      rcases terminalRows with rfl | rfl
      · exact final.2 polled
      · exact (polled rfl).elim

theorem check_change_clock {i : Input q} {rows : List Row} {report : Report q}
    (accepted : check i rows = some report) (clock : ObservationSupply)
    (agreement : ∀ k < report.after.observations, clock k = i.clock k) :
    check {i with clock} rows = some report := by
  apply (Observations.check_again accepted clock report).mpr
  refine ⟨?_,rfl⟩
  intro row mem ms elapsed
  have bound := (checked_polls accepted).2 row mem (by rw [elapsed]; simp)
  exact (agreement _ bound).trans (Observations.check_matches accepted row mem ms elapsed)

end RegexRel.SourceRelation.Checked.Relation42
