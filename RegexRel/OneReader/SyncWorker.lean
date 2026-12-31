import RegexRel.OneReader.ValueCallFrames
import RegexRel.OneReader.WorkerWorld

/-! Record the timed Match worker's clock reads and destructor calls in its
own frame. At return the worker passes the journal to the two-block default
backend method, and that method passes it to the Match core at slot 94. -/
namespace RegexRel.OneReader.SyncWorker

open ValueMemory

abbrev workerName := "nfa_match_input"
abbrev backendName := "<dyn RelationBackend as RelationBackend>::match_input"

inductive Event where
  | elapsed (sample : Nat)
  | drop (slot : Nat) (value : Val)

def Event.value : Event → Val
  | .elapsed sample => TimedWorker.elapsedEvent sample
  | .drop slot value => TimedWorker.dropEvent slot value

/-- The clock value is the actual response. The destructor arguments
contain the resolved place and its value before retirement. -/
def event (name : String) (args : List Val) (result : Val) : Option Event :=
  match name,args,result with
  | "Instant::elapsed",[.ref 4 []],.nat sample => some (.elapsed sample)
  | "@drop",[.ref slot [],value],.node "()" [] => some (.drop slot value)
  | _,_,_ => none

/-- The trace and cursor are private to the observer. Read them from the
pre-call store, since a library service may already maintain its own log. -/
def record (prior after : Store) (observed : Option Event) : Store :=
  fun i =>
    if i = 92 then
      match observed with
      | some e => .node "Trace" (TimedWorker.trace prior ++ [e.value])
      | none => prior 92
    else if i = 91 then
      match observed with
      | some (.elapsed _) => .nat (TimedWorker.reads prior + 1)
      | _ => prior 91
    else after i

/-- Test the requested address before consulting either old journal.
The eager two-update representation has the same value at every address.
Checking the address first avoids looking up both old journals at every
layer of a nested store. -/
theorem record_updates (prior after : Store) (observed : Option Event) :
    record prior after observed =
    let count := match observed with
      | some (.elapsed _) => .nat (TimedWorker.reads prior + 1)
      | _ => prior 91
    let trace := match observed with
      | some e => .node "Trace" (TimedWorker.trace prior ++ [e.value])
      | none => prior 92
    (after.set 91 count).set 92 trace
    := rfl

def instrumentWorld (name : String) (w : World) : World :=
  if name = workerName then
    {w with call := fun callee args prior => do
      let (result,after) ← w.call callee args prior
      return (result,record prior after (event callee args result))}
  else w

def startJournal (s : Store) : Store := (s.set 91 (.nat 0)).set 92 (.node "Trace" [])

def journal (s : Store) : Val :=
  .node "Timed" [.nat (TimedWorker.reads s),.node "Trace" (TimedWorker.trace s)]

private def publish (frameFinish : Store → Option (Val × Store)) (encode : Store → Val)
    (final : Store) : Option (Val × Store) :=
  (frameFinish final).map fun (result,caller) => (result,caller.set 94 (encode final))

def instrumentFrame (name : String) (f : Frame) : Frame :=
  if name = workerName then
    {f with initial := startJournal f.initial, finish := publish f.finish journal}
  else if name = backendName then
    {f with finish := publish f.finish (· 94)}
  else f

/-- A nested first-party callee returns the journal cells to the worker
as it received them. The worker does not lend either of these cells. -/
def protectCaller (caller : Store) (f : Frame) : Frame :=
  {f with finish := fun final =>
    (f.finish final).map fun (result,after) => (result,record caller after none)}

@[simp] theorem protectCaller_code (s : Store) (f : Frame) :
    (protectCaller s f).code = f.code := rfl

@[simp] theorem protectCaller_pc (s : Store) (f : Frame) :
    (protectCaller s f).pc = f.pc := rfl

@[simp] theorem protectCaller_fuel (s : Store) (f : Frame) :
    (protectCaller s f).fuel = f.fuel := rfl

@[simp] theorem protectCaller_callee (s : Store) (f : Frame) :
    (protectCaller s f).callee = f.callee := rfl

@[simp] theorem protectCaller_initial (s : Store) (f : Frame) :
    (protectCaller s f).initial = f.initial := rfl

theorem protectCaller_finish (s : Store) (f : Frame) (t : Store) :
    (protectCaller s f).finish t =
      (f.finish t).map (fun (v,u) => (v,record s u none)) := rfl

@[simp] theorem instrumentFrame_code (name : String) (f : Frame) :
    (instrumentFrame name f).code = f.code := by
  unfold instrumentFrame
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem instrumentFrame_pc (name : String) (f : Frame) :
    (instrumentFrame name f).pc = f.pc := by
  unfold instrumentFrame
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem instrumentFrame_fuel (name : String) (f : Frame) :
    (instrumentFrame name f).fuel = f.fuel := by
  unfold instrumentFrame
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem instrumentFrame_callee (name : String) (f : Frame) :
    (instrumentFrame name f).callee = f.callee := by
  unfold instrumentFrame
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem instrumentFrame_initial (f : Frame) :
    (instrumentFrame workerName f).initial = startJournal f.initial := rfl

@[simp] theorem instrumentFrame_backend_initial (f : Frame) :
    (instrumentFrame backendName f).initial = f.initial := rfl

theorem instrumentFrame_other {name : String} (f : Frame)
    (other : name ≠ workerName) (otherBackend : name ≠ backendName) :
    instrumentFrame name f = f := by simp [instrumentFrame,other,otherBackend]

theorem instrumentFrame_worker_finish_eq (f : Frame) (t : Store) :
    (instrumentFrame workerName f).finish t =
      (f.finish t).map (fun (v,u) => (v,u.set 94 (journal t))) := rfl

theorem instrumentFrame_backend_finish_eq (f : Frame) (t : Store) :
    (instrumentFrame backendName f).finish t =
      (f.finish t).map (fun (v,u) => (v,u.set 94 (t 94))) := rfl

theorem instrumentFrame_worker_finish {f : Frame} {t caller : Store} {result : Val}
    (returned : f.finish t = some (result,caller)) :
    (instrumentFrame workerName f).finish t = some (result,caller.set 94 (journal t)) := by
  rw [instrumentFrame_worker_finish_eq,returned,Option.map_some]

theorem instrumentFrame_backend_finish {f : Frame} {t caller : Store} {result : Val}
    (returned : f.finish t = some (result,caller)) :
    (instrumentFrame backendName f).finish t = some (result,caller.set 94 (t 94)) := by
  rw [instrumentFrame_backend_finish_eq,returned,Option.map_some]

@[simp] theorem instrumentWorld_tagNumber (name : String) (w : World) :
    (instrumentWorld name w).tagNumber = w.tagNumber := by
  unfold instrumentWorld
  split <;> rfl

@[simp] theorem instrumentWorld_const (name : String) (w : World) :
    (instrumentWorld name w).const = w.const := by
  unfold instrumentWorld
  split <;> rfl

theorem instrumentWorld_other {name : String} (w : World) (other : name ≠ workerName) :
    instrumentWorld name w = w := by simp [instrumentWorld,other]

theorem instrumentWorld_call (w : World) (name : String) (args : List Val) (s : Store) :
    (instrumentWorld workerName w).call name args s =
      (w.call name args s).map fun (result,after) => (result,record s after (event name args result)) := by
  cases h : w.call name args s with
  | none => simp [instrumentWorld,h,Bind.bind]
  | some p => cases p; simp [instrumentWorld,h,Bind.bind,pure]

@[simp] theorem initialize_other (s : Store) {i : Nat} (count : i ≠ 91) (log : i ≠ 92) :
    startJournal s i = s i := by simp [startJournal,Store.set,count,log]

@[simp] theorem record_other (s t : Store) (e : Option Event) {i : Nat}
    (count : i ≠ 91) (log : i ≠ 92) : record s t e i = t i := by
  simp [record,Store.set,count,log]

theorem protectCaller_other {s t u u' : Store} {f : Frame} {v v' : Val}
    (ordinary : f.finish t = some (v,u)) (returned : (protectCaller s f).finish t = some (v',u')) :
    v' = v ∧ (∀ i, i ≠ 91 → i ≠ 92 → u' i = u i) ∧ u' 91 = s 91 ∧ u' 92 = s 92 := by
  rw [protectCaller_finish,ordinary,Option.map_some] at returned
  cases returned
  exact ⟨rfl,fun _ count trace => record_other s u none count trace,
    by simp [record,Store.set],by simp [record,Store.set]⟩

end RegexRel.OneReader.SyncWorker
