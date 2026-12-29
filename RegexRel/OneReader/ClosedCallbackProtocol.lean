import RegexRel.OneReader.ValueTraceRealize

/-! A callback protocol computes the library portion of an operation.
A request suspends that computation until the typed first-party call
supplies an answer. The same protocol drives the interpreter and checks
the ordered request list in a trace. -/
namespace RegexRel.OneReader.ClosedCallbacks
open ValueMemory (Memory CallRegistry CallbackRegistry CallbackRequest CallbackFit)
set_option maxRecDepth 12000

abbrev Invoke := String → List Val → Store → Option (Val × Store)

inductive Protocol where
  | refuse
  | returnValue (out : Val) (after : Store)
  | request (context : Nat) (name : String) (args : List Val) (before : Store)
      (resume : Val → Store → Protocol)

def Protocol.ofResult : Option (Val × Store) → Protocol
  | none => .refuse
  | some (out, after) => .returnValue out after

/-- The program fixes the name, packet and live caller state of each
request. Its continuation receives that request's answer. -/
def Protocol.run (invoke : Nat → Invoke) : Protocol → Option (Val × Store × List (CallbackRequest Store))
  | .refuse => none
  | .returnValue out after => some (out, after, [])
  | .request context name args before resume => do
      let (result, after) ← invoke context name args before
      let (out, final, requests) ← (resume result after).run invoke
      return (out, final, ⟨context, name, args, before, result, after⟩ :: requests)

def Protocol.answer (invoke : Nat → Invoke) (program : Protocol) : Option (Val × Store) :=
  (program.run invoke).map fun (out, after, _) => (out, after)

variable {State Ref : Type}

/-- A receipt carries the physical states at each ordered request.
Its shape alone confers no authority on the answers. -/
inductive Protocol.Receipt (m : Memory State Ref) :
    Protocol → List (CallbackRequest State) → Val → Store → Prop where
  | returned (out after) : Protocol.Receipt m (.returnValue out after) [] out after
  | requested {request : CallbackRequest State} {resume rest out final}
      (later : Protocol.Receipt m (resume request.result (m.view request.after)) rest out final) :
      Protocol.Receipt m
        (.request request.context request.name request.args (m.view request.before) resume)
        (request :: rest) out final

def viewRequest (m : Memory State Ref) (request : CallbackRequest State) : CallbackRequest Store :=
  ⟨request.context, request.name, request.args, m.view request.before,
   request.result, m.view request.after⟩

theorem Protocol.Receipt.run_with {m : Memory State Ref} {invoke : Nat → Invoke}
    {program requests out final} (receipt : Protocol.Receipt m program requests out final)
    (checked : ∀ q ∈ requests, invoke q.context q.name q.args (m.view q.before) =
      some (q.result, m.view q.after)) :
    program.run invoke = some (out, final, requests.map (viewRequest m)) := by
  induction receipt with
  | returned => rfl
  | @requested q resume rest out final later ih =>
    have actual := checked q (by simp)
    have remaining := ih (fun sub inside => checked sub (by simp [inside]))
    simp [Protocol.run, actual, remaining, viewRequest]

theorem Protocol.Receipt.run {m : Memory State Ref} {r : CallRegistry State}
    {program requests out final} (receipt : Protocol.Receipt m program requests out final)
    (checked : ∀ q ∈ requests, q.Exact m r) :
    program.run (fun id => (r.world id).call) = some (out, final, requests.map (viewRequest m)) :=
  receipt.run_with checked

theorem Protocol.Receipt.answer {m : Memory State Ref} {r : CallRegistry State}
    {program requests out final} (receipt : Protocol.Receipt m program requests out final)
    (checked : ∀ q ∈ requests, q.Exact m r) :
    program.answer (fun id => (r.world id).call) = some (out, final) := by
  simp [Protocol.answer, receipt.run checked]

/-- Independent trace witnesses induce the same ordered, projected callback
sequence once their child calls have been checked. -/
theorem Protocol.Receipt.deterministic {m : Memory State Ref} {r : CallRegistry State}
    {program first second out out' final final'}
    (a : Protocol.Receipt m program first out final)
    (b : Protocol.Receipt m program second out' final')
    (left : ∀ q ∈ first, q.Exact m r) (right : ∀ q ∈ second, q.Exact m r) :
    out = out' ∧ final = final' ∧ first.map (viewRequest m) = second.map (viewRequest m) := by
  have unique := Option.some.inj ((a.run left).symm.trans (b.run right))
  exact ⟨congrArg Prod.fst unique,congrArg (Prod.fst ∘ Prod.snd) unique,
    congrArg (Prod.snd ∘ Prod.snd) unique⟩

/-- A successful execution recovers the complete ordered list of requests,
including each request's input and output state. -/
theorem Protocol.run_receipt (invoke : Nat → Invoke) (program : Protocol)
    {out final requests}
    (ran : program.run invoke = some (out, final, requests)) :
    Protocol.Receipt ValueMemory.plain program requests out final ∧
      ∀ q ∈ requests, invoke q.context q.name q.args q.before = some (q.result, q.after) := by
  induction program generalizing out final requests with
  | refuse => simp [Protocol.run] at ran
  | returnValue result after =>
    simp [Protocol.run] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨.returned result after, by simp⟩
  | request context name args before resume ih =>
    cases answered : invoke context name args before with
    | none => simp [Protocol.run, answered] at ran
    | some pair =>
      obtain ⟨result, after⟩ := pair
      cases later : (resume result after).run invoke with
      | none => simp [Protocol.run, answered, later] at ran
      | some packet =>
        obtain ⟨result', final', rest⟩ := packet
        simp [Protocol.run, answered, later] at ran
        obtain ⟨rfl, rfl, rfl⟩ := ran
        obtain ⟨tail, valid⟩ := ih result after later
        refine ⟨Protocol.Receipt.requested (request := ⟨context, name, args, before, result, after⟩) tail, ?_⟩
        intro q inside
        rcases List.mem_cons.mp inside with rfl | restMember
        · exact answered
        · exact valid q restMember

theorem Protocol.run_replay {program : Protocol} {before after : Nat → Invoke} {out final requests}
    (ran : program.run before = some (out, final, requests))
    (agree : ∀ q ∈ requests, after q.context q.name q.args q.before = before q.context q.name q.args q.before) :
    program.run after = some (out, final, requests) := by
  have receipt := program.run_receipt before ran
  have replay := receipt.1.run_with (invoke := after) (fun q inside => by
    rw [show ValueMemory.plain.view q.before = q.before from rfl,
        show ValueMemory.plain.view q.after = q.after from rfl,
        agree q inside]
    exact receipt.2 q inside)
  have same : requests.map (viewRequest ValueMemory.plain) = requests := by
    clear ran agree receipt replay
    induction requests with
    | nil => rfl
    | cons q tail ih =>
      have one : viewRequest ValueMemory.plain q = q := by cases q; rfl
      simp [one, ih]
  rwa [same] at replay

/-- Fix the caller context and enforce the finite callback-name inventory at
every suspension, including those reached only after earlier answers. -/
def Protocol.scope (id : Nat) (allowed : String → Bool) : Protocol → Protocol
  | .refuse => .refuse
  | .returnValue out after => .returnValue out after
  | .request _ name args before resume =>
      if allowed name then
        .request id name args before (fun result after => (resume result after).scope id allowed)
      else .refuse

theorem Protocol.scope_requests {id : Nat} {allowed : String → Bool} {invoke : Nat → Invoke}
    {program : Protocol} {out : Val} {final : Store} {requests : List (CallbackRequest Store)}
    (ran : (program.scope id allowed).run invoke = some (out, final, requests)) :
    ∀ q ∈ requests, q.context = id ∧ allowed q.name = true := by
  induction program generalizing out final requests with
  | refuse => simp [scope, run] at ran
  | returnValue out' after =>
    simp [scope, run] at ran
    simp [ran.2.2]
  | request _ name args before resume ih =>
    by_cases enabled : allowed name = true
    · rw [scope, ite_eq_left enabled] at ran
      simp only [run, Bind.bind, Option.bind_eq_some_iff] at ran
      obtain ⟨⟨value, after⟩, _, ⟨⟨result, t, tail⟩, later, returned⟩⟩ := ran
      have shape : (⟨id, name, args, before, value, after⟩ : CallbackRequest Store) :: tail = requests :=
        congrArg (Prod.snd ∘ Prod.snd) (Option.some.inj returned)
      intro q inside
      rw [← shape] at inside
      rcases List.mem_cons.mp inside with rfl | restMember
      · exact ⟨rfl, enabled⟩
      · exact ih value after later q restMember
    · simp [scope, run, enabled] at ran

def protocolRegistry (m : Memory State Ref) (enabled : Nat → String → Bool)
    (program : Nat → String → List Val → Store → Protocol) : CallbackRegistry State where
  permitted := enabled
  trace id x name args requests out y :=
    Protocol.Receipt m (program id name args (m.view x)) requests out (m.view y)

/-- The E3 interpretation at a callback-bearing library terminal fixes
the operation's protocol and obtains answers from the child worlds. -/
def Interprets (worlds : Nat → World) (enabled : Nat → String → Bool)
    (program : Nat → String → List Val → Store → Protocol) : Prop :=
  ∀ id name args s, enabled id name = true →
    (worlds id).call name args s = (program id name args s).answer (fun q => (worlds q).call)

theorem protocolRegistry_fit {m : Memory State Ref} {r : CallRegistry State}
    {enabled : Nat → String → Bool} {program : Nat → String → List Val → Store → Protocol}
    (barrier : ∀ id name, enabled id name = true →
      r.firstParty id name = true ∧ r.externalAllowed id name = false)
    (noDirect : ∀ id name args s, enabled id name = true → r.select id name args s = none)
    (e3 : Interprets r.world enabled program) :
    CallbackFit m r (protocolRegistry m enabled program) where
  barrier := barrier
  noDirect := noDirect
  fit id name args x requests out y allowed receipt children := by
    rw [e3 id name args (m.view x) allowed]
    exact Protocol.Receipt.answer receipt children

theorem protocolRegistry_answered {r : CallRegistry Store}
    {enabled : Nat → String → Bool} {program : Nat → String → List Val → Store → Protocol}
    (e3 : Interprets r.world enabled program) {rank : Nat → Nat}
    {id name args s out t} (allowed : enabled id name = true)
    (called : (r.world id).call name args s = some (out, t))
    (children : ∀ q ∈ ((program id name args s).run (fun q => (r.world q).call)).toList.flatMap
        (fun (_, _, requests) => requests),
      (r.world q.context).call q.name q.args q.before = some (q.result, q.after) →
      r.firstParty q.context q.name = true ∧
        ∃ f, r.select q.context q.name q.args q.before = some f ∧ rank f.callee < rank id ∧
          f.invoke r.world = some (q.result, q.after)) :
    ∃ requests, (protocolRegistry ValueMemory.plain enabled program).trace id s name args requests out t ∧
      ∀ q ∈ requests, r.firstParty q.context q.name = true ∧
        ∃ f, r.select q.context q.name q.args q.before = some f ∧ rank f.callee < rank id ∧
          f.invoke r.world = some (q.result, q.after) := by
  rw [e3 id name args s allowed, Protocol.answer] at called
  cases reduced : (program id name args s).run (fun q => (r.world q).call) with
  | none => simp [reduced] at called
  | some result =>
    obtain ⟨out', t', requests⟩ := result
    simp [reduced] at called
    obtain ⟨rfl, rfl⟩ := called
    have valid := Protocol.run_receipt _ _ reduced
    refine ⟨requests, valid.1, fun q within => children q ?_ (valid.2 q within)⟩
    simpa [reduced] using within

end RegexRel.OneReader.ClosedCallbacks
