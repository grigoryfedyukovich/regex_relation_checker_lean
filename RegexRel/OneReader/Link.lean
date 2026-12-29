import RegexRel.OneReader.MirRun

/-! Link separately verified MIR bodies through `World.call`. Calls to a
registered body execute that body with `OneReader.run`. The target table also
identifies external calls explicitly. -/
namespace RegexRel.OneReader

structure Invocation where
  name : String
  args : List Val
  caller : Store

abbrev Call := String → List Val → Store → Option (Val × Store)

/-- A procedure's code and frame interface. `enter` binds the arguments in a
callee store. `leave` extracts its return value and publishes caller-visible
writes. Fuel counts blocks of this body, with a separate budget for each call. -/
structure Procedure where
  code : List Code
  enter : Invocation → Store
  leave : Invocation → Store → Option (Val × Store)
  fuel : Invocation → Nat

inductive Target where
  | body (proc : Procedure)
  | external
  | unresolved

structure Program where
  target : String → Target
  external : World
  /-- A rank on invocations, including argument and store data. Recursive calls
  may enter the same body but must decrease this rank. -/
  rank : Invocation → Nat

def Program.route (p : Program) (caller : Invocation)
    (recurse : (callee : Invocation) → p.rank callee < p.rank caller → Option (Val × Store)) : World :=
  { p.external with call := fun name args s =>
      let callee : Invocation := ⟨name, args, s⟩
      match p.target name with
      | .body _ => if smaller : p.rank callee < p.rank caller then recurse callee smaller else none
      | .external => p.external.call name args s
      | .unresolved => none }

/-- The actual call implementation. The rank guard exposes the descent
obligation at each first-party call. -/
def Program.invoke (p : Program) (i : Invocation) : Option (Val × Store) :=
  match p.target i.name with
  | .body proc => do
    let world := p.route i fun callee _smaller => p.invoke callee
    let final ← run world proc.code (proc.fuel i) 0 (proc.enter i)
    proc.leave i final
  | .external => p.external.call i.name i.args i.caller
  | .unresolved => none
termination_by p.rank i
decreasing_by exact _smaller

def Program.world (p : Program) (i : Invocation) : World :=
  p.route i fun callee _ => p.invoke callee

theorem Program.invoke_body {p : Program} {i : Invocation} {proc : Procedure}
    (target : p.target i.name = .body proc) :
    p.invoke i = (run (p.world i) proc.code (proc.fuel i) 0 (proc.enter i)).bind (proc.leave i) := by
  rw [Program.invoke]
  simp only [target, Program.world]
  rfl

structure Contract where
  pre : Invocation → Prop
  post : Invocation → Val → Store → Prop

def Contract.meets (spec : Contract) (i : Invocation) (r : Option (Val × Store)) : Prop :=
  ∃ v s, r = some (v, s) ∧ spec.post i v s

/-- Hypotheses a body may use for its return-producing calls. The proof must
establish the callee's precondition and, for a local call, strict descent. -/
structure CallContracts (p : Program) (spec : Contract) (caller : Invocation) (call : Call) : Prop where
  internal (callee : Invocation) (proc : Procedure) :
    p.target callee.name = .body proc → p.rank callee < p.rank caller → spec.pre callee →
      spec.meets callee (call callee.name callee.args callee.caller)
  external (callee : Invocation) :
    p.target callee.name = .external → spec.pre callee →
      spec.meets callee (call callee.name callee.args callee.caller)

def ChecksBody (spec : Contract) (i : Invocation) (proc : Procedure)
    (w : World) : Prop :=
  ∃ final, run w proc.code (proc.fuel i) 0 (proc.enter i) = some final ∧
    spec.meets i (proc.leave i final)

/-- Body proofs work for an arbitrary call implementation satisfying the
available call contracts, with the same tag and constant interpretation. -/
def BodyProofs (p : Program) (spec : Contract) : Prop :=
  ∀ i proc, p.target i.name = .body proc → spec.pre i →
    ∀ call : Call, CallContracts p spec i call → ChecksBody spec i proc { p.external with call }

def ExternalProofs (p : Program) (spec : Contract) : Prop :=
  ∀ i, p.target i.name = .external → spec.pre i →
    spec.meets i (p.external.call i.name i.args i.caller)

/-- Discharge all first-party call assumptions simultaneously by well-founded
induction on invocation rank. The conclusion identifies the actual execution
and the result extracted from its final store. -/
theorem Program.link {p : Program} {spec : Contract}
    (bodies : BodyProofs p spec) (externals : ExternalProofs p spec)
    {i : Invocation} {proc : Procedure} (target : p.target i.name = .body proc) (pre : spec.pre i) :
    ChecksBody spec i proc (p.world i) := by
  suffices all : ∀ i proc, p.target i.name = .body proc → spec.pre i →
      ChecksBody spec i proc (p.world i) from all i proc target pre
  intro i
  induction i using (measure p.rank).wf.induction with
  | h i ih =>
    intro proc target pre
    have calls : CallContracts p spec i (p.world i).call := by
      constructor
      · intro callee body resolved smaller admissible
        obtain ⟨final, ran, result⟩ := ih callee smaller body resolved admissible
        have called : (p.world i).call callee.name callee.args callee.caller = p.invoke callee := by
          cases callee
          simp [Program.world, Program.route, resolved, smaller]
        rwa [called, p.invoke_body resolved, ran, Option.bind_some]
      · intro callee resolved admissible
        simpa [Program.world, Program.route, resolved] using externals callee resolved admissible
    exact bodies i proc target pre (p.world i).call calls

/-- A registered entry satisfies its public call contract in the linked world. -/
theorem Program.invoke_meets {p : Program} {spec : Contract}
    (bodies : BodyProofs p spec) (externals : ExternalProofs p spec)
    {i : Invocation} {proc : Procedure} (target : p.target i.name = .body proc) (pre : spec.pre i) :
    spec.meets i (p.invoke i) := by
  obtain ⟨final, ran, result⟩ := p.link bodies externals target pre
  rwa [p.invoke_body target, ran, Option.bind_some]

/-- Increasing block fuel preserves a successful run. -/
theorem run_add_fuel {w : World} {code : List Code} {fuel pc : Nat} {s final : Store}
    (ran : run w code fuel pc s = some final) (extra : Nat) :
    run w code (fuel + extra) pc s = some final := by
  induction fuel generalizing pc s with
  | zero => simp [run] at ran
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases atPc : code[pc]? with
    | none => simp [run, atPc] at ran
    | some c =>
      cases assignments : assignAll w s c.body with
      | none => simp [run, atPc, assignments] at ran
      | some t =>
        by_cases ret : c.last = .ret
        · simpa [run, atPc, assignments, ret] using ran
        · cases nextStep : c.last.next w t with
          | none => simp [run, atPc, assignments, ret, nextStep] at ran
          | some next =>
            simp [run, atPc, assignments, ret, nextStep] at ran ⊢
            exact ih ran

/-- A linked body's bounded execution also gives the interpreter's stable
`Returns` guarantee for every larger fuel budget. -/
theorem ChecksBody.returns {spec : Contract} {i : Invocation} {proc : Procedure} {w : World}
    (checked : ChecksBody spec i proc w) :
    Returns w proc.code 0 (proc.enter i) (fun final => spec.meets i (proc.leave i final)) := by
  obtain ⟨final, ran, post⟩ := checked
  exact ⟨proc.fuel i, final, post, run_add_fuel ran⟩

namespace LinkExample

private def countdownText : List (List String × String) :=
  [([], "switchInt(copy _1) -> [0: bb1, otherwise: bb2];"),
   (["_0 = const 7_usize;"], "return;"),
   ([], "_0 = countdown(const false) -> [return: bb3, unwind unreachable];"),
   ([], "return;")]

private def countdownCode : List Code :=
  [⟨[], .switch (.at ⟨1, []⟩) [(0, 1)] (some 2)⟩,
   ⟨[(⟨0, []⟩, .use (.nat 7))], .ret⟩,
   ⟨[], .call ⟨0, []⟩ "countdown" [.bool false] 3⟩,
   ⟨[], .ret⟩]

private def countdown (code : List Code) : Procedure where
  code := code
  enter i := i.caller.set 1 (i.args.headD (.bool false))
  leave i final := some (final 0, i.caller)
  fuel _ := 3

private def countdownProgram (code : List Code) : Program where
  target name := if name = "countdown" then .body (countdown code) else .unresolved
  external := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩
  rank i := match i.args with
    | [.bool true] => 1
    | _ => 0

private def countdownContract : Contract where
  pre i := ∃ b, i.args = [.bool b]
  post i v s := v = .nat 7 ∧ s = i.caller

private theorem countdownBodies : BodyProofs (countdownProgram countdownCode) countdownContract := by
  intro i proc target pre call calls
  rcases i with ⟨name, args, s⟩
  by_cases named : name = "countdown"
  · subst name
    have same : proc = countdown countdownCode := by
      simpa [countdownProgram] using target.symm
    subst proc
    obtain ⟨b, rfl⟩ := pre
    cases b with
    | false =>
      refine ⟨(s.set 1 (.bool false)).set 0 (.nat 7), ?_, ?_⟩
      · simp [countdown, countdownCode, run, assignAll, End.next, Arg.eval,
          Rhs.eval, load, store, locate, sub, put, truth, Store.set]
      · exact ⟨.nat 7, s, rfl, rfl, rfl⟩
    | true =>
      let frame := s.set 1 (.bool true)
      let callee : Invocation := ⟨"countdown", [.bool false], frame⟩
      obtain ⟨v, t, happens, value, returned⟩ := calls.internal callee (countdown countdownCode)
        rfl (by change 0 < 1; decide) ⟨false, rfl⟩
      change v = .nat 7 at value
      change t = frame at returned
      subst v t
      refine ⟨frame.set 0 (.nat 7), ?_, ?_⟩
      · change call "countdown" [.bool false] frame = some (.nat 7, frame) at happens
        simp [countdown, countdownCode, run, assignAll, End.next, Arg.eval,
          Rhs.eval, load, store, locate, sub, put, truth, Store.set, frame, happens]
      · exact ⟨.nat 7, s, rfl, rfl, rfl⟩
  · simp [countdownProgram, named] at target

private theorem countdownExternals : ExternalProofs (countdownProgram countdownCode) countdownContract := by
  intro i target _
  by_cases named : i.name = "countdown" <;> simp [countdownProgram, named] at target

/-- Both entries return seven and preserve the caller's store. The true entry
executes a recursive call at strictly smaller rank. -/
theorem countdownInvokes (b : Bool) (s : Store) :
    (countdownProgram countdownCode).invoke ⟨"countdown", [.bool b], s⟩ = some (.nat 7, s) := by
  obtain ⟨v, t, ran, value, caller⟩ :=
    Program.invoke_meets countdownBodies countdownExternals (i := ⟨"countdown", [.bool b], s⟩)
      (proc := countdown countdownCode) rfl ⟨b, rfl⟩
  change v = .nat 7 at value
  change t = s at caller
  simpa [value, caller] using ran

#guard decide (compile countdownText = some countdownCode)
#guard ((compile countdownText).bind fun code =>
  ((countdownProgram code).invoke ⟨"countdown", [.bool true], fun _ => .bool false⟩).map Prod.fst) ==
    some (.nat 7)

end LinkExample

end RegexRel.OneReader
