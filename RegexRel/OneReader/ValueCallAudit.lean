import RegexRel.OneReader.ValueCallFrames

/-! Reached call packets from the ordinary interpreter itself. Each record
contains the actual evaluated arguments, live pre-call store, returned
value and post-service store before caller destination/retirement.
These records are not postulated service answers. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure CallRecord where
  pc : Nat
  name : String
  args : List Val
  caller : Store
  result : Val
  returned : Store
  isDrop : Bool

def CallRecord.Exact (w : World) (c : CallRecord) : Prop :=
  w.call c.name c.args c.caller = some (c.result,c.returned)

def recordedNext (w : World) (pc : Nat) (s : Store) (last : End) :
    Option ((Nat × Store) × List CallRecord) :=
  match last with
  | .call dest name args next => do
    let vs ← args.mapM (·.eval w s)
    let (v,t) ← w.call name vs s
    let u ← store t dest v
    return ((next,u),[⟨pc,name,vs,s,v,t,false⟩])
  | .drop dest next => do
    let args ← dropArgs s dest
    let (v,t) ← w.call "@drop" args s
    let u ← finishDrop s dest next (v,t)
    return (u,[⟨pc,"@drop",args,s,v,t,true⟩])
  | _ => (last.next w s).map (·,[])

theorem recordedNext_erased (w : World) (pc : Nat) (s : Store) (last : End) :
    (recordedNext w pc s last).map Prod.fst = last.next w s := by
  cases last <;> try rfl
  case switch a arms other =>
    change (((End.switch a arms other).next w s).map (fun z => (z,([] : List CallRecord)))).map Prod.fst = _
    cases (End.switch a arms other).next w s <;> rfl
  case check want a n =>
    change (((End.check want a n).next w s).map (fun z => (z,([] : List CallRecord)))).map Prod.fst = _
    cases (End.check want a n).next w s <;> rfl
  case call d name args next =>
    simp only [recordedNext,End.next,Bind.bind]
    cases got : args.mapM (·.eval w s) with
    | none => rfl
    | some vs =>
      simp only [Option.bind_some]
      cases called : w.call name vs s with
      | none => simp [called]
      | some pair =>
        rcases pair with ⟨v,t⟩
        simp only [called,Option.bind_some]
        cases stored : store t d v <;> simp [stored]
  case drop d next =>
    simp only [recordedNext,End.next,Bind.bind]
    cases got : dropArgs s d with
    | none => rfl
    | some args =>
      simp only [Option.bind_some]
      cases called : w.call "@drop" args s with
      | none => simp [called]
      | some pair =>
        rcases pair with ⟨v,t⟩
        simp only [called,Option.bind_some]
        cases ended : finishDrop s d next (v,t) <;> simp [ended]

theorem recordedNext_exact {w pc s last u cs}
    (h : recordedNext w pc s last = some (u,cs)) :
    ∀ c ∈ cs, c.Exact w := by
  cases last
  case goto n =>
    change some ((n,s),[]) = some (u,cs) at h
    have eq := Option.some.inj h
    have empty : cs = [] := (Prod.mk.inj eq).2.symm
    simp [empty]
  case ret => contradiction
  case stop => contradiction
  case switch a arms other =>
    change ((End.switch a arms other).next w s).map (fun z => (z,([] : List CallRecord))) = some (u,cs) at h
    obtain ⟨q,_,eq⟩ := Option.map_eq_some_iff.mp h
    have empty : cs = [] := (Prod.mk.inj eq).2.symm
    simp [empty]
  case check want a n =>
    change ((End.check want a n).next w s).map (fun z => (z,([] : List CallRecord))) = some (u,cs) at h
    obtain ⟨q,_,eq⟩ := Option.map_eq_some_iff.mp h
    have empty : cs = [] := (Prod.mk.inj eq).2.symm
    simp [empty]
  case call d name args next =>
    simp only [recordedNext,Bind.bind] at h
    obtain ⟨vs,_,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,t⟩,called,stored⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp stored
    have same : cs = [⟨pc,name,vs,s,v,t,false⟩] := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
    subst cs
    intro c member
    simp only [List.mem_singleton] at member
    subst c
    exact called
  case drop d next =>
    simp only [recordedNext,Bind.bind] at h
    obtain ⟨args,_,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,t⟩,called,stored⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp stored
    have same : cs = [⟨pc,"@drop",args,s,v,t,true⟩] := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
    subst cs
    intro c member
    simp only [List.mem_singleton] at member
    subst c
    exact called

def runCalls (w : World) (g : List Code) : Nat → Nat → Store → Option (Store × List CallRecord)
  | 0,_,_ => none
  | fuel+1,pc,s => do
    let c ← g[pc]?
    let t ← assignAll w s c.body
    if c.last = .ret then some (t,[]) else
    let ((next,u),calls) ← recordedNext w pc t c.last
    let (out,rest) ← runCalls w g fuel next u
    return (out,calls++rest)

theorem runCalls_erased (w : World) (g : List Code) (fuel pc : Nat) (s : Store) :
    (runCalls w g fuel pc s).map Prod.fst = run w g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ f ih =>
    rw [runCalls,run]
    cases found : g[pc]? with
    | none => rfl
    | some code =>
      simp only [Bind.bind,Option.bind_some]
      cases assigned : assignAll w s code.body with
      | none => simp [assigned]
      | some t =>
        simp only [assigned,Option.bind_some]
        by_cases ret : code.last = .ret
        · simp [ret]
        · simp only [ret,↓reduceIte]
          have projected := recordedNext_erased w pc t code.last
          cases next : recordedNext w pc t code.last with
          | none =>
            rw [next] at projected
            change none = code.last.next w t at projected
            rw [← projected]
            rfl
          | some triple =>
            rcases triple with ⟨⟨dst,u⟩,calls⟩
            rw [next] at projected
            change some (dst,u) = code.last.next w t at projected
            rw [← projected]
            simp only [Option.bind_some]
            have tail := ih dst u
            cases returned : runCalls w g f dst u with
            | none => simpa [returned] using tail
            | some result =>
              rcases result with ⟨out,rest⟩
              simpa [returned] using tail

theorem runCalls_exact {w g fuel pc s out cs}
    (returned : runCalls w g fuel pc s = some (out,cs)) :
    ∀ c ∈ cs, c.Exact w := by
  induction fuel generalizing pc s out cs with
  | zero => contradiction
  | succ f ih =>
    simp only [runCalls,Bind.bind] at returned
    obtain ⟨code,_,tail⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨t,_,continued⟩ := Option.bind_eq_some_iff.mp tail
    by_cases ret : code.last = .ret
    · simp [ret] at continued
      have empty := continued.2
      intro c h
      rw [empty] at h
      exact (List.not_mem_nil h).elim
    · try simp only [ret,↓reduceIte] at continued
      obtain ⟨⟨⟨dst,u⟩,calls⟩,actual,rest⟩ := Option.bind_eq_some_iff.mp continued
      obtain ⟨⟨v,tr⟩,rec,eq⟩ := Option.bind_eq_some_iff.mp rest
      have same : cs = calls++tr := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
      subst cs
      intro c member
      rcases List.mem_append.mp member with h|h
      · exact recordedNext_exact actual c h
      · exact ih rec c h

theorem runCalls_exists {w g fuel pc s out}
    (returned : run w g fuel pc s = some out) :
    ∃ cs, runCalls w g fuel pc s = some (out,cs) ∧ ∀ c ∈ cs, c.Exact w := by
  have eq := (runCalls_erased w g fuel pc s).trans returned
  cases ran : runCalls w g fuel pc s with
  | none => simp [ran] at eq
  | some p =>
    rcases p with ⟨v,cs⟩
    have same : v = out := by simpa [ran] using eq
    subst v
    exact ⟨cs,rfl,runCalls_exact ran⟩

/-- At a selected first-party boundary, the returned packet itself
forces actual successful callee execution and a recursively auditable
list of calls inside it. No successful child result is a premise. -/
theorem CallRecord.selected_frame {State Ref : Type} {m : Memory State Ref}
    {registry : CallRegistry State} (fit : RegistryFit m registry) {id : Nat} {record : CallRecord} {frame : Frame}
    (actual : record.Exact (registry.world id))
    (selected : registry.select id record.name record.args record.caller = some frame) :
    ∃ out calls,
      runCalls (registry.world frame.callee) frame.code frame.fuel frame.pc frame.initial = some (out,calls) ∧
      frame.finish out = some (record.result,record.returned) ∧
      ∀ c ∈ calls, c.Exact (registry.world frame.callee) := by
  have projected := (fit.frame_call id record.name record.args record.caller frame selected).2
  have result : frame.invoke registry.world = some (record.result,record.returned) := projected.symm.trans actual
  unfold Frame.invoke at result
  obtain ⟨out,ran,finished⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨calls,trace,all⟩ := runCalls_exists ran
  exact ⟨out,calls,trace,finished,all⟩

end RegexRel.OneReader.ValueMemory
