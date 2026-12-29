import RegexRel.OneReader.ValueRawRun

namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

structure BlockAccess where
  pc : Nat
  assignments : List Access
  terminal : Term
  terminalAccesses : List Access
  deriving Repr

/-- Audit successful numeric execution, retaining per-block order and the
raw terminal. Denied/stuck execution returns none, not a fictitious trace.
The ordinary interpreter semantics remain the single authority for each
value operation and for each service invocation. -/
def auditRun (locals : Nat → Option String) (w : World) (raw : List RawBlock) :
    Nat → Nat → Store → Option (Store × List BlockAccess)
  | 0,_,_ => none
  | fuel+1,pc,s => do
    let r ← raw[pc]?
    let g ← r.lower locals
    let (t,accesses) ← auditAssigns locals w r.assignments s
    if g.last = .ret then
      return (t,[⟨pc,accesses,r.last,[]⟩])
    else
      let ((next,u),terminalAccesses) ← auditNext locals w t r.last g.last
      let (v,rest) ← auditRun locals w raw fuel next u
      return (v,⟨pc,accesses,r.last,terminalAccesses⟩::rest)

/-- Successful complete lowering identifies each indexed block. -/
theorem mapM_get {A B : Type} (f : A → Option B) {xs : List A} {ys : List B}
    (compiled : xs.mapM f = some ys) (i : Nat) :
    xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys i with
  | nil =>
    have eq : ys = [] := by simpa using compiled.symm
    subst ys
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Bind.bind] at compiled
    cases hx : f x with
    | none => simp [hx] at compiled
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx,ht] at compiled
      | some tail =>
        have eq : ys = y::tail := by simpa [hx,ht] using compiled.symm
        subst ys
        cases i with
        | zero => simpa using hx
        | succ i => exact ih ht i

theorem auditRun_erased {locals w raw g}
    (compiled : raw.mapM (RawBlock.lower locals) = some g) (fuel pc : Nat) (s : Store) :
    (auditRun locals w raw fuel pc s).map Prod.fst = run w g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ f ih =>
    have component := mapM_get (RawBlock.lower locals) compiled pc
    rw [auditRun,run,← component]
    cases retrieved : raw[pc]? with
    | none => rfl
    | some r =>
      simp only [Option.bind_some,Bind.bind]
      cases lowered : r.lower locals with
      | none => simp [lowered]
      | some code =>
        simp only [lowered,Option.bind_some]
        have assignmentCompiled : r.assignments.mapM (lowerAssign locals) = some code.body := by
          unfold RawBlock.lower at lowered
          cases h : r.assignments.mapM (lowerAssign locals) with
          | none => simp [h] at lowered
          | some body =>
            cases k : r.last.core with
            | none => simp [h,k] at lowered
            | some last =>
              have eq : code = ⟨body,last⟩ := by simpa [h,k] using lowered.symm
              rw [eq]
        have projected := auditAssigns_erased (w:=w) assignmentCompiled s
        cases assigned : auditAssigns locals w r.assignments s with
        | none =>
          rw [assigned] at projected
          change none = assignAll w s code.body at projected
          rw [← projected]
          rfl
        | some pair =>
          rcases pair with ⟨t,events⟩
          rw [assigned] at projected
          change some t = assignAll w s code.body at projected
          rw [← projected]
          simp only [Option.bind_some]
          by_cases ret : code.last = .ret
          · simp [ret]
          · simp only [ret,↓reduceIte]
            have nextProjected := auditNext_erased locals w t r.last code.last
            cases next : auditNext locals w t r.last code.last with
            | none =>
              rw [next] at nextProjected
              change none = code.last.next w t at nextProjected
              rw [← nextProjected]
              rfl
            | some triple =>
              rcases triple with ⟨⟨dst,u⟩,endEvents⟩
              rw [next] at nextProjected
              change some (dst,u) = code.last.next w t at nextProjected
              rw [← nextProjected]
              simp only [Option.bind_some]
              have tail := ih dst u
              cases audited : auditRun locals w raw f dst u with
              | none => simpa [audited] using tail
              | some final =>
                rcases final with ⟨v,rest⟩
                simpa [audited] using tail

def auditText (locals : Nat → Option String) (w : World) (text : List (List String × String))
    (fuel pc : Nat) (s : Store) : Option (Store × List BlockAccess) := do
  let raw ← readRawProgram text
  let _ ← raw.mapM (RawBlock.lower locals)
  auditRun locals w raw fuel pc s

theorem auditText_erased (locals : Nat → Option String) (w : World) (text : List (List String × String))
    (fuel pc : Nat) (s : Store) :
    (auditText locals w text fuel pc s).map Prod.fst =
      (compileTyped locals text).bind (fun g => run w g fuel pc s) := by
  have same := readRawProgram_lower locals text
  rw [← same]
  unfold auditText
  cases read : readRawProgram text with
  | none => rfl
  | some raw =>
    simp only [Bind.bind,Option.bind_some]
    cases compiled : raw.mapM (RawBlock.lower locals) with
    | none => rfl
    | some g =>
      simp only [compiled,Option.bind_some]
      exact auditRun_erased compiled fuel pc s

/-- The released value semantics may be used with an audit without any
assumption that every raw move candidate is a physical ownership move. -/
theorem auditText_transfer {locals w text fuel pc s final}
    (returned : (compileTyped locals text).bind (fun g => run w g fuel pc s) = some final) :
    ∃ accesses, auditText locals w text fuel pc s = some (final,accesses) := by
  have eq := (auditText_erased locals w text fuel pc s).trans returned
  cases got : auditText locals w text fuel pc s with
  | none => simp [got] at eq
  | some result =>
    rcases result with ⟨out,accesses⟩
    have same : out = final := by simpa [got] using eq
    subst out
    exact ⟨accesses,rfl⟩

end RegexRel.OneReader.ValueMemory
