module

public import RegexRel.SourceMatch.Trust.NfaServices
public import RegexRel.SourceMatch.Trust.Parser
public import RegexRel.SourceMatch.EpsilonCost

/-! Execution of epsilon_closure on the admitted library MIR. This projection
decodes the initializer, both visited writes, the two iterator switches, the
two duplicate tests, and the pop switch. The remaining operands and edges,
including closure#0 and both drop sites, must match their rendered bodies.
The primitive contracts cover immutable state views, IntoIterator, Vec
and slice operations, normal allocation, and the meaning of bool::then_some.
The slot limit and pop fuel are model guards. They are not new Rust tests. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Closure

open _root_.RegexRel.SourceMatch.Trust.Parser (branchPairs branchTarget uniqueLine literalBetween)
open Epsilon (Frame Site Fault Initial)
open RustNfaArena (Nfa NfaWF)
open Representatives (selectUnique)
open Artifact (rows)

abbrev Table := List (String × Nat)

structure Iterator where
  next : Table
  marked : Table
  write : Bool
  deriving DecidableEq, Repr

structure Program where
  fill : Bool
  seeds : Iterator
  pop : Table
  targets : Iterator
  deriving DecidableEq, Repr

def canonical : Program := ⟨false,
  ⟨[("0",9),("1",8),("otherwise",7)],[("0",11),("otherwise",5)],true⟩,
  [("1",15),("0",24),("otherwise",7)],
  ⟨[("0",13),("1",20),("otherwise",7)],[("0",22),("otherwise",18)],true⟩⟩

def bit (lines : List String) (lhs rhs : String) : Option Bool := do
  let start := "        " ++ lhs
  let literal ← literalBetween (← uniqueLine lines start) start rhs
  match literal with
  | "true" => some true
  | "false" => some false
  | _ => none

def initialPrefix := "_3 = std::vec::from_elem::<bool>(const "
def initialSuffix := ", move _4) -> [return: bb2, unwind unreachable];"
def seedPrefix := "(*_16) = const "
def targetPrefix := "(*_37) = const "

def switchText (id : Nat) (targets : Table) :=
  "switchInt(move _" ++ toString id ++ ") -> [" ++
    String.intercalate ", " (targets.map fun (label,k) => label ++ ": bb" ++ toString k) ++ "];"

/-- Re-emit the variable positions. All other statements and terminators
remain fixed, including the ID used for the read, write and push. -/
def render (p : Program) : String :=
  let body := NfaPin.body1
  let code := body.code.mapIdx fun i b =>
    match i with
    | 1 => {b with exit := .call (initialPrefix ++ toString p.fill ++ ", move _4)") 2}
    | 12 => {b with locals := (seedPrefix ++ toString p.seeds.write ++ ";") :: b.locals.tail}
    | 23 => {b with locals := (targetPrefix ++ toString p.targets.write ++ ";") :: b.locals.tail}
    | _ => b
  body.signature ++ "\n" ++ body.declarations ++ String.intercalate "\n"
    (code.mapIdx fun i b =>
      let term := match i with
        | 6 => switchText 11 p.seeds.next
        | 10 => switchText 13 p.seeds.marked
        | 14 => switchText 22 p.pop
        | 19 => switchText 31 p.targets.next
        | 21 => switchText 33 p.targets.marked
        | _ => b.exit.render
      "    bb" ++ toString i ++ ": {\n" ++
        String.join ((b.locals ++ [term]).map fun s => "        " ++ s ++ "\n") ++ "    }\n") ++ "}\n"

def readProgram (code : String) : Option Program := do
  let lines := rows code
  let fill ← bit lines initialPrefix initialSuffix
  let seeds : Iterator := ⟨← branchPairs lines 11, ← branchPairs lines 13, ← bit lines seedPrefix ";"⟩
  let targets : Iterator := ⟨← branchPairs lines 31, ← branchPairs lines 33, ← bit lines targetPrefix ";"⟩
  let p : Program := ⟨fill,seeds,← branchPairs lines 22,targets⟩
  guard (render p == code)
  return p

def candidate (mir : String) : Option Program := do
  let source := rows mir
  let code ← selectUnique source NfaPin.body1.signature
  guard (selectUnique source NfaPin.body2.signature == some NfaPin.body2.render)
  readProgram code

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical then some p else none

theorem read_roundtrip {code : String} {p : Program} (parsed : readProgram code = some p) :
    render p = code := by
  unfold readProgram at parsed
  simp only [bind, Option.bind_eq_some_iff, pure] at parsed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,check,eq⟩ := parsed
  cases eq
  simpa [guard] using check

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    p = canonical ∧
      selectUnique (rows mir) NfaPin.body1.signature = some (render p) ∧
      selectUnique (rows mir) NfaPin.body2.signature = some NfaPin.body2.render := by
  obtain ⟨q,cand,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · rename_i allowed
    cases eq
    obtain ⟨code,read,rest⟩ := Option.bind_eq_some_iff.mp cand
    obtain ⟨_,cb,body⟩ := Option.bind_eq_some_iff.mp rest
    rw [read_roundtrip body]
    exact ⟨allowed,read,by simpa [guard] using cb⟩
  · contradiction

/-! The executable trace accumulates raw block numbers and the first fault.
It does not consult Epsilon.visit, Epsilon.scan, Epsilon.drain or Epsilon.call.
A rejected control target is distinguished from a storage fault. -/
inductive Path (α : Type) where
  | done (trace : List Nat) (value : α)
  | fault (trace : List Nat) (atBlock : Nat) (cause : Fault)
  | unsupported

def Path.result : Path α → Option α
  | .done _ x => some x
  | _ => none

def Path.trace : Path α → List Nat
  | .done tr _ | .fault tr .. => tr
  | .unsupported => []

def Path.prepend (left : List Nat) : Path α → Path α
  | .done tr x => .done (left ++ tr) x
  | .fault tr k e => .fault (left ++ tr) k e
  | .unsupported => .unsupported

def Path.continueWith (r : Path α) (f : α → Path β) : Path β :=
  match r with
  | .done tr x => (f x).prepend tr
  | .fault tr k e => .fault tr k e
  | .unsupported => .unsupported

def erase : Epsilon.Run pc exit α → Path α
  | .ok s x => .done s.entered x
  | .stop k s e => .fault s.entered k e

theorem erase_prepend (s : Epsilon.Segment pc mid) (r : Epsilon.Run mid exit α) :
    erase (r.prepend s) = (erase r).prepend s.entered := by cases r <;> rfl

theorem erase_bind (r : Epsilon.Run pc mid α) (f : α → Epsilon.Run mid exit β) :
    erase (r.andThen f) = (erase r).continueWith (fun x => erase (f x)) := by
  cases r with
  | stop => rfl
  | ok s x => exact erase_prepend s (f x)

theorem erase_result (r : Epsilon.Run pc exit α) : (erase r).result = r.result := by
  cases r <;> rfl

theorem erase_trace (r : Epsilon.Run pc exit α) : (erase r).trace = r.trace := by
  cases r <;> rfl

def programAt (p : Program) : Site → Iterator
  | .seed => p.seeds
  | .target => p.targets

def visit (p : Program) (site : Site) (slots id : Nat) (w : Frame) : Path Frame :=
  let it := programAt p site
  let index := site.index
  let next := site.next
  let probe := next + 1
  let check := site.push - 2
  if branchTarget it.next "1" = some index then
    match w.flags[id]? with
    | none => .fault [probe,index] index (.bitmap id)
    | some seen =>
      let branch := branchTarget it.marked (if seen then "otherwise" else "0")
      if branch = some next then .done [probe,index,check,next] w
      else if branch = some (check + 1) then
        let written := w.flags.setIfInBounds id it.write
        let past := [probe,index,check,check+1,site.push]
        if w.pending.size < slots then
          .done (past ++ [next]) ⟨written,w.pending.push id⟩
        else .fault past site.push (.stack w.pending.size)
      else .unsupported
  else .unsupported

def scan (p : Program) (site : Site) (slots : Nat) : List Nat → Frame → Path Frame
  | [],w =>
    match site, branchTarget (programAt p site).next "0" with
    | .seed,some 9 => .done [6,9,13] w
    | .target,some 13 => .done [19,13] w
    | _,_ => .unsupported
  | id :: rest,w => (visit p site slots id w).continueWith (scan p site slots rest)

def popEnd (p : Program) (w : Frame) : Path Frame :=
  if branchTarget p.pop "0" = some 24 then .done [14,24] w else .unsupported

def drain (p : Program) (g : Nfa) (slots : Nat) : Nat → Frame → Path Frame
  | 0,w =>
    if w.pending.size = 0 then popEnd p w else .fault [] 13 .popBudget
  | fuel+1,w =>
    match MatchRelA4ClosureStorage.arrayPop w.pending with
    | none => popEnd p w
    | some (id,rest) =>
      if branchTarget p.pop "1" = some 15 then
        match g.states.toArray[id]? with
        | none => .fault [14,15] 15 (.row id)
        | some row =>
          let inner := scan p .target slots row.epsilon ⟨w.flags,rest⟩
          (inner.continueWith (drain p g slots fuel)).prepend [14,15,16,17,18]
      else .unsupported

def finish (w : Frame) : Path (List Nat) :=
  let output := (w.flags.toList.zipIdx 0).filterMap fun pair =>
    if pair.1 then some pair.2 else none
  .done [25,26,27,28,29] output

def execute (p : Program) (g : Nfa) (slots : Nat) (initial : Initial) : Path (List Nat) :=
  let n := g.states.toArray.size
  let fresh : Frame := ⟨Array.replicate n p.fill,#[]⟩
  let seeded := scan p .seed slots initial.iter fresh
  ((seeded.continueWith (drain p g slots n)).continueWith finish).prepend [1,2,3,4,5]

def run (p : Program) (g : Nfa) (slots : Nat) (initial : Initial) : Option (List Nat) :=
  (execute p g slots initial).result

theorem visit_exact (site : Site) (slots id : Nat) (w : Frame) :
    visit canonical site slots id w = erase (Epsilon.visit site slots id w) := by
  cases site <;> cases read : w.flags[id]? with
  | none => simp only [visit, Epsilon.visit,read] ; rfl
  | some b =>
    cases b <;> by_cases room : w.pending.size < slots <;>
      simp only [visit,Epsilon.visit,read,room,↓reduceIte] <;> rfl

theorem scan_exact (site : Site) (slots : Nat) (ids : List Nat) (w : Frame) :
    scan canonical site slots ids w = erase (Epsilon.scan site slots ids w) := by
  induction ids generalizing w with
  | nil => cases site <;> rfl
  | cons id rest ih =>
    rw [scan,Epsilon.scan,visit_exact,erase_bind]
    exact congrArg (Path.continueWith _) (funext ih)

theorem drain_exact (g : Nfa) (slots fuel : Nat) (w : Frame) :
    drain canonical g slots fuel w = erase (Epsilon.drain g slots fuel w) := by
  induction fuel generalizing w with
  | zero =>
    rw [drain,Epsilon.drain]
    split <;> rfl
  | succ fuel ih =>
    rw [drain,Epsilon.drain]
    cases MatchRelA4ClosureStorage.arrayPop w.pending with
    | none => rfl
    | some pair =>
      obtain ⟨id,rest⟩ := pair
      have route : branchTarget canonical.pop "1" = some 15 := rfl
      simp only [route, ↓reduceIte]
      cases g.states.toArray[id]? with
      | none => rfl
      | some row =>
        dsimp only
        erw [erase_prepend,erase_bind,scan_exact,funext ih]
        rfl

theorem finish_exact (w : Frame) : finish w = erase (Epsilon.finish w) := rfl

theorem execute_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (g : Nfa) (slots : Nat) (initial : Initial) :
    execute p g slots initial = erase (Epsilon.call g slots initial) := by
  obtain rfl := (decode_exact ok).1
  unfold execute Epsilon.call Epsilon.execute
  dsimp only
  erw [erase_prepend,erase_bind,erase_bind,scan_exact]
  have drainRule := funext (drain_exact g slots g.states.toArray.size)
  erw [drainRule,funext finish_exact]
  rfl

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (g : Nfa) (slots : Nat) (initial : Initial) :
    run p g slots initial = RustNfaSubset.closureSubset g slots initial.iter := by
  rw [run,execute_exact ok,erase_result]
  exact Epsilon.execute_eq g slots initial.iter

/-- Every returned path agrees with the epsilon reachability interpretation.
In particular the number of pushes and nonempty pops equals the number of
distinct reachable states even for duplicates and cycles. -/
theorem reach_and_cost {mir : String} {p : Program} (ok : decode mir = some p)
    {rs : RustNfaArena.Resources} {g : Nfa} (wf : NfaWF rs g)
    {slots : Nat} (room : g.states.length ≤ slots) (initial : Initial)
    (valid : ∀ id ∈ initial.iter, id < g.states.length) :
    ∃ ids tr, execute p g slots initial = .done tr ids ∧
      Epsilon.walk 1 0 tr = some 29 ∧ 7 ∉ tr ∧
      Epsilon.Accounting g.states.length ids tr ∧ RustNfaSubset.Canonical g.states.length ids ∧
      ids.Nodup ∧ (∀ id, id ∈ ids ↔ RustNfaClosure.Reach g initial.iter id) ∧
      ∀ q : Fin g.states.length, q.val ∈ ids ↔
        q ∈ (RustNfaArena.interpret g wf).toMathlib.εClosure {z | z.val ∈ initial.iter} := by
  obtain ⟨ids,ran,path,live,_,count,order,unique,reach,semantic⟩ :=
    Epsilon.closure_checked wf room initial valid
  refine ⟨ids, (Epsilon.call g slots initial).trace, ?_, path,live,count,order,unique,reach,semantic⟩
  rw [execute_exact ok]
  cases h : Epsilon.call g slots initial with
  | stop => simp [h,Epsilon.Run.result] at ran
  | ok s x =>
    have same : x = ids := Option.some.inj (by simpa [h,Epsilon.Run.result] using ran)
    subst x
    rfl

def start {mir : String} (cert : NfaServices.Certificate mir) (p : Program)
    (g : Nfa) (slots : Nat) :=
  cert.start.program.run (fun graph cap seed => run p graph cap (.singleton seed)) g slots

def calls (p : Program) : AdvanceCalls where
  contains := NfaServices.intervalLookup Representatives.canonical.lookup
  close := fun g slots seeds => run p g slots (.owned seeds.toArray)

def step {mir : String} (cert : NfaServices.Certificate mir) (p : Program)
    (g : Nfa) (slots : Nat) (ids : List Nat) (letter : Scalar) :=
  checkedAdvance cert.advance (calls p) g slots ids letter

theorem start_exact {mir : String} (cert : NfaServices.Certificate mir) {p : Program}
    (ok : decode mir = some p) (g : Nfa) (slots : Nat) :
    start cert p g slots = RustNfaStep.startSubset g slots := by
  rw [start,certified_start_primitive,run_exact ok]
  rfl

theorem calls_exact {mir : String} (cert : NfaServices.Certificate mir) {p : Program}
    (ok : decode mir = some p) : (calls p).Agree := by
  refine ⟨(NfaServices.calls_exact cert).contains, ?_⟩
  intro g slots seeds
  change run p g slots (.owned seeds.toArray) = _
  rw [run_exact ok]
  simp [Initial.iter]

theorem step_exact {mir : String} (cert : NfaServices.Certificate mir) {p : Program}
    (ok : decode mir = some p) (g : Nfa) (slots : Nat) (ids : List Nat) (letter : Scalar) :
    step cert p g slots ids letter = RustNfaStep.step g slots ids letter :=
  checked_advance_eq cert.advance (calls p) (calls_exact cert ok) g slots ids letter


/-! Exact trace size. Charge one unit for each occurrence of an epsilon
edge leaving a reachable state. A repeated target in a row still causes a
lookup. A state seen through several paths contributes its row only once.
The trace counts block entries of epsilon_closure itself. It excludes
closure#0 and calls inside library primitives. -/

def degree (g : Nfa) (id : Nat) : Nat :=
  match g.states[id]? with
  | none => 0
  | some row => row.epsilon.length

def edgesFrom (g : Nfa) (ids : List Nat) : Nat := (ids.map (degree g)).sum

def queued (g : Nfa) (w : Frame) : Nat := edgesFrom g w.pending.toList
def discovered (g : Nfa) (w : Frame) : Nat := edgesFrom g (Epsilon.enumerate 0 w.flags.toList)

theorem edges_set (g : Nfa) (bits : List Bool) (offset id : Nat)
    (read : bits[id]? = some false) :
    edgesFrom g (Epsilon.enumerate offset (bits.set id true)) =
      edgesFrom g (Epsilon.enumerate offset bits) + degree g (offset + id) := by
  simp only [Epsilon.enumerate_eq]
  induction bits generalizing offset id with
  | nil => contradiction
  | cons bit bits ih =>
    cases id with
    | zero =>
      have eq : bit = false := Option.some.inj read
      subst bit
      simp [MatchRelA4Closure.collect,edgesFrom,Nat.add_comm]
    | succ i =>
      specialize ih (offset+1) i read
      simp only [List.set_cons_succ,MatchRelA4Closure.collect]
      have add : offset + Nat.succ i = offset + 1 + i := by omega
      rw [add]
      split
      · simp only [edgesFrom,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]; omega
      · exact ih

/-- Every successful push adds the same future edge count to the visited
bitmap and the stack. A skipped duplicate changes neither count. -/
theorem visit_weight (g : Nfa) (s : Site) {w v : Frame} {id slots : Nat}
    (ok : (Epsilon.visit s slots id w).result = some v) :
    queued g v + discovered g w = queued g w + discovered g v := by
  cases read : w.flags[id]? with
  | none => simp [Epsilon.visit,read,Epsilon.Run.result] at ok
  | some seen =>
    cases seen with
    | true =>
      simp [Epsilon.visit,read,Epsilon.Run.result] at ok
      subst v
      rfl
    | false =>
      by_cases room : w.pending.size < slots
      · simp [Epsilon.visit,read,room,Epsilon.Run.result] at ok
        subst v
        have change := edges_set g w.flags.toList 0 id (by simpa using read)
        simp only [discovered, Array.toList_setIfInBounds, change, Nat.zero_add]
        simp [queued, edgesFrom]
        omega
      · simp [Epsilon.visit,read,room,Epsilon.Run.result] at ok

theorem visit_size (s : Site) {w v : Frame} {id slots : Nat}
    (ok : (Epsilon.visit s slots id w).result = some v) :
    let tr := (Epsilon.visit s slots id w).trace
    tr.length = 4 + 2 * Epsilon.pushes tr ∧ tr.count 20 = (if s = .target then 1 else 0) := by
  cases read : w.flags[id]? with
  | none => simp [Epsilon.visit,read,Epsilon.Run.result] at ok
  | some seen =>
    cases seen <;> by_cases room : w.pending.size < slots <;>
      cases s <;> simp [Epsilon.visit,read,room,Epsilon.Run.result,Epsilon.Run.trace,
        Epsilon.present,Epsilon.repeatLoop,Epsilon.mark,Epsilon.duplicate,
        Epsilon.Segment.chain,Epsilon.pushes] at ok ⊢

def ScanCost (g : Nfa) (s : Site) (n : Nat) (w v : Frame) (tr : List Nat) : Prop :=
  queued g v + discovered g w = queued g w + discovered g v ∧
  tr.length = (if s = .target then 2 else 3) + 4*n + 2*Epsilon.pushes tr ∧
  tr.count 20 = (if s = .target then n else 0)

theorem scan_cost (g : Nfa) (s : Site) {w v : Frame} {slots : Nat} {ids : List Nat}
    (ok : (Epsilon.scan s slots ids w).result = some v) :
    ScanCost g s ids.length w v (Epsilon.scan s slots ids w).trace := by
  induction ids generalizing w with
  | nil =>
    have eq : w = v := Option.some.inj ok
    subst v
    cases s <;> exact ⟨rfl,rfl,rfl⟩
  | cons id ids ih =>
    rw [Epsilon.scan] at ok ⊢
    obtain ⟨x,head,tail,trace⟩ := Epsilon.Run.split_success ok
    have work := visit_weight g s head
    obtain ⟨size,tests⟩ := visit_size s head
    obtain ⟨weight,len,probes⟩ := ih tail
    rw [trace]
    simp only [ScanCost,List.length_append,List.length_cons,List.count_append,
      Epsilon.pushes_append,size,tests,len,probes]
    split <;> omega

def DrainCost (g : Nfa) (w v : Frame) (tr : List Nat) : Prop :=
  tr.count 20 + discovered g w = queued g w + discovered g v ∧
  tr.length = 2 + 7 * tr.count 15 + 4 * tr.count 20 + 2 * Epsilon.pushes tr

theorem pop_weight (g : Nfa) {a rest : Array Nat} {id : Nat}
    (pop : MatchRelA4ClosureStorage.arrayPop a = some (id,rest)) :
    edgesFrom g a.toList = edgesFrom g rest.toList + degree g id := by
  have last : a.back? = some id := by
    simpa [MatchRelA4ClosureStorage.arrayPop] using congrArg (Option.map Prod.fst) pop
  obtain ⟨base,rfl⟩ := Array.back?_eq_some_iff.mp last
  simp [MatchRelA4ClosureStorage.arrayPop] at pop
  simp [← pop,edgesFrom]

theorem drain_cost {g : Nfa} {w v : Frame} {slots fuel : Nat}
    (ok : (Epsilon.drain g slots fuel w).result = some v) :
    DrainCost g w v (Epsilon.drain g slots fuel w).trace := by
  induction fuel generalizing w with
  | zero =>
    by_cases empty : w.pending.size = 0
    · simp [Epsilon.drain,empty,Epsilon.Run.result] at ok
      subst v
      have zero : w.pending.toList = [] := List.length_eq_zero_iff.mp (by simpa using empty)
      simp [DrainCost,Epsilon.drain,empty,Epsilon.Run.trace,Epsilon.pushes,queued,zero,edgesFrom]
    · simp [Epsilon.drain,empty,Epsilon.Run.result] at ok
  | succ fuel ih =>
    rw [Epsilon.drain] at ok ⊢
    cases pop : MatchRelA4ClosureStorage.arrayPop w.pending with
    | none =>
      rw [pop] at ok
      have eq : w = v := Option.some.inj ok
      subst v
      have zero : w.pending.toList = [] :=
        List.length_eq_zero_iff.mp (by simpa using Epsilon.pop_empty pop)
      simp [DrainCost,Epsilon.Run.trace,Epsilon.pushes,queued,zero,edgesFrom]
    | some pair =>
      obtain ⟨id,rest⟩ := pair
      rw [pop] at ok
      dsimp only at ok ⊢
      cases rowRead : g.states.toArray[id]? with
      | none => rw [rowRead] at ok; contradiction
      | some row =>
        rw [rowRead] at ok
        dsimp only at ok ⊢
        erw [Epsilon.Run.prepend_result] at ok
        obtain ⟨after,scanned,ran,path⟩ := Epsilon.Run.split_success ok
        obtain ⟨weight,size,lookups⟩ := scan_cost g .target scanned
        have noPop := (Epsilon.scan_balance .target scanned).2.2.1
        obtain ⟨edges,tail⟩ := ih ran
        have removed := pop_weight g pop
        have degreeAt : degree g id = row.epsilon.length := by
          simp [degree,show g.states[id]? = some row by simpa using rowRead]
        simp only [degreeAt] at removed
        change queued g after + discovered g w =
          edgesFrom g rest.toList + discovered g after at weight
        change queued g w = _ at removed
        erw [Epsilon.Run.prepend_trace,path]
        simp only [Epsilon.Site.next,↓reduceIte] at weight size lookups noPop
        simp only [DrainCost,List.length_append,List.count_append,Epsilon.pushes_append,
          show Epsilon.pushes [14,15,16,17,18] = 0 from rfl,
          show List.count 15 [14,15,16,17,18] = 1 from rfl,
          show List.count 20 [14,15,16,17,18] = 0 from rfl,
          show [14,15,16,17,18].length = 5 from rfl,noPop,lookups]
        omega

theorem initial_weight (g : Nfa) (n : Nat) :
    discovered g ⟨Array.replicate n false,#[]⟩ = 0 := by
  have nil (offset : Nat) : Epsilon.enumerate offset (List.replicate n false) = [] := by
    rw [Epsilon.enumerate_eq]
    induction n generalizing offset with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,MatchRelA4Closure.collect,ih]
  simp [discovered,nil,edgesFrom]

theorem trace_cost {g : Nfa} {slots : Nat} {seeds ids : List Nat}
    (ok : (Epsilon.execute g slots seeds).result = some ids) :
    let tr := (Epsilon.execute g slots seeds).trace
    tr.count 20 = edgesFrom g ids ∧
    tr.length = 15 + 4 * seeds.length + 9 * ids.length + 4 * edgesFrom g ids := by
  obtain ⟨push,pop,_,_⟩ := Epsilon.execute_accounting ok
  unfold Epsilon.execute at ok push pop ⊢
  dsimp only at ok push pop ⊢
  erw [Epsilon.Run.prepend_result] at ok
  obtain ⟨v,both,finished,joined⟩ := Epsilon.Run.split_success ok
  obtain ⟨w,scanned,ran,path⟩ := Epsilon.Run.split_success both
  obtain ⟨balance,seedLen,seedCount⟩ := scan_cost g .seed scanned
  obtain ⟨paid,restLen⟩ := drain_cost ran
  have noPop := (Epsilon.scan_balance .seed scanned).2.2.1
  have value : Epsilon.enumerate 0 v.flags.toList = ids := Option.some.inj finished
  have done : discovered g v = edgesFrom g ids := congrArg (edgesFrom g) value
  have fresh (n : Nat) : queued g ⟨Array.replicate n false,#[]⟩ = 0 := rfl
  simp only [Epsilon.Site.next,initial_weight,fresh,done,show Site.seed ≠ Site.target by decide,↓reduceIte] at balance seedLen seedCount paid noPop
  erw [Epsilon.Run.prepend_trace,joined,path] at push pop ⊢
  simp only [Epsilon.pushes_append,List.length_append,List.count_append,
    show Epsilon.pushes [1,2,3,4,5] = 0 from rfl,
    show List.count 15 [1,2,3,4,5] = 0 from rfl,
    show List.count 20 [1,2,3,4,5] = 0 from rfl,
    show [1,2,3,4,5].length = 5 from rfl,
    show Epsilon.pushes (Epsilon.finish v).trace = 0 from rfl,
    show List.count 15 (Epsilon.finish v).trace = 0 from rfl,
    show List.count 20 (Epsilon.finish v).trace = 0 from rfl,
    show (Epsilon.finish v).trace.length = 5 from rfl,
    Nat.zero_add,Nat.add_zero,noPop,seedCount] at push pop ⊢
  omega

/-- The exact number of visits to bb20 counts all epsilon edges in the
returned closure, once per stored occurrence. This result also applies
to successful runs with fewer slots than the number of graph states. -/
theorem exact_cost {mir : String} {p : Program} (admitted : decode mir = some p)
    {g : Nfa} {slots : Nat} {initial : Initial} {ids : List Nat}
    (success : run p g slots initial = some ids) :
    let tr := (execute p g slots initial).trace
    tr.count 20 = edgesFrom g ids ∧
    tr.length = 15 + 4 * initial.iter.length + 9 * ids.length + 4 * edgesFrom g ids := by
  rw [run,execute_exact admitted,erase_result] at success
  rw [execute_exact admitted,erase_trace]
  exact trace_cost success


/-- Charge each selected row against the complete graph exactly once.
The shifted lookup relates the Boolean cursor to the next arena row. -/
theorem projected_edges (g : Nfa) (marks : List Bool) (base : Nat) (arena : RustNfaArena.Arena)
    (aligned : ∀ index, degree g (base + index) =
      match arena[index]? with | none => 0 | some row => row.epsilon.length) :
    edgesFrom g (RustNfaSubset.enumerateFrom base marks) ≤ RustNfaArena.edgeCount arena := by
  induction marks generalizing base arena with
  | nil => simp [RustNfaSubset.enumerateFrom,edgesFrom]
  | cons bit more ih =>
    have shift (index : Nat) : base + 1 + index = base + (index+1) := by omega
    have head := aligned 0
    cases arena with
    | nil =>
      have next := ih (base+1) [] (fun index => by rw [shift,aligned]; rfl)
      simp only [Nat.add_zero] at head
      change degree g base = 0 at head
      cases bit <;> simp [RustNfaSubset.enumerateFrom,edgesFrom,RustNfaArena.edgeCount,head] at next ⊢
      <;> assumption
    | cons row rest =>
      have next := ih (base+1) rest (fun index => by rw [shift,aligned]; rfl)
      simp only [Nat.add_zero] at head
      change degree g base = row.epsilon.length at head
      cases bit <;> simp only [RustNfaSubset.enumerateFrom, Bool.false_eq_true, ↓reduceIte,
        edgesFrom,RustNfaArena.edgeCount,List.map_cons,List.sum_cons,head] at next ⊢ <;> omega

/-- An input-only bound independent of the maximum outdegree. No slot
lower bound, acyclicity condition, or uniqueness of initial seeds is needed
for a successful call. -/
theorem graph_bound {mir : String} {p : Program} (admitted : decode mir = some p)
    {g : Nfa} {slots : Nat} {initial : Initial} {ids : List Nat}
    (success : run p g slots initial = some ids) :
    let tr := (execute p g slots initial).trace
    tr.count 20 ≤ RustNfaArena.edgeCount g.states ∧
    tr.length ≤ 15 + 4 * initial.iter.length + 9 * g.states.length +
      4 * RustNfaArena.edgeCount g.states := by
  obtain ⟨probes,size⟩ := exact_cost admitted success
  have closure := (run_exact admitted g slots initial).symm.trans success
  obtain ⟨bits,_,yielded⟩ := Option.map_eq_some_iff.mp closure
  have subset : edgesFrom g ids ≤ RustNfaArena.edgeCount g.states := by
    rw [← yielded]
    exact projected_edges g bits 0 g.states (fun index => by rw [Nat.zero_add]; rfl)
  have limit := (Epsilon.execute_accounting
    ((Epsilon.execute_eq g slots initial.iter).trans closure)).2.2.2
  dsimp only
  omega
end RegexRel.SourceMatch.Trust.Closure
