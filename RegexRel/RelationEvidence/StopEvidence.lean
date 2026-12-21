module

public import RegexRel.RelationEvidence.Wire

/-! Invert the accepted byte file at the final local instruction.
Keep the private checker cursor at every earlier row, including silent
iterator boundaries. Reconstruct the exact unallocated key or unconsumed
suffix and distinguish ordinary exhaustion from a late poll. -/

@[expose] public section
namespace RegexRel.RelationEvidence.StopEvidence

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (poll)
open RustSearchDriver (Report)
open RustNfaBackend (project)
open SourceRelation.Checked (headSpec)
open SourceRelation.Search (attempt)

variable {q : Query} {i : Input q} {c d : Cursor q} {rows : List Row}
  {r : Report q} {ctx : Context} {file : ByteArray}

def state : Cursor q → State q
  | .head _ s | .edges _ _ _ s => s

/-- Every previous row succeeded without returning a terminal report. -/
inductive Steps (i : Input q) : Cursor q → List Row → Cursor q → Prop
  | nil (start : Cursor q) : Steps i start [] start
  | cons {c d z : Cursor q} {rs : List Row} (advanced : next i c = some (.inr d)) (tail : Steps i d rs z) :
      Steps i c (recordStep i c :: rs) z

theorem split_verify (ok : verify i rows c = some r) :
    ∃ pre z, Steps i c pre z ∧ next i z = some (.inl r) ∧
      rows = pre ++ [recordStep i z,terminal i r] := by
  induction rows generalizing c with
  | nil => simp [verify] at ok
  | cons row rest ih =>
    rw [verify] at ok
    split at ok
    · rename_i same
      subst row
      cases h : next i c with
      | none => simp [h] at ok
      | some v =>
        cases v with
        | inl done =>
          simp [h] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨[],c,.nil c,h,rfl⟩
        | inr mid =>
          obtain ⟨pre,z,steps,last,rfl⟩ := ih (c := mid) (by simpa [h] using ok)
          exact ⟨recordStep i c :: pre,z,.cons h steps,last,rfl⟩
    · contradiction

structure Final (ctx : Context) (i : Input q) (file : ByteArray) (r : Report q)
    (pre : List Row) (z : Cursor q) : Prop where
  start : ∃ seed, first i = some seed ∧ Steps i seed pre z
  stop : next i z = some (.inl r)
  checked : check i (pre ++ [recordStep i z,terminal i r]) = some r
  bytes : file.data.toList = Wire.encode (expected ctx i).header
    (pre ++ [recordStep i z,terminal i r])
  budget : file.size ≤ ctx.limits.bytes ∧ pre.length + 2 ≤ ctx.limits.records

theorem file_final (ok : Wire.readFile ctx i file = some r) :
    ∃ pre z, Final ctx i file r pre z := by
  obtain ⟨size,rs,count,eq,checked⟩ := Wire.file_exact.mp ok
  have h := checked
  have pos := (check_sound checked).1
  rw [check,ite_eq_left pos] at h
  obtain ⟨seed,firstStep,verified⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pre,z,steps,last,rfl⟩ := split_verify verified
  exact ⟨pre,z,⟨seed,firstStep,steps⟩,last,checked,eq,size,by simpa using count⟩

def Progress (i : Input q) (c d : Cursor q) : Prop :=
  (((recordStep i c).elapsed = none ∧ (state d).observations = (state c).observations) ∨
    ((recordStep i c).elapsed = some (i.clock (state c).observations) ∧
      i.clock (state c).observations < i.deadline ∧
      (state d).observations = (state c).observations + 1)) ∧
  (((state d).store.visited = (state c).store.visited ∧
      (state d).store.nodes = (state c).store.nodes) ∨
    ∃ node : Node q, node.key ∉ (state c).store.visited ∧
      (state c).store.nodes.length < i.cap ∧
      (state d).store.visited = (state c).store.visited ++ [node.key] ∧
      (state d).store.nodes = (state c).store.nodes ++ [node] ∧
      (state d).store.queue = (state c).store.queue ++ [(state c).store.nodes.length])

theorem unseen {s : Store q} {k : Key q} (miss : ¬ visitedLookup s k = true) :
    k ∉ s.visited := by
  intro mem
  exact miss (List.any_eq_true.mpr ⟨k,mem,(complete_key_eq q k k).mpr rfl⟩)

def popped (s : State q) (tail : List Nat) : State q :=
  poll {s with store := {s.store with queue := tail}}

open RustSearchDriver (QueueImage)

/-- A head row points to the unprocessed consecutive suffix. During a
scan that suffix starts immediately beyond the active parent. -/
def Frontier : Cursor q → Prop
  | .head _ s => ∃ id, QueueImage s id
  | .edges _ id _ s => QueueImage s (id+1)

theorem pop_frontier {s : State q} {id : Nat} {tail : List Nat}
    (prior : ∃ index, QueueImage s index) (fifo : s.store.queue = id :: tail) :
    QueueImage (popped s tail) (id+1) := by
  obtain ⟨index,fit,image⟩ := prior
  rw [fifo] at image
  cases width : s.store.nodes.length - index with
  | zero => simp [width] at image
  | succ n =>
    rw [width,List.range'_succ] at image
    obtain ⟨rfl,rfl⟩ := List.cons.inj image
    simp only [QueueImage,popped,poll]
    exact ⟨by omega,by rw [show s.store.nodes.length - (id+1) = n by omega]⟩

theorem appended_frontier {s t : State q} {id : Nat}
    (start : QueueImage s id) (size : t.store.nodes.length = s.store.nodes.length + 1)
    (fifo : t.store.queue = s.store.queue ++ [s.store.nodes.length]) : QueueImage t id := by
  obtain ⟨fits,queue⟩ := start
  refine ⟨fits.trans (size.symm ▸ Nat.le_succ _),?_⟩
  rw [fifo,queue,size,show s.store.nodes.length + 1 - id = s.store.nodes.length - id + 1 by omega]
  simpa only [Nat.add_sub_of_le fits,List.range'_one] using
    (List.range'_append_1 (s := id) (m := s.store.nodes.length - id) (n := 1))

theorem progress_and_queue (ok : next i c = some (.inr d)) :
    Progress i c d ∧ (Frontier c → Frontier d) := by
  cases c with
  | head fuel before =>
    cases queue : before.store.queue with
    | nil => simp [next,headSpec,queuePop,queue] at ok
    | cons id later =>
      cases fuel with
      | zero => simp [next,headSpec,queuePop,queue] at ok
      | succ gas =>
        by_cases late : i.deadline ≤ i.clock before.observations
        · simp [next,headSpec,queuePop,queue,late] at ok
        obtain ⟨action,test,moved⟩ := Option.bind_eq_some_iff.mp ok
        simp only [headSpec,queuePop,queue,late,↓reduceIte] at test
        obtain ⟨node,_,test⟩ := Option.bind_eq_some_iff.mp test
        obtain ⟨matched,_,test⟩ := Option.bind_eq_some_iff.mp test
        split at test
        · obtain ⟨_,_,halt⟩ := Option.bind_eq_some_iff.mp test
          cases halt
          cases moved
        · cases test
          obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp moved
          obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp moved
          cases moved
          refine ⟨?_,fun prior => pop_frontier prior queue⟩
          exact ⟨.inr ⟨by simp [recordStep,snapshot,queue,state],Nat.lt_of_not_ge late,rfl⟩,
            .inl ⟨rfl,rfl⟩⟩
  | edges fuel parent letters before =>
    cases letters with
    | nil =>
      cases ok
      exact ⟨⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,fun prior => ⟨parent+1,prior⟩⟩
    | cons letter rest =>
      simp only [next] at ok
      split at ok
      · cases ok
      · rename_i timely
        obtain ⟨outcome,hit,moved⟩ := Option.bind_eq_some_iff.mp ok
        unfold attempt at hit
        obtain ⟨node,_,hit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨key,_,hit⟩ := Option.bind_eq_some_iff.mp hit
        split at hit
        · cases hit
          cases moved
          exact ⟨⟨.inr ⟨rfl,Nat.lt_of_not_ge timely,rfl⟩,.inl ⟨rfl,rfl⟩⟩,fun prior => prior⟩
        · rename_i fresh
          dsimp only at hit
          split at hit
          · cases hit; cases moved
          · rename_i space
            cases hit
            cases moved
            refine ⟨?_,?_⟩
            · exact ⟨.inr ⟨rfl,Nat.lt_of_not_ge timely,rfl⟩,
                .inr ⟨⟨key,some (parent,letter)⟩,unseen fresh,Nat.lt_of_not_ge space,rfl,rfl,rfl⟩⟩
            · intro prior
              simp only [Frontier] at prior ⊢
              exact appended_frontier prior (by simp [poll]) rfl

theorem progress (ok : next i c = some (.inr d)) : Progress i c d :=
  (progress_and_queue ok).1

theorem Steps.frontier (path : Steps i c rows d) (ready : Frontier c) : Frontier d := by
  induction path with
  | nil => exact ready
  | cons advanced _ ih => exact ih ((progress_and_queue advanced).2 ready)

theorem Steps.each (path : Steps i c rows d) {row : Row} (mem : row ∈ rows) :
    ∃ src dst, row = recordStep i src ∧ next i src = some (.inr dst) ∧ Progress i src dst := by
  induction path with
  | nil => contradiction
  | @cons a b z rest advanced tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨a,b,rfl,advanced,progress advanced⟩
    · exact ih later

theorem Steps.clocks (path : Steps i c rows d) :
    (state d).observations = (state c).observations + (rows.filterMap Row.elapsed).length ∧
    rows.filterMap Row.elapsed =
      (List.range' (state c).observations (rows.filterMap Row.elapsed).length).map i.clock ∧
    ∀ t ∈ rows.filterMap Row.elapsed, t < i.deadline := by
  induction path with
  | nil => simp
  | @cons a b z rest advanced tail ih =>
    obtain ⟨count,values,timely⟩ := ih
    rcases (progress advanced).1 with ⟨silent,same⟩ | ⟨read,lt,inc⟩
    · rw [same] at count values
      simp only [List.filterMap_cons,silent]
      exact ⟨count,values,timely⟩
    · rw [inc] at count values
      simp only [List.filterMap_cons,read,List.length_cons,List.range'_succ,List.map_cons]
      exact ⟨by omega,congrArg (_ :: ·) values,fun t mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ lt) (timely t)⟩

theorem Steps.within (path : Steps i c rows d)
    (sync : (state c).store.visited = allocatedKeys (state c).store)
    (fit : (state c).store.nodes.length ≤ i.cap) :
    (state d).store.visited = allocatedKeys (state d).store ∧
      (state d).store.nodes.length ≤ i.cap ∧
      ∀ row ∈ rows, row.nodes.length ≤ i.cap ∧ row.visited = row.nodes.map Prod.fst := by
  induction path with
  | nil => exact ⟨sync,fit,by simp⟩
  | @cons a b z rest advanced tail ih =>
    have earlier : (recordStep i a).nodes.length ≤ i.cap ∧
        (recordStep i a).visited = (recordStep i a).nodes.map Prod.fst := by
      cases a <;> simp [recordStep,snapshot,state] at fit sync ⊢ <;>
        simp [fit,sync,allocatedKeys,Function.comp_def]
    have stepped : (state b).store.visited = allocatedKeys (state b).store ∧
        (state b).store.nodes.length ≤ i.cap := by
      rcases (progress advanced).2 with ⟨visited,nodes⟩ | ⟨n,_,room,visited,nodes,_⟩
      · simp [allocatedKeys,visited,nodes,sync,fit]
      · simp [allocatedKeys,visited,nodes,sync]
        exact room
    obtain ⟨same,bound,all⟩ := ih stepped.1 stepped.2
    exact ⟨same,bound,fun row mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ earlier) (all row)⟩

theorem seed_state (started : first i = some c) :
    (state c).observations = 0 ∧ (state c).store.visited = allocatedKeys (state c).store ∧
    (state c).store.nodes.length = 1 := by
  unfold first SourceRelation.Checked.seedSpec at started
  cases h : start q i.profile <;> simp [h] at started
  subst c
  exact ⟨rfl,rfl,rfl⟩

theorem Final.history (fin : Final ctx i file r rows c) :
    (state c).observations = (rows.filterMap Row.elapsed).length ∧
    rows.filterMap Row.elapsed = (List.range (state c).observations).map i.clock ∧
    (∀ t ∈ rows.filterMap Row.elapsed, t < i.deadline) ∧
    (state c).store.visited = allocatedKeys (state c).store ∧
    (state c).store.nodes.length ≤ i.cap ∧
    ∀ row ∈ rows, row.nodes.length ≤ i.cap ∧ row.visited = row.nodes.map Prod.fst := by
  obtain ⟨seed,started,path⟩ := fin.start
  obtain ⟨zero,sync,size⟩ := seed_state started
  obtain ⟨count,values,lt⟩ := path.clocks
  rw [zero,Nat.zero_add] at count
  rw [zero,← List.range_eq_range'] at values
  exact ⟨count,by rw [count]; exact values,lt,
    path.within sync (by rw [size]; exact (check_sound fin.checked).1)⟩

def refused (s : State q) (k : Key q) : State q :=
  ⟨{s.store with visited := s.store.visited ++ [k]},s.generated+1,s.observations+1⟩

/-- The queue head is removed before a timeout. An edge timeout retains
its current representative. A refusal consumes the representative, appends
one visited key, and leaves the node arena and frontier unchanged. -/
inductive Ends (i : Input q) : Cursor q → Report q → Prop
  | empty (fuel : Nat) (s : State q) (done : s.store.queue = []) :
      Ends i (.head fuel s) ⟨.exhausted,s⟩
  | witness (gas id : Nat) (s : State q) (tail : List Nat) (word : List Scalar)
      (fifo : s.store.queue = id :: tail) (early : i.clock s.observations < i.deadline) :
      Ends i (.head (gas+1) s) ⟨.found word,popped s tail⟩
  | head (gas id : Nat) (s : State q) (tail : List Nat)
      (fifo : s.store.queue = id :: tail) (late : i.deadline ≤ i.clock s.observations) :
      Ends i (.head (gas+1) s) ⟨.timeoutHead id,popped s tail⟩
  | edge (fuel parent : Nat) (s : State q) (letter : Scalar) (later : List Scalar)
      (late : i.deadline ≤ i.clock s.observations) :
      Ends i (.edges fuel parent (letter :: later) s)
        ⟨.timeoutExpansion parent (letter :: later),poll s⟩
  | limit (fuel parent : Nat) (s : State q) (letter : Scalar) (later : List Scalar)
      (node : Node q) (key : Key q) (early : i.clock s.observations < i.deadline)
      (read : nodeAt s.store parent = some node)
      (advanced : step q i.profile node.key letter = some key)
      (fresh : key ∉ s.store.visited) (full : i.cap ≤ s.store.nodes.length) :
      Ends i (.edges fuel parent (letter :: later) s)
        ⟨.stateLimit parent later,refused s key⟩

theorem terminal_shape (ok : next i c = some (.inl r)) : Ends i c r := by
  cases c with
  | head fuel before =>
    cases queue : before.store.queue with
    | nil =>
      simp [next,headSpec,queuePop,queue] at ok
      subst r
      exact .empty fuel before queue
    | cons id later =>
      cases fuel with
      | zero => simp [next,headSpec,queuePop,queue] at ok
      | succ gas =>
        by_cases late : i.deadline ≤ i.clock before.observations
        · simp [next,headSpec,queuePop,queue,late] at ok
          subst r
          exact .head gas id before later queue late
        obtain ⟨action,test,moved⟩ := Option.bind_eq_some_iff.mp ok
        simp only [headSpec,queuePop,queue,late,↓reduceIte] at test
        obtain ⟨node,_,test⟩ := Option.bind_eq_some_iff.mp test
        obtain ⟨matched,_,test⟩ := Option.bind_eq_some_iff.mp test
        split at test
        · obtain ⟨word,_,halt⟩ := Option.bind_eq_some_iff.mp test
          cases halt
          cases moved
          exact .witness gas id before later word queue (Nat.lt_of_not_ge late)
        · cases test
          obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp moved
          obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp moved
          cases moved
  | edges fuel parent letters before =>
    cases letters with
    | nil => cases ok
    | cons letter rest =>
      simp only [next] at ok
      split at ok
      · rename_i late
        cases ok
        exact .edge fuel parent before letter rest late
      · rename_i timely
        obtain ⟨outcome,hit,moved⟩ := Option.bind_eq_some_iff.mp ok
        unfold attempt at hit
        obtain ⟨node,atParent,hit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨key,advanced,hit⟩ := Option.bind_eq_some_iff.mp hit
        split at hit
        · cases hit; cases moved
        · rename_i fresh
          dsimp only at hit
          split at hit
          · rename_i full
            cases hit
            cases moved
            exact .limit fuel parent before letter rest node key
              (Nat.lt_of_not_ge timely) atParent advanced (unseen fresh) full
          · cases hit; cases moved

/-- A duplicate increments the generated count and consumes the poll,
even at full capacity. It spends no new slot. -/
theorem duplicate (s : State q) (fuel parent : Nat) (letter : Scalar) (later : List Scalar)
    (node : Node q) (k : Key q) (early : i.clock s.observations < i.deadline)
    (atParent : nodeAt s.store parent = some node)
    (moved : step q i.profile node.key letter = some k) (old : k ∈ s.store.visited) :
    next i (.edges fuel parent (letter :: later) s) =
      some (.inr (.edges fuel parent later {poll s with generated := s.generated+1})) := by
  have seen := (visited_lookup_exact s.store k).mpr old
  simp [next,Nat.not_le_of_lt early,attempt,poll,atParent,moved,seen]

theorem equality_edge (s : State q) (fuel parent : Nat) (letter : Scalar) (later : List Scalar)
    (eq : i.clock s.observations = i.deadline) :
    next i (.edges fuel parent (letter :: later) s) =
      some (.inl ⟨.timeoutExpansion parent (letter :: later),poll s⟩) := by simp [next,eq]

theorem equality_head (s : State q) (gas id : Nat) (later : List Nat)
    (queue : s.store.queue = id :: later) (eq : i.clock s.observations = i.deadline) :
    next i (.head (gas+1) s) = some (.inl ⟨.timeoutHead id,popped s later⟩) := by
  simp [next,headSpec,queuePop,queue,eq,popped]

theorem exhausted_unpolled (i : Input q) (s : State q) (fuel : Nat) (empty : s.store.queue = []) :
    next i (.head fuel s) = some (.inl ⟨.exhausted,s⟩) ∧
    (recordStep i (.head fuel s)).elapsed = none := by
  simp [next,headSpec,queuePop,empty,recordStep,snapshot]

def Unknown (i : Input q) (r : Report q) : Prop :=
  (project i.profile r).verdict = none ∧ (project i.profile r).witness = none ∧
    (project i.profile r).relation = none ∧ ¬ RelationModel.Fit i.profile i.cap i.deadline i.clock

theorem no_decision (ok : check i rows = some r)
    (halt : SourceRelation.Checked.Stop.timedOut r.reason = true ∨
      ∃ parent suffix, r.reason = .stateLimit parent suffix) : Unknown i r := by
  unfold Unknown
  rw [← decisive_iff ok]
  cases e : r.reason <;>
    simp [project,e,SourceRelation.Checked.Stop.timedOut,RustSearchResources.Definitive] at halt ⊢

/-- The precise suffix and unchanged frontier at a late edge, or the
exact popped id and remaining FIFO at a late head. -/
def LateAt (c : Cursor q) (r : Report q) : Prop :=
  (∃ gas id s tail, c = .head (gas+1) s ∧ s.store.queue = id :: tail ∧
    r = ⟨.timeoutHead id,popped s tail⟩) ∨
  (∃ fuel parent s letter later, c = .edges fuel parent (letter :: later) s ∧
    r = ⟨.timeoutExpansion parent (letter :: later),poll s⟩)

theorem file_first_late (ok : Wire.readFile ctx i file = some r)
    (late : SourceRelation.Checked.Stop.timedOut r.reason = true) :
    Unknown i r ∧ ∃ pre z, Final ctx i file r pre z ∧ LateAt z r ∧
      (recordStep i z).elapsed = some (i.clock (state z).observations) ∧
      r.after.observations = (state z).observations + 1 ∧
      (∀ k, k < (state z).observations → i.clock k < i.deadline) ∧
      i.deadline ≤ i.clock (state z).observations := by
  obtain ⟨pre,z,fin⟩ := file_final ok
  obtain ⟨_,early,missed,_⟩ := first_deadline fin.checked late
  refine ⟨no_decision fin.checked (.inl late),pre,z,fin,?_⟩
  cases terminal_shape fin.stop with
  | head gas id s tail fifo h =>
    exact ⟨.inl ⟨gas,id,s,tail,rfl,fifo,rfl⟩,by simp [recordStep,snapshot,fifo,state],rfl,
      by simpa [popped,poll,state] using early,h⟩
  | edge fuel parent s letter later h =>
    exact ⟨.inr ⟨fuel,parent,s,letter,later,rfl,rfl⟩,rfl,rfl,
      by simpa [poll,state] using early,h⟩
  | _ => contradiction

theorem file_capacity (ok : Wire.readFile ctx i file = some r) {parent : Nat}
    {later : List Scalar} (stop : r.reason = .stateLimit parent later) :
    Unknown i r ∧ (∀ k, k < r.after.observations → i.clock k < i.deadline) ∧
    ∃ pre fuel s letter node key,
      Final ctx i file r pre (.edges fuel parent (letter :: later) s) ∧
      nodeAt s.store parent = some node ∧ step q i.profile node.key letter = some key ∧
      key ∉ s.store.visited ∧ s.store.visited = allocatedKeys s.store ∧
      s.store.nodes.length = i.cap ∧ r.after = refused s key ∧
      r.after.store.visited.length = i.cap + 1 ∧
      ∀ row ∈ pre, row.nodes.length ≤ i.cap ∧ row.visited = row.nodes.map Prod.fst := by
  obtain ⟨pre,z,fin⟩ := file_final ok
  obtain ⟨full,extra,_,early,_⟩ := first_refusal fin.checked stop
  refine ⟨no_decision fin.checked (.inr ⟨_,_,stop⟩),early,?_⟩
  cases terminal_shape fin.stop with
  | limit fuel id s letter rest node key _ read moved fresh _ =>
    cases stop
    obtain ⟨_,_,_,sync,_,prior⟩ := fin.history
    exact ⟨pre,fuel,s,letter,node,key,fin,read,moved,fresh,sync,full,rfl,extra,prior⟩
  | _ => contradiction

theorem file_exhaustion (ok : Wire.readFile ctx i file = some r)
    (stop : r.reason = .exhausted) :
    ∃ pre fuel, Final ctx i file r pre (.head fuel r.after) ∧ r.after.store.queue = [] ∧
      pre.filterMap Row.elapsed = (List.range r.after.observations).map i.clock ∧
      (recordStep i (.head fuel r.after)).elapsed = none := by
  obtain ⟨pre,z,fin⟩ := file_final ok
  cases terminal_shape fin.stop with
  | empty fuel s done =>
    exact ⟨pre,fuel,fin,done,fin.history.2.1,(exhausted_unpolled i s fuel done).2⟩
  | _ => contradiction

theorem key_identity {a b : Key q} (eq : keyData q a = keyData q b) : a = b := by
  cases q <;> simp [keyData,Prod.ext_iff] at eq ⊢ <;> exact eq

theorem record_visited (i : Input q) (c : Cursor q) :
    (recordStep i c).visited = (state c).store.visited.map (keyData q) := by cases c <;> rfl

theorem Steps.earlier_fresh (path : Steps i c rows d) {key : Key q}
    (fresh : key ∉ (state d).store.visited) :
    key ∉ (state c).store.visited ∧ ∀ row ∈ rows, keyData q key ∉ row.visited := by
  induction path with
  | nil => exact ⟨fresh,by simp⟩
  | @cons a b z rest advanced tail ih =>
    obtain ⟨absent,later⟩ := ih fresh
    have before : key ∉ (state a).store.visited := by
      rcases (progress advanced).2 with ⟨same,_⟩ | ⟨_,_,_,append,_⟩
      · rwa [same] at absent
      · exact fun mem => absent (append.symm ▸ List.mem_append_left _ mem)
    refine ⟨before,?_⟩
    intro row present used
    rcases List.mem_cons.mp present with rfl | mem
    · rw [record_visited] at used
      obtain ⟨other,old,same⟩ := List.mem_map.mp used
      exact before (key_identity same ▸ old)
    · exact later row mem used

theorem file_pending_key (ok : Wire.readFile ctx i file = some r) {parent later}
    (stop : r.reason = .stateLimit parent later) :
    ∃ pre z key, Final ctx i file r pre z ∧
      (terminal i r).visited = (recordStep i z).visited ++ [key] ∧
      (terminal i r).nodes = (recordStep i z).nodes ∧
      (terminal i r).queue = (recordStep i z).queue ∧
      (terminal i r).generated = (recordStep i z).generated + 1 ∧
      ∀ row ∈ pre ++ [recordStep i z], key ∉ row.visited := by
  obtain ⟨_,_,pre,fuel,s,letter,_,k,fin,_,_,fresh,_,_,after,_⟩ := file_capacity ok stop
  obtain ⟨seed,_,steps⟩ := fin.start
  refine ⟨pre,_,keyData q k,fin,?_,?_,?_,?_,?_⟩
  · simp [terminal,snapshot,recordStep,after,refused]
  · simp [terminal,snapshot,recordStep,after,refused]
  · simp [terminal,snapshot,recordStep,after,refused]
  · simp [terminal,snapshot,recordStep,after,refused]
  intro row mem
  rcases List.mem_append.mp mem with old | current
  · exact (steps.earlier_fresh (key := k) fresh).2 _ old
  · rw [List.mem_singleton.mp current,record_visited]
    intro used
    obtain ⟨_,prior,same⟩ := List.mem_map.mp used
    exact fresh (key_identity same ▸ prior)

theorem Final.observations (fin : Final ctx i file r rows c) :
    (rows ++ [recordStep i c,terminal i r]).filterMap Row.elapsed =
      (List.range r.after.observations).map i.clock := by
  have earlier := fin.history.2.1
  rw [List.filterMap_append,earlier]
  cases terminal_shape fin.stop with
  | empty fuel s queue =>
    simp [state,recordStep,terminal,snapshot,queue]
  | witness gas id s tail w fifo early | head gas id s tail fifo early =>
    simp [state,recordStep,terminal,snapshot,fifo,popped,poll,List.range_succ]
  | edge => simp [state,recordStep,terminal,snapshot,poll,List.range_succ]
  | limit => simp [state,recordStep,terminal,snapshot,refused,List.range_succ]

theorem file_observations (ok : Wire.readFile ctx i file = some r) :
    ∃ rs, file.data.toList = Wire.encode (expected ctx i).header rs ∧
      check i rs = some r ∧ rs.filterMap Row.elapsed =
        (List.range r.after.observations).map i.clock := by
  obtain ⟨_,_,fin⟩ := file_final ok
  exact ⟨_,fin.bytes,fin.checked,fin.observations⟩

/-- Stability under any change to the unread tail of the external clock. -/
theorem local_change (i : Input q) (c : Cursor q) (clock : Nat → Nat)
    (same : (recordStep i c).elapsed ≠ none →
      clock (state c).observations = i.clock (state c).observations) :
    recordStep {i with clock} c = recordStep i c ∧ next {i with clock} c = next i c := by
  cases c with
  | head fuel s =>
    cases h : s.store.queue with
    | nil => simp [next,headSpec,queuePop,h,recordStep]
    | cons id later =>
      have eq : clock s.observations = i.clock s.observations :=
        same (by simp [recordStep,snapshot,h])
      cases fuel <;> simp [next,headSpec,queuePop,h,recordStep,eq]
  | edges fuel parent letters s =>
    cases letters with
    | nil => exact ⟨rfl,rfl⟩
    | cons letter later =>
      have eq : clock s.observations = i.clock s.observations := same (by simp [recordStep,snapshot])
      simp [next,recordStep,eq]

theorem Steps.transfer (path : Steps i c rows d) (clock : Nat → Nat)
    (agree : ∀ k, k < (state d).observations → clock k = i.clock k)
    (tail : List Row) (ok : verify {i with clock} tail d = some r) :
    verify {i with clock} (rows ++ tail) c = some r := by
  induction path with
  | nil => exact ok
  | @cons a b z rest advanced trail ih =>
    have b_le : (state b).observations ≤ (state z).observations :=
      trail.clocks.1.symm ▸ Nat.le_add_right _ _
    have changed := local_change i a clock (by
      intro seen
      rcases (progress advanced).1 with ⟨silent,_⟩ | ⟨_,_,count⟩
      · exact (seen silent).elim
      · exact agree _ (by omega))
    rw [List.cons_append,verify,changed.1,changed.2,advanced]
    simpa using ih agree ok

theorem Final.clock_bound (fin : Final ctx i file r rows c) :
    (state c).observations ≤ r.after.observations ∧
    ((recordStep i c).elapsed ≠ none → (state c).observations < r.after.observations) := by
  cases terminal_shape fin.stop with
  | empty _ _ done => simp [state,recordStep,snapshot,done]
  | witness | head => simp [state,popped,poll]
  | edge => simp [state,poll]
  | limit => simp [state,refused]

theorem file_clock_suffix (ok : Wire.readFile ctx i file = some r) (clock : Nat → Nat)
    (agree : ∀ k, k < r.after.observations → clock k = i.clock k) :
    Wire.readFile ctx {i with clock} file = some r := by
  obtain ⟨pre,z,fin⟩ := file_final ok
  obtain ⟨seed,started,path⟩ := fin.start
  obtain ⟨le,strict⟩ := fin.clock_bound
  have changed := local_change i z clock (fun read => agree _ (strict read))
  have close : verify {i with clock} [recordStep i z,terminal i r] z = some r := by
    have same : terminal {i with clock} r = terminal i r := rfl
    simp [verify,changed.1,changed.2,same,fin.stop]
  have verified := path.transfer clock (fun k lt => agree k (lt.trans_le le)) _ close
  refine Wire.file_exact.mpr ⟨fin.budget.1,pre ++ [recordStep i z,terminal i r],
    by simpa using fin.budget.2,fin.bytes,?_⟩
  have begins : first {i with clock} = some seed := started
  have pos : 0 < ({i with clock} : Input q).cap := (check_sound fin.checked).1
  rw [check,ite_eq_left pos,begins,Option.bind_some]
  exact verified

theorem Final.frontier (fin : Final ctx i file r rows c) : Frontier c := by
  obtain ⟨seed,started,path⟩ := fin.start
  apply path.frontier
  unfold first SourceRelation.Checked.seedSpec at started
  cases h : RustSearchMachine.start q i.profile <;> simp [h] at started
  subst seed
  exact ⟨0,Nat.zero_le _,rfl⟩

theorem file_frontier (ok : Wire.readFile ctx i file = some r) (id : Nat)
    (stopped : r.reason = .timeoutHead id ∨ (∃ rest, r.reason = .timeoutExpansion id rest) ∨
      (∃ rest, r.reason = .stateLimit id rest)) :
    QueueImage r.after (id+1) := by
  obtain ⟨_,_,fin⟩ := file_final ok
  cases terminal_shape fin.stop with
  | head gas j s tail fifo _ =>
    simp at stopped
    subst id
    exact pop_frontier fin.frontier fifo
  | edge | limit =>
    simp at stopped
    subst id
    exact fin.frontier
  | _ => simp at stopped

end RegexRel.RelationEvidence.StopEvidence
