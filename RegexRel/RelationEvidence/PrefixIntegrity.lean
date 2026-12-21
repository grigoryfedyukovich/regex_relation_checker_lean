module

public import RegexRel.RelationEvidence.Results

/-! A cut leaves the terminal row unread. The frontier is reconstructed
from the supplied prefix, one local transition per checked row. Every
live cursor determines its own row ordinal from the poll count and
completed FIFO heads, including transitions that do not poll. -/

@[expose] public section
namespace RegexRel.RelationEvidence.PrefixIntegrity

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchWitness (reconstruct reconstruct_path)
open RustSearchDriver (Report QueueImage)
open RustSearchExpand (poll outgoing representatives Ready)
open SourceRelation.Checked (seedSpec headSpec)
open SourceRelation.Search (attempt attempt_exact)

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {q : Query} {i : Input q} {s : State q} {k j gas parent : Nat}
  {c d : Cursor q} {letters : List Scalar} {result : Report q}

/-- The pending IDs at the cut are precisely the unpopped suffix of
the allocated prefix. Only successful scalar attempts add to generated. -/
structure Safe (i : Input q) (s : State q) (popped : Nat) : Prop where
  ready : Ready i.profile i.cap s
  fifo : QueueImage s popped
  polls : s.observations = s.generated + popped

def Covered (i : Input q) (s : State q) (n : Node q) (done : List Scalar) : Prop :=
  ∀ a ∈ done, ∃ key, step q i.profile n.key a = some key ∧ key ∈ s.store.visited

/-- Every FIFO head already passed by a live cursor failed the query
test. Enqueuing a new node must preserve all of these earlier tests. -/
def Passed (s : State q) (count : Nat) : Prop :=
  ∀ id < count, ∃ node, nodeAt s.store id = some node ∧ queryBad q node.key = some false

def Live (i : Input q) (j : Nat) : Cursor q → Prop
  | .head fuel st => ∃ popped, Safe i st popped ∧ popped + fuel = i.cap ∧
      j = st.observations + popped ∧ Passed st popped
  | .edges fuel id rest st =>
      Safe i st (id+1) ∧ (id+1) + fuel = i.cap ∧ j = st.observations + id ∧ Passed st (id+1) ∧
      ∃ n labels consumed, nodeAt st.store id = some n ∧ queryBad q n.key = some false ∧
        outgoing q n.key = some labels ∧ representatives labels = consumed ++ rest ∧
        Covered i st n consumed

theorem initial (pos : 0 < i.cap) (startAt : first i = some c) : Live i 0 c := by
  obtain ⟨key,begun,valid,_⟩ := start_correct q i.profile
  simp [first,seedSpec,begun] at startAt
  subst c
  refine ⟨0,⟨⟨exact_root_store key _ valid (cap_reserves _ pos),root_parents key,
    root_edges _ _ begun,rfl,le_rfl⟩,⟨Nat.zero_le _,rfl⟩,rfl⟩,?_,rfl,by simp [Passed]⟩
  exact (Nat.zero_add _).trans (max_eq_right pos)

def popped (s : State q) (tail : List Nat) : State q :=
  poll {s with store := {s.store with queue := tail}}

theorem dequeue (ok : Safe i s k) {tail : List Nat} (h : s.store.queue = parent :: tail) :
    parent = k ∧ Safe i (popped s tail) (k+1) := by
  have eq := ok.fifo.2.symm.trans h
  have inside : k < s.store.nodes.length := by
    by_contra le
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt le)] at eq
    simp at eq
  rw [show s.store.nodes.length - k = s.store.nodes.length - (k+1) + 1 by omega,
    List.range'_succ] at eq
  obtain ⟨id,rest⟩ := List.cons.inj eq
  have smaller : tail.length ≤ s.store.queue.length := by rw [h]; simp
  have r := ok.ready
  have a := r.store
  refine ⟨id.symm,⟨⟨⟨a.nodesFit,a.keysFit,smaller.trans a.queueFits,a.uniqueNodes,a.uniqueKeys,
    a.admitted,?_,a.synchronized,a.pendingNew⟩,⟨r.parents.root,r.parents.child⟩,
    ⟨r.edges.initialized,r.edges.connected⟩,r.counts,smaller.trans r.queue⟩,
    ⟨inside,rest.symm⟩,?_⟩⟩
  · intro id member
    apply a.queued
    rw [h]
    exact List.mem_cons_of_mem _ member
  · change s.observations + 1 = s.generated + (k+1)
    rw [ok.polls,Nat.add_assoc]

theorem expand_head (live : Live i j (.head gas s))
    (advanced : next i (.head gas s) = some (.inr d)) : Live i (j+1) d := by
  obtain ⟨k,ok,remaining,index,passed⟩ := live
  cases h : s.store.queue with
  | nil => simp [next,headSpec,queuePop,h] at advanced
  | cons id tail =>
    obtain ⟨rfl,ready⟩ := dequeue ok h
    cases gas with
    | zero => simp [next,headSpec,queuePop,h] at advanced
    | succ fuel =>
      let active := popped s tail
      by_cases late : i.deadline ≤ i.clock s.observations
      · simp [next,headSpec,queuePop,h,late] at advanced
      have take : queuePop s.store = some (id,{s.store with queue := tail}) := by
        simp [queuePop,h]
      rw [next,headSpec,take] at advanced
      change ((if i.deadline ≤ i.clock s.observations then _ else
        (nodeAt active.store id).bind _) >>= _) = _ at advanced
      rw [ite_eq_right late] at advanced
      cases selected : nodeAt active.store id with
      | none => simp [selected] at advanced
      | some n =>
        cases matched : queryBad q n.key with
        | none => simp [selected,matched] at advanced
        | some value =>
          cases value with
          | true =>
            cases found : SourceRelation.Search.sourceReconstruct active.store id <;>
              (dsimp only [active,popped] at found; simp [selected,matched,found] at advanced)
          | false =>
            have other := selected
            dsimp only [active,popped] at other
            cases outgoingEq : outgoing q n.key with
            | none => simp [selected,matched,other,outgoingEq] at advanced
            | some labels =>
              simp [selected,matched,other,outgoingEq] at advanced
              subst d
              refine ⟨ready,by omega,?_,?_,n,labels,[],selected,matched,outgoingEq,rfl,by simp [Covered]⟩
              · change j+1 = s.observations + 1 + id
                omega
              · intro p earlier
                by_cases same : p = id
                · subst p
                  exact ⟨n,selected,matched⟩
                · obtain ⟨prior,cell,bad⟩ := passed p (by omega)
                  exact ⟨prior,cell,bad⟩

theorem enqueue {after : State q} (ok : QueueImage s k)
    (size : after.store.nodes.length = s.store.nodes.length + 1)
    (queue : after.store.queue = s.store.queue ++ [s.store.nodes.length]) :
    QueueImage after k := by
  obtain ⟨bound,before⟩ := ok
  refine ⟨by omega,?_⟩
  rw [queue,before,size,show s.store.nodes.length + 1 - k = s.store.nodes.length - k + 1 by omega]
  simpa only [Nat.add_sub_of_le bound,List.range'_one] using
    (List.range'_append_1 (s := k) (m := s.store.nodes.length-k) (n := 1))

/-- A successful edge either encounters an existing key or appends a
single node. A fresh key beyond capacity cannot reach the next scan. -/
theorem scan (a : Scalar) (live : Live i j (.edges gas parent (a :: letters) s))
    (advanced : next i (.edges gas parent (a :: letters) s) = some (.inr d)) :
    Live i (j+1) d := by
  obtain ⟨safe,remaining,index,passed,n,labels,consumed,selected,rejected,edges,order,covered⟩ := live
  have r := safe.ready
  have bound := safe.fifo.1
  obtain ⟨key,computed,_,_,seen,limit,add⟩ :=
    RustSearchSuccessor.successor_contract i.profile i.cap (s.generated+1)
      (poll s) parent n a r.store r.parents r.edges selected r.counts r.queue (Nat.lt_succ_self _)
  have advance {after : State q} (ok : Safe i after (parent+1))
      (preserved : nodeAt after.store parent = some n)
      (elapsed : after.observations = s.observations+1)
      (oldCells : Passed after (parent+1))
      (subset : ∀ key ∈ s.store.visited, key ∈ after.store.visited)
      (hit : key ∈ after.store.visited)
      (eq : Cursor.edges gas parent letters after = d) : Live i (j+1) d := by
    subst d
    refine ⟨ok,remaining,by omega,oldCells,n,labels,consumed ++ [a],preserved,rejected,edges,?_,?_⟩
    · simp [order]
    · intro letter before
      rcases List.mem_append.mp before with old | current
      · obtain ⟨target,moved,visited⟩ := covered letter old
        exact ⟨target,moved,subset _ visited⟩
      · obtain rfl := List.mem_singleton.mp current
        exact ⟨key,computed,hit⟩
  rw [next] at advanced
  split at advanced
  · cases advanced
  dsimp only at advanced
  rw [attempt_exact i.profile i.cap (poll s) parent a ⟨r.store.nodesFit,r.counts,r.queue⟩] at advanced
  by_cases member : key ∈ (poll s).store.visited
  · simp only [seen member,Bind.bind,Option.bind_some,pure,Option.some.injEq,Sum.inr.injEq] at advanced
    exact advance (after := {poll s with generated := s.generated + 1}) ⟨⟨r.store,r.parents,r.edges,r.counts,r.queue⟩,safe.fifo,
      by change s.observations+1 = s.generated+1+(parent+1); have := safe.polls; omega⟩
      selected rfl (fun _ h => passed _ h) (fun _ h => h) member advanced
  by_cases full : i.cap ≤ (poll s).store.nodes.length
  · obtain ⟨after,stopped,_⟩ := limit member full
    simp [stopped] at advanced
  obtain ⟨after,queued,wf,parents,exactEdges,_,kept,size,visited,queue,count,tick⟩ :=
    add member (Nat.lt_of_not_ge full)
  have counts : after.store.visited.length = after.store.nodes.length := by
    rw [visited,List.length_append,List.length_singleton,size]
    exact congrArg (· + 1) r.counts
  have fifo := enqueue safe.fifo (after := after) size queue
  have room : after.store.queue.length ≤ after.store.nodes.length := by
    rw [queue,List.length_append,List.length_singleton,size]
    exact Nat.add_le_add_right r.queue 1
  have polls : after.observations = after.generated + (parent+1) := by
    rw [tick,count]
    change s.observations+1 = s.generated+1+(parent+1)
    have := safe.polls
    omega
  simp only [queued,Bind.bind,Option.bind_some,pure,Option.some.injEq,Sum.inr.injEq] at advanced
  exact advance ⟨⟨wf,parents,exactEdges,counts,room⟩,fifo,polls⟩
    ((kept _ bound).trans selected) tick
    (by
      intro id lt
      obtain ⟨old,cell,bad⟩ := passed id lt
      exact ⟨old,(kept _ (lt.trans_le bound)).trans cell,bad⟩)
    (by rw [visited]; exact fun _ h => List.mem_append.mpr (Or.inl h))
    (by rw [visited]; simp) advanced

theorem progress (live : Live i j c) (advanced : next i c = some (.inr d)) :
    Live i (j+1) d := by
  cases c with
  | head => exact expand_head live advanced
  | edges fuel id letters st =>
    cases letters with
    | cons a later => exact scan a live advanced
    | nil =>
      obtain ⟨ok,remaining,index,passed,_⟩ := live
      cases advanced
      exact ⟨id+1,ok,remaining,by omega,passed⟩

/-- The halted case is a demand for the matching terminal row. There is
no transition out of a halt. -/
def feed (i : Input q) : List Row → Step q → Option (Step q)
  | [], st => some st
  | _ :: _, .inl _ => none
  | row :: rows, .inr current =>
      if row = recordStep i current then (next i current).bind (feed i rows) else none

def close (i : Input q) (rows : List Row) : Step q → Option (Report q)
  | .inl r => if rows = [terminal i r] then some r else none
  | .inr current => verify i rows current

def cut (i : Input q) (rows : List Row) : Option (Step q) := do
  if 0 < i.cap then
    let root ← first i
    feed i rows (.inr root)
  else none

variable {rows pre rest : List Row} {row : Row} {st : Step q}

theorem feed_append (i : Input q) (pre rest : List Row) (st : Step q) :
    feed i (pre ++ rest) st = (feed i pre st).bind (feed i rest) := by
  induction pre generalizing st with
  | nil => rfl
  | cons r rs ih =>
    cases st with
    | inl => rfl
    | inr current =>
      simp only [List.cons_append,feed]
      split
      · cases next i current with
        | none => rfl
        | some s => exact ih s
      · rfl

theorem cut_append (i : Input q) (pre rest : List Row) :
    cut i (pre ++ rest) = (cut i pre).bind (feed i rest) := by
  unfold cut
  split
  · cases first i with
    | none => rfl
    | some r => exact feed_append i pre rest (.inr r)
  · rfl

theorem verify_one (i : Input q) (r : Row) (tail : List Row) (c : Cursor q) :
    verify i (r :: tail) c =
      if r = recordStep i c then (next i c).bind (close i tail) else none := by
  rw [verify]
  cases next i c with
  | none => rfl
  | some t => cases t <;> rfl

theorem close_append (i : Input q) (pre rest : List Row) (st : Step q) (pos : rest ≠ []) :
    close i (pre ++ rest) st = (feed i pre st).bind (close i rest) := by
  induction pre generalizing st with
  | nil => rfl
  | cons r rs ih =>
    cases st with
    | inl result =>
      simp [close,pos,feed]
    | inr current =>
      rw [close,List.cons_append,verify_one,feed]
      split
      · cases next i current with
        | none => rfl
        | some s => exact ih s
      · rfl

theorem check_split (i : Input q) (pre rest : List Row) (pos : rest ≠ []) :
    check i (pre ++ rest) = (cut i pre).bind (close i rest) := by
  unfold check cut
  split
  · cases first i with
    | none => rfl
    | some r => exact close_append i pre rest (.inr r) pos
  · rfl

theorem feed_live (live : Live i j c) (ran : feed i rows (.inr c) = some (.inr d)) :
    Live i (j+rows.length) d := by
  induction rows generalizing j c with
  | nil => cases ran; exact live
  | cons r rs ih =>
    rw [feed] at ran
    split at ran
    · obtain ⟨st,advanced,tail⟩ := Option.bind_eq_some_iff.mp ran
      cases st with
      | inl => cases rs <;> cases tail
      | inr nextCursor =>
        rw [List.length_cons,show j+(rs.length+1) = j+1+rs.length by omega]
        exact ih (progress live advanced) tail
    · cases ran

theorem prefix_safe (ok : cut i pre = some (.inr c)) : Live i pre.length c := by
  unfold cut at ok
  split at ok
  · rename_i pos
    obtain ⟨start,ran,accepted⟩ := Option.bind_eq_some_iff.mp ok
    simpa using feed_live (initial pos ran) accepted
  · cases ok

theorem singleton (i : Input q) (r : Row) (c : Cursor q) :
    verify i [r] c = none := by
  rw [verify_one]
  split
  · cases next i c with
    | none => rfl
    | some a => cases a <;> simp [close,verify]
  · rfl

/-- Every cut with unread bytes decoded to at least one row either
precedes the sole terminal row or exposes a fully reconstructed cursor. -/
theorem at_cut (ok : check i (pre ++ row :: rest) = some result) :
    (rest = [] ∧ row = terminal i result ∧ cut i pre = some (.inl result)) ∨
      ∃ current, cut i pre = some (.inr current) ∧ Live i pre.length current ∧
        row = recordStep i current ∧ rest ≠ [] ∧
        (next i current).bind (close i rest) = some result := by
  rw [check_split _ _ _ (List.cons_ne_nil _ _)] at ok
  obtain ⟨st,ran,h⟩ := Option.bind_eq_some_iff.mp ok
  cases st with
  | inl output =>
    rw [close] at h
    split at h
    · rename_i finalRow
      cases h
      obtain ⟨rfl,rfl⟩ := List.cons.inj finalRow
      exact Or.inl ⟨rfl,rfl,ran⟩
    · cases h
  | inr current =>
    rw [close] at h
    have more : rest ≠ [] := by
      intro eq
      rw [eq,singleton] at h
      cases h
    rw [verify_one] at h
    split at h
    · rename_i exactRow
      exact Or.inr ⟨current,ran,prefix_safe ran,exactRow,more,h⟩
    · cases h

theorem interior (ok : check i (pre ++ row :: rest) = some result) (more : rest ≠ []) :
    ∃ current, cut i pre = some (.inr current) ∧ Live i pre.length current ∧
        row = recordStep i current ∧ (next i current).bind (close i rest) = some result := by
  rcases at_cut ok with ⟨h,_⟩ | ⟨c,a,b,r,_,z⟩
  · exact absurd h more
  · exact ⟨c,a,b,r,z⟩

theorem terminal_cut (ok : check i (pre ++ [row]) = some result) :
    row = terminal i result ∧ cut i pre = some (.inl result) := by
  rcases at_cut ok with ⟨_,h⟩ | ⟨_,_,_,_,more,_⟩
  · exact h
  · exact absurd rfl more

theorem halt_final (ok : cut i pre = some (.inl result)) (more : rest ≠ []) :
    cut i (pre ++ rest) = none := by
  rw [cut_append,ok]
  cases rest with
  | nil => contradiction
  | cons => rfl

def ordinal (row : Row) : Option Nat :=
  match row.phase with
  | .pop => some (row.index + (row.index-row.generated))
  | .scan p _ => some (row.index + p)
  | _ => none

theorem terminal_ordinal (i : Input q) (r : Report q) : ordinal (terminal i r) = none := by
  cases r with
  | mk reason state => cases reason <;> rfl

theorem current_ordinal (live : Live i j c) : ordinal (recordStep i c) = some j := by
  cases c with
  | head fuel st =>
    obtain ⟨p,ok,_,rfl,_⟩ := live
    change some (st.observations + (st.observations - st.generated)) = some _
    rw [ok.polls,Nat.add_sub_cancel_left]
  | edges fuel id rest st =>
    obtain ⟨_,_,rfl,_⟩ := live
    rfl

theorem row_ordinal (ok : check i (pre ++ row :: rest) = some result) :
    ordinal row = if rest = [] then none else some pre.length := by
  rcases at_cut ok with ⟨rfl,rfl,_⟩ | ⟨c,_,live,rfl,more,_⟩
  · exact terminal_ordinal i result
  · rw [ite_eq_right more]
    exact current_ordinal live

theorem no_shift {left right : List Row}
    (ok : check i (pre ++ row :: rest) = some result)
    (other : check i (left ++ row :: right) = some result) :
    pre.length = left.length := by
  have same := (row_ordinal ok).symm.trans (row_ordinal other)
  split at same <;> split at same
  · rename_i a b
    have emitted := Option.some.inj ((check_sound ok).2.2.symm.trans (check_sound other).2.2)
    simpa [a,b] using congrArg List.length emitted
  · cases same
  · cases same
  · exact Option.some.inj same

theorem unique_rows (ok : check i rows = some result) : rows.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro a b before bound eq
  have ha := before.trans bound
  have other : rows[a] = rows[b] := by
    simpa [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem bound] using eq
  have left : check i (rows.take a ++ rows[b] :: rows.drop (a+1)) = some result := by
    rw [← other,← List.drop_eq_getElem_cons ha,List.take_append_drop]
    exact ok
  have right : check i (rows.take b ++ rows[b] :: rows.drop (b+1)) = some result := by
    rw [← List.drop_eq_getElem_cons bound,List.take_append_drop]
    exact ok
  have h := no_shift left right
  simp [List.length_take,Nat.min_eq_left ha.le,Nat.min_eq_left bound.le] at h
  omega

theorem ordered_scan (ok : check i (pre ++ row :: rest) = some result)
    (scanAt : row.phase = .scan parent letters) :
    ∃ fuel st n labels done,
      cut i pre = some (.inr (.edges fuel parent letters st)) ∧
      Safe i st (parent+1) ∧
      nodeAt st.store parent = some n ∧ queryBad q n.key = some false ∧
      outgoing q n.key = some labels ∧ representatives labels = done ++ letters ∧
      (done ++ letters).Pairwise (fun a b => a.val < b.val) ∧
      Covered i st n done ∧ row.visited = st.store.visited.map (keyData q) := by
  rcases at_cut ok with ⟨_,rfl,_⟩ | ⟨c,cutAt,live,rfl,_⟩
  · cases result with
    | mk reason endState => cases reason <;> cases scanAt
  · cases c with
    | head => cases scanAt
    | edges fuel id suffix st =>
      cases scanAt
      obtain ⟨ready,_,_,_,node,labels,done,sel,bad,labelsEq,order,seen⟩ := live
      exact ⟨fuel,st,node,labels,done,cutAt,ready,sel,bad,labelsEq,order,
        order ▸ RustSearchOrder.representatives_order labels,seen,rfl⟩

/-- In every scan all earlier representatives have concrete reachable
successors recorded in the row. Comparing labels alone would miss a
forged omission of a successor that hits an existing key. -/
theorem earlier_successors (ok : check i (pre ++ row :: rest) = some result)
    (scanAt : row.phase = .scan parent letters) :
    ∃ (node : Node q), ∃ labels done, outgoing q node.key = some labels ∧
      representatives labels = done ++ letters ∧
      (∀ a ∈ done, ∀ b ∈ letters, a.val < b.val) ∧
      ∀ a ∈ done, ∃ key, step q i.profile node.key a = some key ∧ keyData q key ∈ row.visited := by
  obtain ⟨fuel,st,n,labels,done,_,_,_,_,out,seq,order,seen,keys⟩ := ordered_scan ok scanAt
  refine ⟨(n : Node q),labels,done,out,seq,(List.pairwise_append.mp order).2.2,?_⟩
  intro a member
  obtain ⟨key,computed,visited⟩ := seen _ member
  rw [keys]
  exact ⟨key,computed,List.mem_map_of_mem visited⟩

/-- Even at capacity the pending key has no node. The terminal snapshot
always retains the precise node and parent vector of its preceding row. -/
theorem halt_nodes (h : next i c = some (.inl result)) :
    (terminal i result).nodes = (recordStep i c).nodes := by
  cases c with
  | head fuel before =>
    cases fifo : before.store.queue with
    | nil => simp [next,headSpec,queuePop,fifo] at h; subst result; rfl
    | cons id tail =>
      cases fuel with
      | zero => simp [next,headSpec,queuePop,fifo] at h
      | succ fuel =>
        by_cases late : i.deadline ≤ i.clock before.observations
        · simp [next,headSpec,queuePop,fifo,late] at h
          subst result
          rfl
        simp [next,headSpec,queuePop,fifo,late] at h
        cases selected : nodeAt (popped before tail).store id with
        | none => dsimp only [popped] at selected; simp [selected] at h
        | some node =>
          dsimp only [popped] at selected
          cases matchAt : queryBad q node.key with
          | none => simp [selected,matchAt] at h
          | some yes =>
            cases yes with
            | false =>
              cases labels : outgoing q node.key <;> simp [selected,matchAt,labels] at h
            | true =>
              cases found : SourceRelation.Search.sourceReconstruct (popped before tail).store id <;>
                dsimp only [popped] at found <;> simp [selected,matchAt,found] at h
              subst result
              rfl
  | edges fuel id letters before =>
    cases letters with
    | nil => cases h
    | cons a tail =>
      rw [next] at h
      split at h
      · cases h; rfl
      · obtain ⟨outcome,attempted,rest⟩ := Option.bind_eq_some_iff.mp h
        cases outcome with
        | duplicate | queued => cases rest
        | limit after =>
          cases rest
          unfold attempt at attempted
          cases selected : nodeAt (poll before).store id <;> simp [selected] at attempted
          rename_i node
          cases moved : step q i.profile node.key a <;> simp [moved] at attempted
          split at attempted
          · cases attempted
          · split at attempted <;> cases attempted
            rfl

def Forest (i : Input q) (row : Row) : Prop :=
  ∃ store : Store q, row.nodes = store.nodes.map (fun n => (keyData q n.key,n.incoming)) ∧
    RustSearchWitness.ParentWF store ∧ RustSearchWitness.EdgesExact q i.profile store

theorem live_forest (live : Live i j c) : Forest i (recordStep i c) := by
  cases c with
  | head fuel st =>
    obtain ⟨_,h,_⟩ := live
    exact ⟨st.store,rfl,h.ready.parents,h.ready.edges⟩
  | edges fuel id rest st =>
    obtain ⟨h,_⟩ := live
    exact ⟨st.store,rfl,h.ready.parents,h.ready.edges⟩

theorem halted_forest (ok : cut i pre = some (.inl result)) : Forest i (terminal i result) := by
  cases pre using List.reverseRecOn with
  | nil =>
    unfold cut at ok
    split at ok
    · obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp ok; cases bad
    · cases ok
  | append_singleton left last =>
    rw [cut_append] at ok
    obtain ⟨st,ran,closeAt⟩ := Option.bind_eq_some_iff.mp ok
    cases st with
    | inl => cases closeAt
    | inr current =>
      rw [feed] at closeAt
      split at closeAt
      · obtain ⟨t,advanced,done⟩ := Option.bind_eq_some_iff.mp closeAt
        cases done
        obtain ⟨store,exactNodes,props⟩ := live_forest (prefix_safe ran)
        exact ⟨store,(halt_nodes advanced).trans exactNodes,props⟩
      · cases closeAt

theorem all_forests (ok : check i rows = some result) (member : row ∈ rows) : Forest i row := by
  obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp member
  rcases at_cut ok with ⟨_,rfl,halt⟩ | ⟨_,_,live,rfl,_⟩
  · exact halted_forest halt
  · exact live_forest live

theorem reachable_node (ok : check i rows = some result) (member : row ∈ rows)
    {id : Nat} {key : KeyData} {incoming : Option (Nat × Scalar)}
    (cell : row.nodes[id]? = some (key,incoming)) :
    ∃ word actual, RustSearchWitness.execute q i.profile word = some actual ∧
      keyData q actual = key ∧ word.length ≤ id := by
  obtain ⟨store,image,parents,edges⟩ := all_forests ok member
  rw [image,List.getElem?_map] at cell
  obtain ⟨node,read,same⟩ := Option.map_eq_some_iff.mp cell
  obtain ⟨word,path,compute⟩ := reconstruct_path i.profile store parents edges id node read
  exact ⟨word,node.key,compute,(Prod.mk.inj same).1,
    (RustSearchWitness.reconstruct_length store parents id (List.getElem?_eq_some_iff.mp read).1 word path).1⟩

theorem parent_edge (ok : check i rows = some result) (member : row ∈ rows)
    {id : Nat} {key : KeyData} {a : Scalar}
    (cell : row.nodes[id]? = some (key,some (parent,a))) :
    parent < id ∧ ∃ old fresh incoming,
      row.nodes[parent]? = some (keyData q old,incoming) ∧
      step q i.profile old a = some fresh ∧ keyData q fresh = key := by
  obtain ⟨store,image,parents,edges⟩ := all_forests ok member
  rw [image,List.getElem?_map] at cell
  obtain ⟨node,read,same⟩ := Option.map_eq_some_iff.mp cell
  obtain ⟨actual,edge⟩ := Prod.mk.inj same
  have positive : 0 < id := by
    by_contra absent
    have root : id = 0 := by omega
    subst id
    rw [parents.root _ read] at edge
    cases edge
  obtain ⟨p,l,parentOf,earlier⟩ := parents.child _ node positive read
  cases Option.some.inj (parentOf.symm.trans edge)
  obtain ⟨old,previous,computed⟩ := edges.connected _ _ _ _ read edge
  refine ⟨earlier,old.key,node.key,old.incoming,?_,computed,actual⟩
  rw [image,List.getElem?_map,show store.nodes[parent]? = some old from previous]
  rfl

/-! Prefix determinism is local. No complete trace or emitter is
required to reject a replacement at a previously checked cut. -/

theorem feed_unique {a b : Step q} {other : List Row}
    (ok : feed i pre st = some a) (alternative : feed i other st = some b)
    (length : pre.length = other.length) : pre = other ∧ a = b := by
  induction pre generalizing other st with
  | nil =>
    have h : other = [] := by simpa using length.symm
    subst other
    exact ⟨rfl,Option.some.inj (ok.symm.trans alternative)⟩
  | cons r rs ih =>
    cases other with
    | nil => simp at length
    | cons r' rs' =>
      cases st with
      | inl => cases ok
      | inr cursor =>
        rw [feed] at ok alternative
        split at ok
        case isFalse => cases ok
        split at alternative
        case isFalse => cases alternative
        rename_i hx hy
        obtain ⟨u,firstStep,continuation⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨v,otherStep,remaining⟩ := Option.bind_eq_some_iff.mp alternative
        obtain rfl := Option.some.inj (firstStep.symm.trans otherStep)
        obtain ⟨rfl,rfl⟩ := ih continuation remaining (by simpa using length)
        exact ⟨by rw [hx,hy],rfl⟩

theorem cut_unique {a b : Step q} {other : List Row}
    (ok : cut i pre = some a) (alternative : cut i other = some b)
    (length : pre.length = other.length) : pre = other ∧ a = b := by
  unfold cut at ok alternative
  by_cases pos : 0 < i.cap
  · rw [ite_eq_left pos] at ok alternative
    obtain ⟨u,one,x⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,two,y⟩ := Option.bind_eq_some_iff.mp alternative
    obtain rfl := Option.some.inj (one.symm.trans two)
    exact feed_unique x y length
  · simp [pos] at ok

theorem wrong_row {alt : Row} (ok : check i (pre ++ row :: rest) = some result)
    (changed : alt ≠ row) : cut i (pre ++ [alt]) = none := by
  rw [cut_append]
  rcases at_cut ok with ⟨_,_,halt⟩ | ⟨c,atCursor,_,rfl,_⟩
  · rw [halt]; rfl
  · simp [atCursor,feed,changed]

theorem wrong_row_any_tail {alt : Row} (ok : check i (pre ++ row :: rest) = some result)
    (changed : alt ≠ row) (suffix : List Row) : check i (pre ++ alt :: suffix) = none := by
  apply reject_changed_trace ok
  intro h
  exact changed (List.cons.inj (List.append_cancel_left h)).1

theorem no_skip {mid : List Row} (ok : check i (pre ++ mid ++ rest) = some result)
    (omitted : mid ≠ []) : check i (pre ++ rest) = none := by
  apply reject_changed_trace ok
  intro h
  have equal := List.append_cancel_right h
  have size := congrArg List.length equal
  simp [omitted] at size

theorem no_splice {mid replacement : List Row}
    (ok : check i (pre ++ mid ++ rest) = some result) (changed : replacement ≠ mid) :
    check i (pre ++ replacement ++ rest) = none := by
  apply reject_changed_trace ok
  exact fun h => changed (List.append_cancel_left (List.append_cancel_right h))

theorem no_extension (ok : check i rows = some result) (extra : rest ≠ []) :
    check i (rows ++ rest) = none := by
  apply reject_changed_trace ok
  intro h
  exact extra (List.append_cancel_left (h.trans (List.append_nil rows).symm))

/-- An equally valid but later witness cannot replace the first one even
when the supplied prefix, counters and direction are all changed. -/
theorem no_later {word later : List Scalar} {tag : Option RustSearchFound.RelationTag}
    (ok : check i rows = some result) (found : result.reason = .found word)
    (different : later ≠ word) (claim : row.phase = .found later tag)
    (prefixRows : List Row) : check i (prefixRows ++ [row]) = none := by
  cases h : check i (prefixRows ++ [row]) with
  | none => rfl
  | some other =>
    have same := Option.some.inj ((check_sound h).2.1.symm.trans (check_sound ok).2.1)
    subst other
    rw [(terminal_cut h).1] at claim
    simp [terminal,found,snapshot] at claim
    exact (different claim.1.symm).elim


/-- The poll index minus the generated count recovers exactly the number
of popped heads. All earlier tests are false on the same node keys carried
by the current row. The FIFO has no holes or additional IDs. -/
theorem no_passed_acceptance (ok : check i (pre ++ row :: rest) = some result)
    (interiorRow : rest ≠ []) :
    let k := row.index - row.generated
    row.queue = List.range' k (row.nodes.length - k) ∧
      ∀ id < k, ∃ key incoming, row.nodes[id]? = some (keyData q key,incoming) ∧
        queryBad q key = some false := by
  have expose (s : State q) (p : Nat) (safe : Safe i s p) (passed : Passed s p)
      (phase : Phase) (elapsed : Option Nat) :
      let r := snapshot phase s elapsed
      let k := r.index - r.generated
      r.queue = List.range' k (r.nodes.length - k) ∧
        ∀ id < k, ∃ key incoming, r.nodes[id]? = some (keyData q key,incoming) ∧
          queryBad q key = some false := by
    simp only [snapshot,safe.polls,Nat.add_sub_cancel_left,List.length_map,List.getElem?_map]
    refine ⟨safe.fifo.2,?_⟩
    intro id lt
    obtain ⟨node,atNode,bad⟩ := passed id lt
    exact ⟨node.key,node.incoming,by rw [show s.store.nodes[id]? = some node from atNode]; rfl,bad⟩
  obtain ⟨cur,_,live,rfl,_⟩ := interior ok interiorRow
  cases cur with
  | head fuel s =>
    obtain ⟨p,h,_,_,before⟩ := live
    exact expose s p h before _ _
  | edges fuel id tail s =>
    obtain ⟨h,_,_,before,_⟩ := live
    exact expose s (id+1) h before _ _

/-- A local stop forces the entire remaining suffix. This also applies
to a pending capacity refusal or a deadline before a scalar attempt. -/
theorem first_stop (ok : check i (pre ++ row :: rest) = some result)
    (atCursor : cut i pre = some (.inr c)) {stop : Report q}
    (halt : next i c = some (.inl stop)) :
    row = recordStep i c ∧ rest = [terminal i stop] ∧ stop = result := by
  rcases at_cut ok with ⟨_,_,atHalt⟩ | ⟨cur,atState,_,rfl,_,tail⟩
  · rw [atCursor] at atHalt
    cases atHalt
  · cases Option.some.inj (atState.symm.trans atCursor)
    rw [halt,Option.bind_some,close] at tail
    split at tail
    · rename_i shape
      exact ⟨rfl,shape,Option.some.inj tail⟩
    · cases tail

end RegexRel.RelationEvidence.PrefixIntegrity
