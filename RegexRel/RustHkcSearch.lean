module

public import RegexRel.HKCDiscoveryComplete

@[expose] public section

namespace RegexRel.RustHkcSearch

open HKC HKCClosureComplete HKCDiscoveryComplete
open RustSearchOrder

variable {σ : Type} [DecidableEq σ] [Fintype σ]

abbrev Node (σ : Type) := RustDerivativeSearch.Fifo.Node (Pair σ)

def root (initial : Pair σ) : Node σ := ⟨initial,none,[]⟩

def child (N : FinNFA Scalar σ) (i : Nat) (n : Node σ) (c : Scalar) : Node σ :=
  ⟨successor N n.key c,some (i,c),n.word ++ [c]⟩

structure State (σ : Type) where
  done : List (Node σ)
  todo : List (Node σ)
  equations : List (Node σ)
  generated : Nat

def State.arena (s : State σ) : List (Node σ) := s.done ++ s.todo

def State.relation (s : State σ) : Relation σ := s.equations.map (·.key)

def initialState (initial : Pair σ) : State σ := ⟨[],[root initial],[],0⟩

def children (N : FinNFA Scalar σ) (letters : List Scalar) (s : State σ) (n : Node σ) : List (Node σ) :=
  letters.map (child N s.done.length n)

def skipped (s : State σ) (n : Node σ) (todo : List (Node σ)) : State σ :=
  ⟨s.done ++ [n],todo,s.equations,s.generated⟩

def extended (N : FinNFA Scalar σ) (letters : List Scalar) (s : State σ)
    (n : Node σ) (todo : List (Node σ)) : State σ :=
  ⟨s.done ++ [n],todo ++ children N letters s n,s.equations ++ [n],s.generated + letters.length⟩

inductive Status (σ : Type) where
  | found (id : Nat) (node : Node σ)
  | exhausted
  | timeout
  | stateLimit
  | fuelLimit

structure Report (σ : Type) where
  status : Status σ
  state : State σ

def drive (N : FinNFA Scalar σ) (letters : List Scalar) (limits : SourceLimits) :
    Nat → State σ → Report σ
  | fuel,s =>
    match s.todo with
    | [] => ⟨.exhausted,s⟩
    | n :: todo =>
      if limits.deadline ≤ limits.sample s.done.length then ⟨.timeout,s⟩
      else if limits.cap < s.arena.length then ⟨.stateLimit,s⟩
      else match fuel with
      | 0 => ⟨.fuelLimit,s⟩
      | gas+1 =>
        if sourceClosure s.relation n.key.1 = sourceClosure s.relation n.key.2 then
          drive N letters limits gas (skipped s n todo)
        else if N.acceptSet n.key.1 ≠ N.acceptSet n.key.2 then ⟨.found s.done.length n,s⟩
        else drive N letters limits gas (extended N letters s n todo)

def erase (r : Report σ) : SourceResult σ :=
  let slots := r.state.arena.length
  match r.status with
  | .found _ node => .mismatch node.key slots
  | .exhausted => .exhausted r.state.relation slots
  | .timeout => .timeout slots
  | .stateLimit => .stateLimit slots
  | .fuelLimit => .fuelLimit slots

theorem erases_to_source (N : FinNFA Scalar σ) (letters : List Scalar) (limits : SourceLimits)
    (fuel : Nat) (s : State σ) :
    erase (drive N letters limits fuel s) =
      sourceRun N letters limits fuel s.done.length (s.todo.map (·.key)) s.relation := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨done,todo,rel,generated⟩
    cases todo with
    | nil => simp [drive,erase,sourceRun,State.arena]
    | cons n ns =>
      simp only [List.map_cons]
      rw [drive,sourceRun]
      simp only [State.arena,List.length_append,List.length_cons,List.length_map]
      by_cases late : limits.deadline ≤ limits.sample done.length
      · rw [ite_eq_left late,ite_eq_left late]; simp [erase,State.arena]
      · rw [ite_eq_right late,ite_eq_right late]
        by_cases full : limits.cap < done.length + (ns.length + 1)
        · rw [ite_eq_left full,ite_eq_left full]; simp [erase,State.arena]
        · rw [ite_eq_right full,ite_eq_right full]; simp [erase,State.arena]
  | succ gas ih =>
    rcases s with ⟨done,todo,rel,generated⟩
    cases todo with
    | nil => simp [drive,erase,sourceRun,State.arena]
    | cons n ns =>
      simp only [List.map_cons]
      rw [drive,sourceRun]
      simp only [State.arena,List.length_append,List.length_cons,List.length_map]
      by_cases late : limits.deadline ≤ limits.sample done.length
      · rw [ite_eq_left late,ite_eq_left late]; simp [erase,State.arena]
      · rw [ite_eq_right late,ite_eq_right late]
        by_cases full : limits.cap < done.length + (ns.length + 1)
        · rw [ite_eq_left full,ite_eq_left full]; simp [erase,State.arena]
        · rw [ite_eq_right full,ite_eq_right full]
          split
          · rw [ih]
            simp [skipped,State.relation]
          · split
            · simp [erase,State.arena]
            · rw [ih]
              simp [extended,State.relation,List.map_append,children,enqueue,List.map_map,
                Function.comp_def,child]

def Earlier (u v : List Scalar) : Prop := Shortlex u v ∧ u ≠ v

private theorem children_earlier {u v : List Scalar} (h : Earlier u v) (c d : Scalar) :
    Earlier (u ++ [c]) (v ++ [d]) :=
  ⟨ordered_children h.1 h.2 _ _,fun eq => h.2 (List.append_inj_left' eq rfl)⟩

private theorem siblings_earlier (u : List Scalar) (c d : Scalar) (h : c.val < d.val) :
    Earlier (u ++ [c]) (u ++ [d]) :=
  ⟨siblings_in_order u c d h.le,fun eq => by
    have same := List.append_inj_right eq (rfl : u.length = u.length)
    exact (Nat.ne_of_lt h) (congrArg Subtype.val (List.singleton_inj.mp same))⟩

private theorem nil_earlier (u : List Scalar) (c : Scalar) : Earlier [] (u ++ [c]) :=
  ⟨WordOrder.nil_le _,fun eq => by have len := congrArg List.length eq; simp at len⟩

def Links (s : State σ) : Prop :=
  ∀ n ∈ s.arena,
    match n.parent with
    | none => n.word = []
    | some (i,c) => ∃ p, s.done[i]? = some p ∧ n.word = p.word ++ [c]

def KeyAt (N : FinNFA Scalar σ) (initial : Pair σ) (n : Node σ) : Prop :=
  n.key = (N.toMachine.runFrom initial.1 n.word,N.toMachine.runFrom initial.2 n.word)

def Diff (N : FinNFA Scalar σ) (p : Pair σ) (suffix : List Scalar) : Prop :=
  ¬ (N.AcceptsSet p.1 suffix ↔ N.AcceptsSet p.2 suffix)

def Route (N : FinNFA Scalar σ) (equations : List (Node σ)) (n : Node σ) : Prop :=
  ∀ w, Diff N n.key w → ∃ e ∈ equations, Shortlex e.word n.word ∧ Diff N e.key w

def slotBound (cap fanout : Nat) : Nat := max 1 (cap + fanout)

structure Ready (N : FinNFA Scalar σ) (letters : List Scalar) (cap : Nat)
    (initial : Pair σ) (s : State σ) : Prop where
  starts : root initial ∈ s.arena
  keys : ∀ n ∈ s.arena, KeyAt N initial n
  links : Links s
  fifo : s.arena.Pairwise (fun u v => Earlier u.word v.word)
  expanded : ∀ n ∈ s.equations, n ∈ s.done ∧ ∀ c ∈ letters,
    ∃ k ∈ s.arena, k.key = successor N n.key c ∧ k.word = n.word ++ [c]
  prior : ∀ n ∈ s.done, N.acceptSet n.key.1 = N.acceptSet n.key.2 ∧ Route N s.equations n
  count : s.arena.length = s.generated + 1
  slots : s.arena.length ≤ slotBound cap letters.length

omit [Fintype σ] in
theorem ready_initial (N : FinNFA Scalar σ) (letters : List Scalar) (cap : Nat) (initial : Pair σ) :
    Ready N letters cap initial (initialState initial) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [initialState,State.arena,root,KeyAt,Machine.runFrom,Links,slotBound]

omit [DecidableEq σ] [Fintype σ] in
private theorem found_in_old {s : State σ} {n : Node σ} {ns : List (Node σ)}
    (head : s.todo = n :: ns) : n ∈ s.arena :=
  List.mem_append_right _ (head ▸ List.mem_cons_self)

omit [DecidableEq σ] [Fintype σ] in
private theorem done_before {s : State σ} {n p : Node σ} {ns : List (Node σ)}
    (head : s.todo = n :: ns) (ordered : s.arena.Pairwise (fun u v => Earlier u.word v.word))
    (past : p ∈ s.done) : Earlier p.word n.word :=
  (List.pairwise_append.mp ordered).2.2 p past n (head ▸ List.mem_cons_self)

theorem route_equation (N : FinNFA Scalar σ) {s : State σ} {n : Node σ} {ns : List (Node σ)}
    (head : s.todo = n :: ns) (ordered : s.arena.Pairwise (fun u v => Earlier u.word v.word))
    (recorded : ∀ q ∈ s.equations, q ∈ s.done)
    (same : sourceClosure s.relation n.key.1 = sourceClosure s.relation n.key.2) :
    Route N s.equations n := by
  classical
  intro w mismatch
  by_contra! none
  apply mismatch
  have generate := (source_congruent_iff s.relation _ _).mp same
  have evidence := (congruent_iff_generated s.relation _ _ (Fintype.card σ) (Nat.le_refl _)).mpr generate
  apply congruent_sound N (Fintype.card σ) s.relation _ _ w _ evidence
  intro pair hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact of_not_not (none q hq (done_before head ordered (recorded q hq)).1)

omit [DecidableEq σ] [Fintype σ] in
theorem route_empty_agrees (N : FinNFA Scalar σ) (equations : List (Node σ)) (n : Node σ)
    (route : Route N equations n)
    (safe : ∀ q ∈ equations, N.acceptSet q.key.1 = N.acceptSet q.key.2) :
    N.acceptSet n.key.1 = N.acceptSet n.key.2 := by
  by_contra wrong
  have diff : Diff N n.key [] := by
    intro h
    apply wrong
    exact Bool.eq_iff_iff.mpr ((N.acceptsSet_nil _).symm.trans (h.trans (N.acceptsSet_nil _)))
  obtain ⟨q,hq,_,notSame⟩ := route [] diff
  apply notSame
  rw [N.acceptsSet_nil,N.acceptsSet_nil,safe q hq]

omit [Fintype σ] in
theorem skipped_ready (N : FinNFA Scalar σ) (letters : List Scalar) (cap : Nat)
    (initial : Pair σ) (s : State σ) (n : Node σ) (ns : List (Node σ))
    (head : s.todo = n :: ns) (ready : Ready N letters cap initial s) (route : Route N s.equations n) :
    Ready N letters cap initial (skipped s n ns) := by
  have all : (skipped s n ns).arena = s.arena := by simp [skipped,State.arena,head,List.append_assoc]
  refine ⟨all.symm ▸ ready.starts,fun q h => ready.keys q (all ▸ h),?_,
    all.symm ▸ ready.fifo,?_,?_,
    all.symm ▸ ready.count,all.symm ▸ ready.slots⟩
  · intro q h
    have linked := ready.links q (all ▸ h)
    cases parent : q.parent with
    | none => simpa only [parent] using linked
    | some pair =>
      obtain ⟨i,c⟩ := pair
      simp only [parent] at linked
      obtain ⟨p,hp,word⟩ := linked
      exact ⟨p,by
        change (s.done ++ [n])[i]? = some p
        rw [List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt hp),hp],word⟩
  · intro p hp
    obtain ⟨done,edges⟩ := ready.expanded p hp
    exact ⟨List.mem_append_left _ done,fun c hc => by simpa only [all] using edges c hc⟩
  · intro q hq
    rcases List.mem_append.mp hq with past | current
    · exact ready.prior q past
    · have eq := List.mem_singleton.mp current
      subst q
      exact ⟨route_empty_agrees N _ n route (fun q h => (ready.prior q (ready.expanded q h).1).1),route⟩

omit [Fintype σ] in
private theorem key_child (N : FinNFA Scalar σ) (initial : Pair σ) (i : Nat)
    (n : Node σ) (c : Scalar) (parent : KeyAt N initial n) :
    KeyAt N initial (child N i n c) := by
  change successor N n.key c = _
  rw [show n.key = _ from parent]
  simp [child,successor,Machine.runFrom_append,Machine.runFrom,FinNFA.toMachine]

omit [Fintype σ] in
theorem extended_ready (N : FinNFA Scalar σ) (letters : List Scalar) (cap : Nat)
    (sorted : letters.Pairwise (fun a b => a.val < b.val)) (initial : Pair σ)
    (s : State σ) (n : Node σ) (ns : List (Node σ)) (head : s.todo = n :: ns)
    (ready : Ready N letters cap initial s) (room : s.arena.length ≤ cap)
    (accept : N.acceptSet n.key.1 = N.acceptSet n.key.2) :
    Ready N letters cap initial (extended N letters s n ns) := by
  let kids := children N letters s n
  let next := extended N letters s n ns
  have all : next.arena = s.arena ++ kids := by
    simp [next,extended,State.arena,head,List.append_assoc,kids]
  have parentSeen := found_in_old head
  have old (q : Node σ) (h : q ∈ s.arena) : q ∈ next.arena :=
    all.symm ▸ List.mem_append_left _ h
  have new (q : Node σ) (h : q ∈ kids) : q ∈ next.arena :=
    all.symm ▸ List.mem_append_right _ h
  refine ⟨old _ ready.starts,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q h
    rw [all] at h
    rcases List.mem_append.mp h with older | current
    · exact ready.keys q older
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp current
      exact key_child N initial _ n c (ready.keys n parentSeen)
  · intro q h
    rw [all] at h
    rcases List.mem_append.mp h with older | current
    · have linked := ready.links q older
      cases parent : q.parent with
      | none => simpa only [parent] using linked
      | some pair =>
        obtain ⟨i,c⟩ := pair
        simp only [parent] at linked
        obtain ⟨p,hp,word⟩ := linked
        exact ⟨p,by
          change (s.done ++ [n])[i]? = some p
          rw [List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt hp),hp],word⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp current
      change ∃ p, (s.done ++ [n])[s.done.length]? = some p ∧ _
      exact ⟨n,by simp,rfl⟩
  · rw [all,List.pairwise_append]
    refine ⟨ready.fifo,?_ ,?_⟩
    · exact List.pairwise_map.mpr (sorted.imp (fun h => siblings_earlier n.word _ _ h))
    · intro before hb after ha
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      have link := ready.links before hb
      cases parent : before.parent with
      | none =>
        rw [parent] at link
        change Earlier before.word (n.word ++ [c])
        rw [link]
        exact nil_earlier _ _
      | some p =>
        obtain ⟨i,b⟩ := p
        rw [parent] at link
        obtain ⟨q,hq,word⟩ := link
        change Earlier before.word (n.word ++ [c])
        rw [word]
        exact children_earlier (done_before head ready.fifo (List.mem_of_getElem? hq)) b c
  · intro p hp
    rcases List.mem_append.mp hp with past | current
    · obtain ⟨processed,edges⟩ := ready.expanded p past
      exact ⟨List.mem_append_left _ processed,fun c hc => by
        obtain ⟨q,hq,key,word⟩ := edges c hc
        exact ⟨q,old q hq,key,word⟩⟩
    · have eq := List.mem_singleton.mp current
      subst p
      exact ⟨List.mem_append_right _ List.mem_cons_self,fun c hc =>
        ⟨child N s.done.length n c,new _ (List.mem_map.mpr ⟨c,hc,rfl⟩),rfl,rfl⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with past | current
    · obtain ⟨same,route⟩ := ready.prior p past
      exact ⟨same,fun w h => by
        obtain ⟨e,he,earlier,bad⟩ := route w h
        exact ⟨e,List.mem_append_left _ he,earlier,bad⟩⟩
    · have eq := List.mem_singleton.mp current
      subst p
      exact ⟨accept,fun w h =>
        ⟨n,List.mem_append_right _ List.mem_cons_self,WordOrder.refl _,h⟩⟩
  · have size : kids.length = letters.length := List.length_map _
    change next.arena.length = s.generated + letters.length + 1
    rw [all,List.length_append,ready.count,size]
    omega
  · have size : kids.length = letters.length := List.length_map _
    rw [all,List.length_append,size]
    exact (Nat.add_le_add_right room _).trans (Nat.le_max_right _ _)

def Cut (w : Option (List Scalar)) (u : List Scalar) : Prop :=
  match w with
  | none => True
  | some word => ¬ Shortlex word u

private theorem cut_down (cutoff : Option (List Scalar)) {u v : List Scalar}
    (order : Shortlex u v) (inside : Cut cutoff v) : Cut cutoff u := by
  cases cutoff with
  | none => trivial
  | some w => exact fun h => inside (h.trans order)

private theorem prefix_before (w tail : List Scalar) : Shortlex w (w ++ tail) := by
  simpa [Shortlex,scalars] using WordOrder.append (WordOrder.refl (scalars w)) (WordOrder.nil_le (scalars tail))

omit [DecidableEq σ] [Fintype σ] in
theorem diff_nil (N : FinNFA Scalar σ) (p : Pair σ) :
    Diff N p [] ↔ N.acceptSet p.1 ≠ N.acceptSet p.2 := by
  unfold Diff
  rw [N.acceptsSet_nil,N.acceptsSet_nil,← Bool.eq_iff_iff]

omit [Fintype σ] in
theorem diff_next (N : FinNFA Scalar σ) (p : Pair σ) (c : Scalar) (w : List Scalar) :
    Diff N p (c :: w) ↔ Diff N (successor N p c) w := by
  simp only [Diff,N.acceptsSet_cons,successor]

omit [Fintype σ] in
theorem prior_clear (N : FinNFA Scalar σ) (letters : List Scalar) (cap : Nat) (initial : Pair σ)
    (s : State σ) (ready : Ready N letters cap initial s) (cutoff : Option (List Scalar))
    (queuedAfter : ∀ n ∈ s.todo, ¬ Cut cutoff n.word) (word : List Scalar)
    (legal : ∀ c ∈ word, c ∈ letters) (earlier : Cut cutoff word) :
    ¬ Diff N initial word := by
  have rejects (suffix : List Scalar) (legal : ∀ c ∈ suffix, c ∈ letters) :
      ∀ n ∈ s.done, Cut cutoff (n.word ++ suffix) → ¬ Diff N n.key suffix := by
    induction suffix with
    | nil =>
        intro n hn _ bad
        exact (diff_nil N n.key).mp bad (ready.prior n hn).1
    | cons c tail ih =>
        intro n hn inside bad
        obtain ⟨e,he,order,problem⟩ := (ready.prior n hn).2 (c :: tail) bad
        obtain ⟨k,hk,key,word⟩ := (ready.expanded e he).2 c (legal c List.mem_cons_self)
        have extension := continuation_order order (c :: tail)
        have childEarlier : Cut cutoff (k.word ++ tail) := by
          rw [word,List.append_assoc,List.singleton_append]
          exact cut_down cutoff extension inside
        rcases List.mem_append.mp hk with done | later
        · apply ih (fun c hc => legal c (List.mem_cons_of_mem _ hc)) k done childEarlier
          rw [key]
          exact (diff_next N e.key c tail).mp problem
        · exact queuedAfter k later (cut_down cutoff (prefix_before k.word tail) childEarlier)
  rcases List.mem_append.mp ready.starts with past | waiting
  · exact rejects word legal (root initial) past earlier
  · exact False.elim (queuedAfter _ waiting (cut_down cutoff (WordOrder.nil_le _) earlier))

def OrderedCover (N : FinNFA Scalar σ) (letters : List Scalar) : Prop :=
  ∀ c, (∃ r ∈ letters, r.val ≤ c.val ∧ ∀ s, N.post s c = N.post s r) ∨ ∀ s, N.post s c = ∅

omit [Fintype σ] in
theorem simplify_witness (N : FinNFA Scalar σ) (letters : List Scalar)
    (cover : OrderedCover N letters) (p : Pair σ) (word : List Scalar) (difference : Diff N p word) :
    ∃ w, (∀ c ∈ w, c ∈ letters) ∧ Shortlex w word ∧ Diff N p w := by
  induction word generalizing p with
  | nil => exact ⟨[],fun _ h => False.elim (List.not_mem_nil h),WordOrder.refl _,difference⟩
  | cons c tail ih =>
    have next := (diff_next N p c tail).mp difference
    rcases cover c with ⟨r,hr,earlier,same⟩ | dead
    · have eq : successor N p c = successor N p r := by
        simp only [successor,same]
      obtain ⟨v,hv,covers,still⟩ := ih _ (eq ▸ next)
      refine ⟨r :: v,fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ hr) (hv b),?_,
        (diff_next N p r v).mpr still⟩
      exact WordOrder.append ((WordOrder.singleton_iff r.val c.val).mpr earlier) covers
    · exfalso
      apply next
      simp only [successor,dead]

omit [Fintype σ] in
theorem diff_after_prefix (N : FinNFA Scalar σ) (p : Pair σ) (stem suffix : List Scalar) :
    Diff N p (stem ++ suffix) ↔
      Diff N (N.toMachine.runFrom p.1 stem,N.toMachine.runFrom p.2 stem) suffix := by
  induction stem generalizing p with
  | nil => cases p; rfl
  | cons c cs ih => exact (diff_next N p c (cs ++ suffix)).trans (ih (successor N p c))

omit [DecidableEq σ] [Fintype σ] in
theorem reconstruct_linked (s : State σ) (linked : Links s) (fuel i : Nat) (n : Node σ)
    (atNode : s.arena[i]? = some n) (within : n.word.length < fuel) :
    RustDerivativeSearch.Fifo.reconstruct ⟨s.arena,0,0,0⟩ fuel i = some n.word := by
  induction fuel generalizing i n with
  | zero => omega
  | succ gas ih =>
    have link := linked n (List.mem_of_getElem? atNode)
    cases par : n.parent with
    | none =>
      rw [par] at link
      simp [RustDerivativeSearch.Fifo.reconstruct,atNode,par,link]
    | some pair =>
      obtain ⟨p,c⟩ := pair
      rw [par] at link
      obtain ⟨parent,hp,word⟩ := link
      have inArena : s.arena[p]? = some parent := by
        unfold State.arena
        rw [List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt hp),hp]
      have small : parent.word.length < gas := by
        have len : n.word.length = parent.word.length + 1 := by simp [word]
        omega
      have pre := ih p parent inArena small
      simp [RustDerivativeSearch.Fifo.reconstruct,atNode,par,pre,word]

def StatusSpec (N : FinNFA Scalar σ) (initial : Pair σ) (limits : SourceLimits)
    (report : Report σ) : Prop :=
  let s := report.state
  match report.status with
  | .found id n =>
      s.arena[id]? = some n ∧
      RustDerivativeSearch.Fifo.reconstruct ⟨s.arena,0,0,0⟩ (n.word.length+1) id = some n.word ∧
      Diff N initial n.word ∧ ∀ w, Diff N initial w → Shortlex n.word w
  | .exhausted => Agree N initial
  | .timeout => s.todo ≠ [] ∧ limits.deadline ≤ limits.sample s.done.length
  | .stateLimit => s.todo ≠ [] ∧ limits.sample s.done.length < limits.deadline ∧ limits.cap < s.arena.length
  | .fuelLimit => True

omit [Fintype σ] in
private theorem found_spec (N : FinNFA Scalar σ) (letters : List Scalar)
    (covered : OrderedCover N letters) (limits : SourceLimits) (initial : Pair σ)
    (s : State σ) (n : Node σ) (ns : List (Node σ)) (head : s.todo = n :: ns)
    (ready : Ready N letters limits.cap initial s) (bad : N.acceptSet n.key.1 ≠ N.acceptSet n.key.2) :
    StatusSpec N initial limits ⟨.found s.done.length n,s⟩ := by
  have index : s.arena[s.done.length]? = some n := by simp [State.arena,head]
  have support := ready.keys n (found_in_old head)
  have real : Diff N initial n.word := by
    have path := diff_after_prefix N initial n.word []
    rw [List.append_nil,← support] at path
    exact path.mpr ((diff_nil N n.key).mpr bad)
  refine ⟨index,reconstruct_linked s ready.links _ _ n index (by omega),real,?_⟩
  intro w diff
  by_contra earlier
  obtain ⟨reps,legal,le,hit⟩ := simplify_witness N letters covered initial w diff
  have inside : Cut (some n.word) reps := cut_down _ le earlier
  have blocked (p : Node σ) (hp : p ∈ s.todo) : ¬ Cut (some n.word) p.word := by
    have tail := (List.pairwise_append.mp ready.fifo).2.1
    rw [head] at hp tail
    intro old
    rcases List.mem_cons.mp hp with rfl | later
    · exact old (WordOrder.refl _)
    · exact old ((List.pairwise_cons.mp tail).1 p later).1
  exact (prior_clear N letters limits.cap initial s ready _ blocked reps legal inside) hit

omit [Fintype σ] in
private theorem exhausted_spec (N : FinNFA Scalar σ) (letters : List Scalar)
    (covered : OrderedCover N letters) (limits : SourceLimits) (initial : Pair σ)
    (s : State σ) (empty : s.todo = []) (ready : Ready N letters limits.cap initial s) :
    StatusSpec N initial limits ⟨.exhausted,s⟩ := by
  intro w
  by_contra bad
  obtain ⟨reps,legal,_,hit⟩ := simplify_witness N letters covered initial w bad
  exact (prior_clear N letters limits.cap initial s ready none
    (fun n h => False.elim (List.not_mem_nil (empty ▸ h))) reps legal trivial) hit

theorem drive_verified (N : FinNFA Scalar σ) (letters : List Scalar)
    (sorted : letters.Pairwise (fun a b => a.val < b.val)) (covered : OrderedCover N letters)
    (limits : SourceLimits) (initial : Pair σ) (fuel : Nat) (s : State σ)
    (ready : Ready N letters limits.cap initial s) :
    let out := drive N letters limits fuel s
    Ready N letters limits.cap initial out.state ∧ StatusSpec N initial limits out := by
  induction fuel generalizing s with
  | zero =>
    rw [drive]
    cases head : s.todo with
    | nil => exact ⟨ready,exhausted_spec N letters covered limits initial s head ready⟩
    | cons n ns =>
      dsimp only
      have waiting : s.todo ≠ [] := by simp [head]
      by_cases expired : limits.deadline ≤ limits.sample s.done.length
      · rw [ite_eq_left expired]
        exact ⟨ready,waiting,expired⟩
      · rw [ite_eq_right expired]
        by_cases full : limits.cap < s.arena.length
        · rw [ite_eq_left full]
          exact ⟨ready,waiting,Nat.lt_of_not_ge expired,full⟩
        · rw [ite_eq_right full]
          exact ⟨ready,trivial⟩
  | succ gas ih =>
    rw [drive]
    cases head : s.todo with
    | nil => exact ⟨ready,exhausted_spec N letters covered limits initial s head ready⟩
    | cons n ns =>
      dsimp only
      have waiting : s.todo ≠ [] := by simp [head]
      by_cases expired : limits.deadline ≤ limits.sample s.done.length
      · rw [ite_eq_left expired]
        exact ⟨ready,waiting,expired⟩
      · rw [ite_eq_right expired]
        by_cases full : limits.cap < s.arena.length
        · rw [ite_eq_left full]
          exact ⟨ready,waiting,Nat.lt_of_not_ge expired,full⟩
        · rw [ite_eq_right full]
          by_cases same : sourceClosure s.relation n.key.1 = sourceClosure s.relation n.key.2
          · rw [ite_eq_left same]
            have route := route_equation N head ready.fifo (fun q h => (ready.expanded q h).1) same
            exact ih _ (skipped_ready N letters limits.cap initial s n ns head ready route)
          · rw [ite_eq_right same]
            by_cases different : N.acceptSet n.key.1 ≠ N.acceptSet n.key.2
            · rw [ite_eq_left different]
              exact ⟨ready,found_spec N letters covered limits initial s n ns head ready different⟩
            · rw [ite_eq_right different]
              exact ih _ (extended_ready N letters limits.cap sorted initial s n ns head ready
                (Nat.le_of_not_gt full) (of_not_not different))

theorem witness_and_resource_contract (N : FinNFA Scalar σ) (letters : List Scalar)
    (sorted : letters.Pairwise (fun a b => a.val < b.val)) (covered : OrderedCover N letters)
    (limits : SourceLimits) (initial : Pair σ) (fuel : Nat) :
    let out := drive N letters limits fuel (initialState initial)
    StatusSpec N initial limits out ∧ out.state.arena.length = out.state.generated + 1 ∧
      out.state.arena.length ≤ slotBound limits.cap letters.length := by
  obtain ⟨proof,sound⟩ :=
    drive_verified N letters sorted covered limits initial fuel _
      (ready_initial N letters limits.cap initial)
  exact ⟨sound,proof.count,proof.slots⟩

theorem representatives_strict (sets : List (List Interval)) :
    (RustDerivativeSearch.symbolic sets).Pairwise (fun a b => a.val < b.val) := by
  unfold RustDerivativeSearch.symbolic
  apply (Finset.sortedLT_sort (RustIntervals.boundaries sets)).pairwise.filterMap
  intro a b before x hx y hy
  have selected (n : Nat) (c : Scalar)
      (got : (if h : IsScalar n then
        if sets.any (fun labels => RustResidualAlgebra.Reg.label labels ⟨n,h⟩) then
          some ⟨n,h⟩ else none else none) = some c) : n = c.val := by
    split at got
    next h =>
      split at got
      · exact congrArg Subtype.val (Option.some.inj got)
      · cases got
    next => cases got
  rw [← selected a x hx,← selected b y hy]
  exact before

theorem production_witness_and_resource_contract
    {ra rb : RustNfaArena.Resources} {a b : RustNfaArena.Nfa}
    (awf : RustNfaArena.NfaWF ra a) (bwf : RustNfaArena.NfaWF rb b)
    (inclusion : Bool) (limits : SourceLimits) (fuel : Nat) :
    let A := RustAntichainInclusion.preparedMachine a
    let B := RustAntichainInclusion.preparedMachine b
    let N := combined A B
    let input := initialPair A B inclusion
    let labels := RustAntichainInclusion.sourceLabels a ++ RustAntichainInclusion.sourceLabels b
    let letters := RustDerivativeSearch.symbolic labels
    let out := drive N letters limits fuel (initialState input)
    StatusSpec N input limits out ∧ out.state.arena.length = out.state.generated + 1 ∧
      out.state.arena.length ≤ slotBound limits.cap letters.length :=
  witness_and_resource_contract _ _ (representatives_strict _)
    (source_cover_letter awf bwf) limits _ fuel

end RegexRel.RustHkcSearch
