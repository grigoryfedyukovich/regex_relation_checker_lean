module

public import RegexRel.AntichainComplete

@[expose] public section

namespace RegexRel.RustAntichainInclusion

open RustSearchOrder (Shortlex scalars)

variable {σ τ : Type} [LinearOrder σ] [DecidableEq τ]

/-- Ghost payload connects each retained left path target the one right subset
of its word. Arena addresses and incoming labels remain explicit. -/
structure Node (σ τ : Type) where
  left : σ
  right : Finset τ
  word : List Scalar
  parent : Option (Nat × Scalar)
  deriving DecidableEq

structure Group (σ τ : Type) where
  word : List Scalar
  right : Finset τ
  lefts : List (Nat × σ)

def located (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (n : Node σ τ) : Prop :=
  n.left ∈ A.toMachine.runFrom A.start n.word ∧
    n.right = B.toMachine.runFrom B.start n.word

def groupSound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (arena : List (Node σ τ)) (g : Group σ τ) : Prop :=
  ∀ row ∈ g.lefts, ∃ node : Node σ τ,
    arena[row.1]? = some node ∧ node.left = row.2 ∧
    node.word = g.word ∧ node.right = g.right ∧ located A B node

def extend (B : FinNFA Scalar τ) (g : Group σ τ) (c : Scalar)
    (row : Nat × σ) (target : σ) : Node σ τ :=
  ⟨target,B.post g.right c,g.word ++ [c],some (row.1,c)⟩

theorem located_extend (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (arena : List (Node σ τ)) (group : Group σ τ) (valid : groupSound A B arena group)
    (row : Nat × σ) (present : row ∈ group.lefts) (c : Scalar) (target : σ)
    (step : target ∈ A.step row.2 c) :
    located A B (extend B group c row target) := by
  obtain ⟨p,_,ql,pw,pr,reach,sub⟩ := valid row present
  have lp : row.2 ∈ A.toMachine.runFrom A.start group.word := ql ▸ pw ▸ reach
  have rp : group.right = B.toMachine.runFrom B.start group.word := pr ▸ pw ▸ sub
  refine ⟨?_,?_⟩
  · change target ∈ A.toMachine.runFrom A.start (group.word ++ [c])
    rw [AntichainComplete.right_after_append]
    exact Finset.mem_biUnion.mpr ⟨row.2,lp,step⟩
  · change B.post group.right c = B.toMachine.runFrom B.start (group.word ++ [c])
    rw [AntichainComplete.right_after_append,rp]

def candidates (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (g : Group σ τ) (c : Scalar) : List (Node σ τ) :=
  g.lefts.flatMap (fun row =>
    ((A.step row.2 c).sort (· ≤ ·)).map (extend B g c row))

def layerCandidates (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (letters : List Scalar)
    (groups : List (Group σ τ)) : List (Node σ τ) :=
  groups.flatMap (fun g => letters.flatMap (candidates A B g))

theorem candidate_shape (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (g : Group σ τ) (c : Scalar) (n : Node σ τ) :
    n ∈ candidates A B g c ↔
      ∃ row ∈ g.lefts, ∃ q ∈ A.step row.2 c, n = extend B g c row q := by
  simp only [candidates,List.mem_flatMap,List.mem_map,Finset.mem_sort,eq_comm]

theorem candidate_support (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (arena : List (Node σ τ)) (g : Group σ τ) (valid : groupSound A B arena g)
    (c : Scalar) (n : Node σ τ) (h : n ∈ candidates A B g c) :
    located A B n ∧ n.word = g.word ++ [c] := by
  obtain ⟨row,hr,q,hq,rfl⟩ := (candidate_shape A B g c n).mp h
  exact ⟨located_extend A B arena g valid row hr c q hq,rfl⟩

private theorem pairwise_flat {X Y : Type} (r : X → X → Prop) (s : Y → Y → Prop)
    (f : X → List Y) (xs : List X) (hx : xs.Pairwise r)
    (inside : ∀ x ∈ xs, (f x).Pairwise s)
    (across : ∀ x y, r x y → ∀ a ∈ f x, ∀ b ∈ f y, s a b) :
    (xs.flatMap f).Pairwise s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨left,right⟩ := List.pairwise_cons.mp hx
      rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      refine ⟨inside x List.mem_cons_self,ih right (fun q hq => inside q (List.mem_cons_of_mem _ hq)),?_⟩
      intro a ha b hb
      obtain ⟨y,hy,member⟩ := List.mem_flatMap.mp hb
      exact across x y (left y hy) a ha b member

theorem groupLetters_ordered (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (g : Group σ τ) (letters : List Scalar) (ordered : letters.Pairwise (fun x y => x.val ≤ y.val)) :
    (letters.flatMap (candidates A B g)).Pairwise (fun x y => Shortlex x.word y.word) := by
  apply pairwise_flat _ _ _ _ ordered
  · intro x _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    have left := (candidate_shape A B g x _).mp (List.getElem_mem hi)
    have right := (candidate_shape A B g x _).mp (List.getElem_mem hj)
    obtain ⟨a,_,q,_,ha⟩ := left
    obtain ⟨b,_,t,_,hb⟩ := right
    rw [ha,hb]
    exact WordOrder.refl _
  · intro x y xy a ha b hb
    obtain ⟨p,_,q,_,rfl⟩ := (candidate_shape A B g x a).mp ha
    obtain ⟨u,_,v,_,rfl⟩ := (candidate_shape A B g y b).mp hb
    exact RustSearchOrder.siblings_in_order g.word x y xy

/-- Loop order is group, representative, parent-state, successor-state.
Keeping parents of different words in different groups preserves order
even when the lists of parent states have different cardinalities. -/
theorem layer_ordered (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (letters : List Scalar)
    (hl : letters.Pairwise (fun x y => x.val ≤ y.val)) (groups : List (Group σ τ))
    (hg : groups.Pairwise (fun g h => Shortlex g.word h.word ∧ g.word ≠ h.word)) :
    (layerCandidates A B letters groups).Pairwise (fun x y => Shortlex x.word y.word) := by
  apply pairwise_flat _ _ _ _ hg
  · intro g _
    exact groupLetters_ordered A B g letters hl
  · intro g h order x hx y hy
    obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,hd,present⟩ := List.mem_flatMap.mp hy
    obtain ⟨row,_,q,_,rfl⟩ := (candidate_shape A B g c x).mp inside
    obtain ⟨row,_,q,_,rfl⟩ := (candidate_shape A B h d y).mp present
    exact RustSearchOrder.ordered_children order.1 order.2 c d

def lessWord (a b : List Scalar) : Prop := ¬ Shortlex b a

def Dominates (small large : Node σ τ) : Prop :=
  small.left = large.left ∧ small.right ⊆ large.right ∧ Shortlex small.word large.word

omit [LinearOrder σ] [DecidableEq τ] in
theorem dominates_trans {a b c : Node σ τ} (ab : Dominates a b) (bc : Dominates b c) :
    Dominates a c := ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.trans bc.2.2⟩

def disagree (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (word : List Scalar) : Prop :=
  A.toMachine.accepts word = true ∧ B.toMachine.accepts word = false

def danger (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (n : Node σ τ) : Bool :=
  A.accept n.left && !B.acceptSet n.right

theorem danger_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (n : Node σ τ)
    (reachable : located A B n) (hit : danger A B n = true) : disagree A B n.word := by
  have accept : A.accept n.left = true := by
    cases a : A.accept n.left <;> simp [danger,a] at hit ⊢
  have reject : B.acceptSet n.right = false := by
    simpa [danger,accept] using hit
  refine ⟨?_,?_⟩
  · change A.acceptSet (A.toMachine.runFrom A.start n.word) = true
    exact decide_eq_true ⟨n.left,reachable.1,accept⟩
  · change B.acceptSet (B.toMachine.runFrom B.start n.word) = false
    exact reachable.2 ▸ reject

omit [LinearOrder σ] [DecidableEq τ] in
theorem sub_preserves_counterexample (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    {small large : Node σ τ} (dom : Dominates small large) (suffix : List Scalar)
    (a : A.AcceptsFrom large.left suffix) (b : ¬ B.AcceptsSet large.right suffix) :
    A.AcceptsFrom small.left suffix ∧ ¬ B.AcceptsSet small.right suffix ∧
      Shortlex (small.word ++ suffix) (large.word ++ suffix) :=
  ⟨dom.1.symm ▸ a,fun h => b (B.acceptsSet_mono dom.2.1 suffix h),
    RustSearchOrder.continuation_order dom.2.2 suffix⟩

/-- All dominance checks refer target an actual earlier arena node. Removing a
table entry later does not remove this node or its already queued work. -/
def Indexed (chain : Antichain.Certificate σ τ) (arena : List (Node σ τ)) : Prop :=
  ∀ q ∈ chain, ∃ n ∈ arena, (n.left,n.right) = q

omit [LinearOrder σ] [DecidableEq τ] in
theorem subsumed_has_parent {chain : Antichain.Certificate σ τ} {arena : List (Node σ τ)}
    {candidate : Node σ τ} (h : Indexed chain arena)
    (before : ∀ n ∈ arena, Shortlex n.word candidate.word)
    (drop : Antichain.Covered chain candidate.left candidate.right) :
    ∃ n ∈ arena, Dominates n candidate := by
  obtain ⟨p,hp,left,right⟩ := drop
  obtain ⟨n,hn,e⟩ := h p hp
  have same : n.right = p.2 := congrArg Prod.snd e
  exact ⟨n,hn,(congrArg Prod.fst e).trans left,same.symm ▸ right,before n hn⟩

theorem insert_indexes (chain : Antichain.Certificate σ τ) (arena : List (Node σ τ))
    (n : Node σ τ) (ready : Indexed chain arena)
    (fresh : ¬ Antichain.Covered chain n.left n.right) :
    Indexed (Antichain.insertMinimal chain n.left n.right) (arena ++ [n]) := by
  intro p hp
  simp only [Antichain.insertMinimal,ite_eq_right fresh,Finset.mem_insert,Finset.mem_filter] at hp
  rcases hp with eq | ⟨old,_⟩
  · exact ⟨n,List.mem_append_right _ List.mem_cons_self,eq.symm⟩
  · obtain ⟨v,hv,eq⟩ := ready p old
    exact ⟨v,List.mem_append_left _ hv,eq⟩

inductive Admission where
  | found
  | skipped
  | inserted
  | stateLimit
  deriving DecidableEq

def decideAdmission (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (chain : Antichain.Certificate σ τ) (arena : List (Node σ τ)) (n : Node σ τ) :
    Admission :=
  if danger A B n then .found
  else if Antichain.Covered chain n.left n.right then .skipped
  else if cap ≤ arena.length then .stateLimit
  else .inserted

theorem admission_contract (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (chain : Antichain.Certificate σ τ) (arena : List (Node σ τ)) (n : Node σ τ)
    (real : located A B n) (indexed : Indexed chain arena)
    (ordered : ∀ r ∈ arena, Shortlex r.word n.word) :
    match decideAdmission A B cap chain arena n with
    | .found => disagree A B n.word
    | .skipped => ∃ r ∈ arena, Dominates r n
    | .stateLimit => cap ≤ arena.length ∧
        ¬ Antichain.Covered chain n.left n.right ∧ danger A B n = false
    | .inserted =>
        Indexed (Antichain.insertMinimal chain n.left n.right) (arena ++ [n]) := by
  unfold decideAdmission
  by_cases bad : danger A B n = true
  · rw [ite_eq_left bad]
    exact danger_sound A B n real bad
  · rw [ite_eq_right bad]
    by_cases known : Antichain.Covered chain n.left n.right
    · rw [ite_eq_left known]
      exact subsumed_has_parent indexed ordered known
    · rw [ite_eq_right known]
      by_cases limit : cap ≤ arena.length
      · rw [ite_eq_left limit]
        exact ⟨limit,known,Bool.eq_false_iff.mpr bad⟩
      · rw [ite_eq_right limit]
        exact insert_indexes chain arena n indexed known

structure Partition (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar) : Prop where
  sorted : reps.Pairwise (fun c d => c.val ≤ d.val)
  covers : ∀ q c q', q' ∈ A.step q c →
    ∃ r ∈ reps, r.val ≤ c.val ∧ A.step q r = A.step q c ∧ ∀ s, B.post s r = B.post s c

def Before (cutoff : Option (List Scalar)) (w : List Scalar) : Prop :=
  match cutoff with
  | none => True
  | some limit => lessWord w limit

theorem before_down (cutoff : Option (List Scalar)) {x y : List Scalar}
    (le : Shortlex x y) (h : Before cutoff y) : Before cutoff x := by
  cases cutoff with
  | none => trivial
  | some w => exact fun earlier => h (earlier.trans le)

omit [LinearOrder σ] in
theorem cover_append {a b : Node σ τ} (dom : Dominates a b) (c : Scalar) (q : σ)
    (B : FinNFA Scalar τ) :
    Dominates ⟨q,B.post a.right c,a.word ++ [c],none⟩
      ⟨q,B.post b.right c,b.word ++ [c],none⟩ :=
  ⟨rfl,B.post_mono dom.2.1 c,RustSearchOrder.continuation_order dom.2.2 _⟩

/-- A processed path may stand in for a later path with a larger right
subset. Each routing witness names a retained arena node, so it remains
available even after the antichain drops its lookup entry. -/
structure Cut (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (arena : List (Node σ τ)) (cutoff : Option (List Scalar)) : Prop where
  starts : ∀ q ∈ A.start, ∃ n ∈ arena, Dominates n ⟨q,B.start,[],none⟩
  rejects : ∀ n ∈ arena, danger A B n = false
  routes : ∀ n ∈ arena, ∀ c ∈ reps, ∀ q ∈ A.step n.left c,
    Before cutoff (n.word ++ [c]) →
      ∃ m ∈ arena, Dominates m ⟨q,B.post n.right c,n.word ++ [c],none⟩

theorem cut_rejects (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (parts : Partition A B reps) (arena : List (Node σ τ)) (cutoff : Option (List Scalar))
    (closed : Cut A B reps arena cutoff) (w : List Scalar) :
    Before cutoff w → ¬ disagree A B w := by
  have continuation (s : List Scalar) :
      ∀ n ∈ arena, Before cutoff (n.word ++ s) →
        A.AcceptsFrom n.left s → B.AcceptsSet n.right s := by
    induction s with
    | nil =>
        intro n hn before leftAccept
        have a : A.accept n.left = true := leftAccept
        have b : B.acceptSet n.right = true := by
          simpa [danger,a] using closed.rejects n hn
        exact (B.acceptsSet_nil n.right).mpr b
    | cons c cs ih =>
        intro n hn before accepted
        obtain ⟨q,hq,cont⟩ := accepted
        obtain ⟨r,hr,le,stepA,stepB⟩ := parts.covers n.left c q hq
        have stepR : q ∈ A.step n.left r := stepA.symm ▸ hq
        have smaller := RustSearchOrder.siblings_in_order n.word r c le
        have beforeR : Before cutoff ((n.word ++ [r]) ++ cs) :=
          before_down cutoff (RustSearchOrder.continuation_order smaller _) (by
            simpa only [List.append_assoc,List.singleton_append] using before)
        have earlier : Before cutoff (n.word ++ [r]) :=
          RustDerivativeSearch.Fifo.earlier_set_suffix (Before cutoff)
            (fun _ _ => before_down cutoff) _ _ beforeR
        obtain ⟨m,hm,dom⟩ := closed.routes n hn r hr q stepR earlier
        have candidateBefore : Before cutoff (m.word ++ cs) :=
          before_down cutoff (RustSearchOrder.continuation_order dom.2.2 cs) beforeR
        have tail := ih m hm candidateBefore (dom.1.symm ▸ cont)
        have big := B.acceptsSet_mono dom.2.1 cs tail
        exact (B.acceptsSet_cons n.right c cs).mpr (stepB n.right ▸ big)
  intro before hit
  obtain ⟨q,hq,path⟩ := (A.subset_accepts_spec w).mp hit.1
  obtain ⟨n,hn,smaller⟩ := closed.starts q hq
  have prefixBefore : Before cutoff (n.word ++ w) :=
    before_down cutoff (RustSearchOrder.continuation_order smaller.2.2 w) before
  have accepted := continuation w n hn prefixBefore (smaller.1.symm ▸ path)
  have b := (B.subset_accepts_spec w).mpr (B.acceptsSet_mono smaller.2.1 w accepted)
  rw [hit.2] at b
  cases b

theorem cut_contract (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps arena) (parts : Partition A B reps) (found : Node σ τ) (path : located A B found)
    (hit : danger A B found = true) (checked : Cut A B reps arena (some found.word)) :
    disagree A B found.word ∧ ∀ word, disagree A B word → Shortlex found.word word := by
  refine ⟨danger_sound A B found path hit,?_⟩
  intro word h
  by_contra earlier
  exact cut_rejects A B reps parts arena (some found.word) checked word earlier h

structure ScanState (σ τ : Type) where
  arena : List (Node σ τ)
  chain : Antichain.Certificate σ τ

inductive ScanOutcome (σ τ : Type) where
  | complete (state : ScanState σ τ)
  | found (state : ScanState σ τ) (candidate : Node σ τ)
  | limit (state : ScanState σ τ) (refused : Node σ τ)

def scan (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat) :
    List (Node σ τ) → ScanState σ τ → ScanOutcome σ τ
  | [], state => .complete state
  | n :: more, state =>
    match decideAdmission A B cap state.chain state.arena n with
    | .found => .found state n
    | .stateLimit => .limit state n
    | .skipped => scan A B cap more state
    | .inserted =>
        scan A B cap more ⟨state.arena ++ [n],Antichain.insertMinimal state.chain n.left n.right⟩

def ScanOutcome.state : ScanOutcome σ τ → ScanState σ τ
  | .complete s | .found s _ | .limit s _ => s

def ScanOutcome.pending : ScanOutcome σ τ → Option (Node σ τ)
  | .complete _ => none
  | .found _ n | .limit _ n => some n

def CheckedBatch (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (before : ScanState σ τ) (candidates : List (Node σ τ)) (result : ScanOutcome σ τ) : Prop :=
  ∃ visited : List (Node σ τ),
    (match result with
      | .complete _ => candidates = visited
      | .found _ n | .limit _ n => ∃ rest, candidates = visited ++ n :: rest) ∧
    (∀ n ∈ visited, ∃ other ∈ result.state.arena, Dominates other n) ∧
    before.arena ⊆ result.state.arena ∧
    Indexed result.state.chain result.state.arena ∧
    (∀ n ∈ result.state.arena, located A B n ∧ danger A B n = false) ∧
    (match result with
      | .found _ n => located A B n ∧ danger A B n = true
      | .limit s n => cap ≤ s.arena.length ∧
          ¬ Antichain.Covered s.chain n.left n.right ∧ danger A B n = false
      | .complete _ => True)

theorem scan_checked (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (state : ScanState σ τ) (events : List (Node σ τ))
    (allReal : ∀ n ∈ events, located A B n)
    (allOrdered : events.Pairwise (fun a b => Shortlex a.word b.word))
    (indexed : Indexed state.chain state.arena)
    (past : ∀ n ∈ state.arena, located A B n ∧ danger A B n = false)
    (pastOrder : ∀ a ∈ state.arena, ∀ b ∈ events, Shortlex a.word b.word) :
    CheckedBatch A B cap state events (scan A B cap events state) := by
  induction events generalizing state with
  | nil =>
      exact ⟨[],rfl,(fun _ h => by cases h),fun _ h => h,indexed,past,trivial⟩
  | cons e events ih =>
      have real := allReal e List.mem_cons_self
      have laterReal := fun n h => allReal n (List.mem_cons_of_mem _ h)
      have laterOrder := (List.pairwise_cons.mp allOrdered).2
      have check := admission_contract A B cap state.chain state.arena e real indexed
        (fun a ha => pastOrder a ha e List.mem_cons_self)
      rw [scan]
      cases admitted : decideAdmission A B cap state.chain state.arena e with
      | found =>
          have bad : danger A B e = true := by
            unfold decideAdmission at admitted
            by_cases bad : danger A B e = true
            · exact bad
            · simp only [ite_eq_right bad] at admitted
              split at admitted
              · cases admitted
              · split at admitted <;> cases admitted
          exact ⟨[],⟨events,rfl⟩,(fun _ h => by cases h),fun _ h => h,indexed,past,⟨real,bad⟩⟩
      | stateLimit =>
          rw [admitted] at check
          exact ⟨[],⟨events,rfl⟩,(fun _ h => by cases h),fun _ h => h,indexed,past,check⟩
      | skipped =>
          rw [admitted] at check
          obtain ⟨history,shape,covered,frame,ids,preserves,last⟩ :=
            ih state laterReal laterOrder indexed past (fun a ha b hb => pastOrder a ha b (List.mem_cons_of_mem _ hb))
          obtain ⟨head,hh,dom⟩ := check
          change CheckedBatch A B cap state (e :: events) (scan A B cap events state)
          refine ⟨e :: history,?_,?_,frame,ids,preserves,last⟩
          · cases done : scan A B cap events state with
            | complete s => rw [done] at shape; exact congrArg (List.cons e) shape
            | found s n | limit s n =>
                rw [done] at shape
                obtain ⟨more,tail⟩ := shape
                exact ⟨more,congrArg (List.cons e) tail⟩
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | rest
            · exact ⟨head,frame hh,dom⟩
            · exact covered n rest
      | inserted =>
          rw [admitted] at check
          have no : danger A B e = false := by
            unfold decideAdmission at admitted
            by_cases bad : danger A B e = true
            · simp [bad] at admitted
            · exact Bool.eq_false_iff.mpr bad
          let grown : ScanState σ τ :=
            ⟨state.arena ++ [e],Antichain.insertMinimal state.chain e.left e.right⟩
          have safe (q) (hq : q ∈ grown.arena) : located A B q ∧ danger A B q = false := by
            rcases List.mem_append.mp hq with older | here
            · exact past q older
            · exact (List.mem_singleton.mp here).symm ▸ ⟨real,no⟩
          have sorted (a) (ha : a ∈ grown.arena) (b) (hb : b ∈ events) : Shortlex a.word b.word := by
            rcases List.mem_append.mp ha with old | here
            · exact pastOrder a old b (List.mem_cons_of_mem _ hb)
            · obtain rfl := List.mem_singleton.mp here
              exact (List.pairwise_cons.mp allOrdered).1 b hb
          obtain ⟨history,shape,covered,frame,ids,preserves,last⟩ :=
            ih grown laterReal laterOrder check safe sorted
          change CheckedBatch A B cap state (e :: events) (scan A B cap events grown)
          refine ⟨e :: history,?_,?_,fun _ h => frame (List.mem_append_left _ h),ids,preserves,last⟩
          · cases done : scan A B cap events grown with
            | complete s => rw [done] at shape; exact congrArg (List.cons e) shape
            | found s n | limit s n =>
                rw [done] at shape
                obtain ⟨more,tail⟩ := shape
                exact ⟨more,congrArg (List.cons e) tail⟩
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | rest
            · exact ⟨n,frame (List.mem_append_right _ List.mem_cons_self),
                ⟨rfl,Finset.Subset.refl _,WordOrder.refl _⟩⟩
            · exact covered n rest

theorem scan_origin (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (state : ScanState σ τ) (events : List (Node σ τ)) (n : Node σ τ)
    (h : n ∈ (scan A B cap events state).state.arena) : n ∈ state.arena ∨ n ∈ events := by
  induction events generalizing state with
  | nil => exact Or.inl h
  | cons e events ih =>
    rw [scan] at h
    cases a : decideAdmission A B cap state.chain state.arena e with
    | found | stateLimit => exact Or.inl (by simpa only [a,ScanOutcome.state] using h)
    | skipped =>
        rw [a] at h
        exact (ih state h).imp_right (List.mem_cons_of_mem _)
    | inserted =>
        rw [a] at h
        rcases ih _ h with previously | queued
        · rcases List.mem_append.mp previously with old | new
          · exact Or.inl old
          · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp new)))
        · exact Or.inr (List.mem_cons_of_mem _ queued)

def Routed (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (n : Node σ τ) (c : Scalar) (q : σ) : Prop :=
  ∃ m ∈ arena, Dominates m ⟨q,B.post n.right c,n.word ++ [c],none⟩

structure LayerReady (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (depth : Nat) (state : ScanState σ τ) (groups : List (Group σ τ)) : Prop where
  safe : ∀ n ∈ state.arena, located A B n ∧ danger A B n = false
  indexed : Indexed state.chain state.arena
  starts : ∀ q ∈ A.start, ∃ n ∈ state.arena, Dominates n ⟨q,B.start,[],none⟩
  expanded : ∀ n ∈ state.arena, n.word.length < depth → ∀ c ∈ reps, ∀ q ∈ A.step n.left c,
    Routed B state.arena n c q
  depthBound : ∀ n ∈ state.arena, n.word.length ≤ depth
  groupDepth : ∀ g ∈ groups, g.word.length = depth
  groupSoundness : ∀ g ∈ groups, groupSound A B state.arena g
  groupOrder : groups.Pairwise (fun a b => Shortlex a.word b.word ∧ a.word ≠ b.word)
  current : ∀ n ∈ state.arena, n.word.length = depth →
    ∃ g ∈ groups, ∃ row ∈ g.lefts, row.2 = n.left ∧ g.word = n.word ∧ g.right = n.right

theorem layer_scan_checked (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (reps : List Scalar) (parts : Partition A B reps) (depth : Nat)
    (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) :
    CheckedBatch A B cap state (layerCandidates A B reps groups)
      (scan A B cap (layerCandidates A B reps groups) state) := by
  have real (n) (hn : n ∈ layerCandidates A B reps groups) : located A B n := by
    obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp hn
    obtain ⟨c,_,one⟩ := List.mem_flatMap.mp inside
    exact (candidate_support A B state.arena g (ready.groupSoundness g hg) c n one).1
  refine scan_checked A B cap state _ real
    (layer_ordered A B reps parts.sorted groups ready.groupOrder) ready.indexed ready.safe ?_
  intro a ha n hn
  obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp hn
  obtain ⟨c,_,one⟩ := List.mem_flatMap.mp inside
  obtain ⟨row,_,q,_,rfl⟩ := (candidate_shape A B g c n).mp one
  apply Or.inl
  simp only [scalars,List.length_map,extend,List.length_append,List.length_singleton,
    ready.groupDepth g hg]
  exact Nat.lt_succ_of_le (ready.depthBound a ha)


theorem layer_candidate_depth (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (groups : List (Group σ τ)) (depth : Nat)
    (atDepth : ∀ g ∈ groups, g.word.length = depth)
    (n : Node σ τ) (h : n ∈ layerCandidates A B reps groups) : n.word.length = depth + 1 := by
  obtain ⟨g,hg,one⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp one
  obtain ⟨row,hr,q,hq,rfl⟩ := (candidate_shape A B g c n).mp hit
  simp [extend,atDepth g hg]

theorem layer_route_candidate (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (depth : Nat) (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) (n : Node σ τ) (hn : n ∈ state.arena)
    (sameDepth : n.word.length = depth) (c : Scalar) (hc : c ∈ reps) (q : σ)
    (hq : q ∈ A.step n.left c) :
    ∃ kid ∈ layerCandidates A B reps groups,
      kid.left = q ∧ kid.right = B.post n.right c ∧ kid.word = n.word ++ [c] := by
  obtain ⟨g,hg,row,hr,left,w,b⟩ := ready.current n hn sameDepth
  refine ⟨extend B g c row q, List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr ⟨c,hc,?_⟩⟩,
    rfl,congrArg (B.post · c) b,congrArg (· ++ [c]) w⟩
  exact (candidate_shape A B g c _).mpr ⟨row,hr,q,left.symm ▸ hq,rfl⟩

theorem exact_cut_from_layer_found (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (reps : List Scalar) (parts : Partition A B reps) (depth : Nat)
    (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) (after : ScanState σ τ) (found : Node σ τ)
    (result : scan A B cap (layerCandidates A B reps groups) state = .found after found) :
    Cut A B reps after.arena (some found.word) ∧ located A B found ∧ danger A B found = true := by
  have proof := layer_scan_checked A B cap reps parts depth state groups ready
  rw [result] at proof
  obtain ⟨visited,⟨rest,shape⟩,visible,frame,_,safe,real,bad⟩ := proof
  have fMem : found ∈ layerCandidates A B reps groups := by
    rw [shape]
    exact List.mem_append_right _ List.mem_cons_self
  have fDepth := layer_candidate_depth A B reps groups depth ready.groupDepth found fMem
  refine ⟨⟨?_,fun n hn => (safe n hn).2,?_⟩,real,bad⟩
  · intro q hq
    obtain ⟨n,hn,dom⟩ := ready.starts q hq
    exact ⟨n,frame hn,dom⟩
  · intro n hn c hc q hq earlier
    have orig := scan_origin A B cap state (layerCandidates A B reps groups) n
      (by rw [result]; exact hn)
    rcases orig with existing | fromThisLayer
    · rcases Nat.lt_or_eq_of_le (ready.depthBound n existing) with prior | same
      · obtain ⟨m,hm,dom⟩ := ready.expanded n existing prior c hc q hq
        exact ⟨m,frame hm,dom⟩
      · obtain ⟨k,hk,left,right,word⟩ :=
          layer_route_candidate A B reps depth state groups ready n existing same c hc q hq
        have hit : k ∈ visited := by
          rw [shape] at hk
          rcases List.mem_append.mp hk with prior | later
          · exact prior
          · have all := layer_ordered A B reps parts.sorted groups ready.groupOrder
            rw [shape] at all
            have suffix := (List.pairwise_append.mp all).2.1
            have order : Shortlex found.word k.word := by
              rcases List.mem_cons.mp later with rfl | after
              · exact WordOrder.refl _
              · exact (List.pairwise_cons.mp suffix).1 k after
            exact False.elim (earlier (word ▸ order))
        obtain ⟨m,hm,dom⟩ := visible k hit
        exact ⟨m,hm,⟨dom.1.trans left,right ▸ dom.2.1,word ▸ dom.2.2⟩⟩
    · have nDepth := layer_candidate_depth A B reps groups depth ready.groupDepth n fromThisLayer
      have small : Shortlex found.word (n.word ++ [c]) := Or.inl (by simp [scalars,fDepth,nDepth])
      exact False.elim (earlier small)

/-- A hit produced by an ordered grouped scan needs no assumption that all
words remain in the frontier. Only retained nodes are grouped. The
historical routes discharge the missing prefixes. -/
theorem found_by_grouped_layer (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (reps : List Scalar) (parts : Partition A B reps) (depth : Nat)
    (state : ScanState σ τ) (groups : List (Group σ τ)) (ready : LayerReady A B reps depth state groups)
    (after : ScanState σ τ) (found : Node σ τ)
    (result : scan A B cap (layerCandidates A B reps groups) state = .found after found) :
    disagree A B found.word ∧ ∀ word, disagree A B word → Shortlex found.word word := by
  obtain ⟨covered,real,bad⟩ :=
    exact_cut_from_layer_found A B cap reps parts depth state groups ready after found result
  exact cut_contract A B reps after.arena parts found real bad covered

def rebuild (B : FinNFA Scalar τ) (arena : List (Node σ τ)) (w : List Scalar) : Group σ τ :=
  ⟨w,B.toMachine.runFrom B.start w,
    (List.finRange arena.length).filterMap (fun i : Fin arena.length =>
      let n := arena[i.val]
      if n.word = w then some (i.val,n.left) else none)⟩

theorem rebuild_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (real : ∀ n ∈ arena, located A B n) (w : List Scalar) :
    groupSound A B arena (rebuild B arena w) := by
  intro row member
  simp only [rebuild,List.mem_filterMap,List.mem_finRange,true_and] at member
  obtain ⟨i,hr⟩ := member
  by_cases equal : arena[i.val].word = w
  · simp only [ite_eq_left equal,Option.some.injEq] at hr
    obtain rfl := hr
    have h := real _ (List.getElem_mem i.isLt)
    exact ⟨_,List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩,rfl,equal,
      h.2.trans (congrArg (B.toMachine.runFrom B.start) equal),h⟩
  · simp [equal] at hr

theorem rebuild_current (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (n : Node σ τ) (member : n ∈ arena) (real : located A B n) :
    ∃ row ∈ (rebuild B arena n.word).lefts, row.2 = n.left ∧
      (rebuild B arena n.word).word = n.word ∧ (rebuild B arena n.word).right = n.right := by
  obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp member
  refine ⟨(i,n.left),?_,rfl,rfl,real.2.symm⟩
  simp only [rebuild,List.mem_filterMap,List.mem_finRange,true_and]
  exact ⟨⟨i,valid⟩,by simp [eq]⟩

def groupWords (events : List (Node σ τ)) : List (List Scalar) :=
  (events.map Node.word).dedup

def regroup (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (events : List (Node σ τ)) : List (Group σ τ) :=
  ((groupWords events).map (rebuild B arena)).filter (fun g => !g.lefts.isEmpty)

omit [LinearOrder σ] in
theorem regroup_order (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (events : List (Node σ τ)) (order : events.Pairwise (fun a b => Shortlex a.word b.word)) :
    (regroup B arena events).Pairwise (fun g h => Shortlex g.word h.word ∧ g.word ≠ h.word) := by
  have words : (events.map Node.word).Pairwise Shortlex := List.pairwise_map.mpr order
  have unique := List.nodup_dedup (events.map Node.word)
  have sorted := words.sublist (List.dedup_sublist _)
  have combined := sorted.and unique
  apply List.Pairwise.filter
  exact List.pairwise_map.mpr combined

theorem regroup_has (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (arena events : List (Node σ τ))
    (n : Node σ τ) (inArena : n ∈ arena) (queued : n ∈ events) (reached : located A B n) :
    ∃ g ∈ regroup B arena events, ∃ row ∈ g.lefts,
      row.2 = n.left ∧ g.word = n.word ∧ g.right = n.right := by
  obtain ⟨row,member,left,w,r⟩ := rebuild_current A B arena n inArena reached
  refine ⟨rebuild B arena n.word, List.mem_filter.mpr ⟨?_,?_⟩,row,member,left,w,r⟩
  · exact List.mem_map.mpr ⟨n.word,List.mem_dedup.mpr (List.mem_map.mpr ⟨n,queued,rfl⟩),rfl⟩
  · cases h : (rebuild B arena n.word).lefts with
    | nil => rw [h] at member; cases member
    | cons => simp

theorem complete_layer_ready (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (reps : List Scalar) (parts : Partition A B reps) (depth : Nat) (state : ScanState σ τ)
    (groups : List (Group σ τ)) (ready : LayerReady A B reps depth state groups)
    (after : ScanState σ τ) (result : scan A B cap (layerCandidates A B reps groups) state = .complete after) :
    LayerReady A B reps (depth+1) after (regroup B after.arena (layerCandidates A B reps groups)) := by
  let events := layerCandidates A B reps groups
  have proof := layer_scan_checked A B cap reps parts depth state groups ready
  rw [result] at proof
  obtain ⟨visited,same,routed,frame,indices,valid,_⟩ := proof
  change events = visited at same
  subst visited
  have origin (n) (hn : n ∈ after.arena) : n ∈ state.arena ∨ n ∈ events :=
    scan_origin A B cap state events n (by rw [result]; exact hn)
  have nextDepth (n) (hn : n ∈ events) : n.word.length = depth+1 :=
    layer_candidate_depth A B reps groups depth ready.groupDepth n hn
  refine ⟨valid,indices,?_,?_,?_,?_,?_,regroup_order _ _ _ (layer_ordered A B reps parts.sorted groups ready.groupOrder),?_⟩
  · intro q hq
    obtain ⟨n,hn,dom⟩ := ready.starts q hq
    exact ⟨n,frame hn,dom⟩
  · intro n hn below c hc q hq
    rcases origin n hn with before | new
    · rcases Nat.lt_or_eq_of_le (ready.depthBound n before) with prior | same
      · obtain ⟨m,hm,dom⟩ := ready.expanded n before prior c hc q hq
        exact ⟨m,frame hm,dom⟩
      · obtain ⟨p,hp,left,right,word⟩ :=
          layer_route_candidate A B reps depth state groups ready n before same c hc q hq
        obtain ⟨m,hm,dom⟩ := routed p hp
        exact ⟨m,hm,⟨dom.1.trans left,right ▸ dom.2.1,word ▸ dom.2.2⟩⟩
    · exact False.elim (Nat.ne_of_lt below (nextDepth n new))
  · intro n hn
    rcases origin n hn with before | new
    · exact Nat.le_succ_of_le (ready.depthBound n before)
    · exact (nextDepth n new).le
  · intro g hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hw)
    exact eq ▸ nextDepth q hq
  · intro g hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    exact rebuild_sound A B after.arena (fun q hq => (valid q hq).1) w
  · intro n hn atDepth
    rcases origin n hn with before | new
    · exact False.elim (by have h := ready.depthBound n before; omega)
    · exact regroup_has A B after.arena events n hn new (valid n hn).1

theorem empty_frontier_cut (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (depth : Nat) (state : ScanState σ τ) (ready : LayerReady A B reps depth state []) :
    Cut A B reps state.arena none := by
  refine ⟨ready.starts,fun n hn => (ready.safe n hn).2,?_⟩
  intro n hn c hc q hq _
  rcases Nat.lt_or_eq_of_le (ready.depthBound n hn) with earlier | same
  · exact ready.expanded n hn earlier c hc q hq
  · obtain ⟨g,hg,_⟩ := ready.current n hn same
    cases hg

def initialArena (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : List (Node σ τ) :=
  (A.start.sort (· ≤ ·)).map (fun q => ⟨q,B.start,[],none⟩)

def initialState (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : ScanState σ τ :=
  ⟨initialArena A B,(initialArena A B).toFinset.image (fun n => (n.left,n.right))⟩

def initialGroups (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : List (Group σ τ) :=
  [rebuild B (initialArena A B) []].filter (fun g => !g.lefts.isEmpty)

theorem initial_layer_ready (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (emptySafe : ¬ disagree A B []) : LayerReady A B reps 0 (initialState A B) (initialGroups A B) := by
  have real (n) (hn : n ∈ initialArena A B) : located A B n ∧ n.word = [] := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    exact ⟨⟨(Finset.mem_sort _).mp hq,rfl⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    have check := real n hn
    refine ⟨check.1,Bool.eq_false_iff.mpr ?_⟩
    intro bad
    exact emptySafe (check.2 ▸ danger_sound A B n check.1 bad)
  · intro q hq
    change q ∈ (initialArena A B).toFinset.image _ at hq
    obtain ⟨n,hn,eq⟩ := Finset.mem_image.mp hq
    exact ⟨n,List.mem_toFinset.mp hn,eq⟩
  · intro q hq
    exact ⟨⟨q,B.start,[],none⟩,List.mem_map.mpr ⟨q,(Finset.mem_sort _).mpr hq,rfl⟩,
      ⟨rfl,Finset.Subset.refl _,WordOrder.refl _⟩⟩
  · intro n hn below
    omega
  · intro n hn
    simp [(real n hn).2]
  · intro g hg
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hg).1
    rfl
  · intro g hg
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hg).1
    exact rebuild_sound A B _ (fun n hn => (real n hn).1) _
  · apply List.Pairwise.filter; simp
  · intro n hn _
    obtain ⟨row,hr,eq,w,r⟩ := rebuild_current A B _ n hn (real n hn).1
    have empty := (real n hn).2
    rw [empty] at hr w r
    change row ∈ (rebuild B (initialArena A B) []).lefts at hr
    refine ⟨rebuild B (initialArena A B) [],List.mem_filter.mpr ⟨List.mem_cons_self,?_⟩,
      row,hr,eq,w.trans empty.symm,r⟩
    cases h : (rebuild B (initialArena A B) []).lefts with
    | nil => rw [h] at hr; cases hr
    | cons => simp

section PreparedSource

open RustNfaArena RustPreparedNfa

def preparedMachine (nfa : Nfa) : FinNFA Scalar (Fin nfa.states.length) where
  start := decode (packedStart nfa)
  step q c := decode (deltaOf nfa c q)
  accept q := decide (q.val = nfa.accept)

def sourceLabels (nfa : Nfa) : List (List Interval) :=
  nfa.states.flatMap (fun row => row.transitions.map (fun edge => edge.label.val))

theorem edge_in_labels (nfa : Nfa) (q : Fin nfa.states.length) (t : Transition)
    (h : t ∈ nfa.states[q.val].transitions) : t.label.val ∈ sourceLabels nfa :=
  List.mem_flatMap.mpr ⟨nfa.states[q.val],List.getElem_mem q.isLt,List.mem_map.mpr ⟨t,h,rfl⟩⟩

theorem label_hit (c : Scalar) (ranges : List Interval) :
    RustResidualAlgebra.Reg.label ranges c = true ↔
      ∃ i ∈ ranges, i.lo ≤ c.val ∧ c.val ≤ i.hi := by
  simp only [RustResidualAlgebra.Reg.label,List.any_eq_true,Interval.contains_iff]

theorem prepared_step_uniform {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (c d : Scalar) (same : ∀ l ∈ sourceLabels nfa,
      RustResidualAlgebra.Reg.label l c = RustResidualAlgebra.Reg.label l d)
    (q : Fin nfa.states.length) :
    (preparedMachine nfa).step q c = (preparedMachine nfa).step q d := by
  let graph := (interpret nfa wf).toMathlib
  have letters : graph.step q (some c) = graph.step q (some d) := by
    ext r
    change (interpret nfa wf).edge q (some c) r = true ↔
      (interpret nfa wf).edge q (some d) r = true
    rw [interpret_edge_iff,interpret_edge_iff]
    simp only [StoredEdge]
    constructor
    · rintro ⟨t,ht,target,interval⟩
      exact ⟨t,ht,target,(label_hit d _).mp ((same _ (edge_in_labels nfa q t ht)) ▸
        (label_hit c _).mpr interval)⟩
    · rintro ⟨t,ht,target,interval⟩
      exact ⟨t,ht,target,(label_hit c _).mp ((same _ (edge_in_labels nfa q t ht)).symm ▸
        (label_hit d _).mpr interval)⟩
  ext r
  change r ∈ decode (deltaOf nfa c q) ↔ r ∈ decode (deltaOf nfa d q)
  rw [deltaOf_correct wf,deltaOf_correct wf]
  change r ∈ graph.εClosure (graph.step q (some c)) ↔ r ∈ graph.εClosure (graph.step q (some d))
  rw [letters]

theorem source_partitions {ra rb : Resources} {a b : Nfa}
    (awf : NfaWF ra a) (bwf : NfaWF rb b) :
    Partition (preparedMachine a) (preparedMachine b)
      (RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)) := by
  let labels := sourceLabels a ++ sourceLabels b
  refine ⟨RustDerivativeSearch.symbolic_sorted labels,?_⟩
  intro q c q' hit
  have first := (deltaOf_correct awf c q q').mp hit
  rw [εNFA.mem_εClosure_iff_exists] at first
  obtain ⟨target,direct,path⟩ := first
  obtain ⟨edge,he,_,interval⟩ := (interpret_edge_iff awf q target (some c)).mp direct
  have live : ∃ l ∈ labels, RustResidualAlgebra.Reg.label l c = true :=
    ⟨edge.label.val,List.mem_append_left _ (edge_in_labels a q edge he),(label_hit c _).mpr interval⟩
  obtain ⟨r,hr,ordered,uniform⟩ := RustDerivativeSearch.representative_sound labels c live
  refine ⟨r,hr,ordered,prepared_step_uniform awf r c
    (fun l hl => uniform l (List.mem_append_left _ hl)) q,?_⟩
  intro s
  simp only [FinNFA.post]
  congr 1
  funext state
  exact prepared_step_uniform bwf r c (fun l hl => uniform l (List.mem_append_right _ hl)) state

end PreparedSource

def ParentLinks (arena : List (Node σ τ)) : Prop :=
  ∀ (id : Nat) (node : Node σ τ), arena[id]? = some node →
    match node.parent with
    | none => node.word = []
    | some (p,c) => p < id ∧ ∃ parent : Node σ τ, arena[p]? = some parent ∧
        node.word = parent.word ++ [c]

def reconstruct (arena : List (Node σ τ)) : Nat → Nat → Option (List Scalar)
  | 0, _ => none
  | fuel + 1, id => do
      let node ← arena[id]?
      match node.parent with
      | none => some []
      | some (p,c) => return (← reconstruct arena fuel p) ++ [c]

omit [LinearOrder σ] [DecidableEq τ] in
theorem reconstruct_linked (arena : List (Node σ τ)) (valid : ParentLinks arena)
    (fuel id : Nat) (fits : id < fuel) (node : Node σ τ) (atId : arena[id]? = some node) :
    reconstruct arena fuel id = some node.word := by
  induction fuel generalizing id node with
  | zero => omega
  | succ fuel ih =>
      have link := valid id node atId
      cases shape : node.parent with
      | none =>
          simp only [shape] at link
          simp [reconstruct,atId,shape,link]
      | some edge =>
          obtain ⟨p,c⟩ := edge
          simp only [shape] at link
          obtain ⟨lt,parent,atParent,word⟩ := link
          simp [reconstruct,atId,shape,ih p (by omega) parent atParent,word]

theorem candidate_parent (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (arena : List (Node σ τ))
    (g : Group σ τ) (good : groupSound A B arena g) (c : Scalar)
    (candidate : Node σ τ) (listed : candidate ∈ candidates A B g c) :
    ∃ p a parent, candidate.parent = some (p,a) ∧ arena[p]? = some parent ∧
      candidate.word = parent.word ++ [a] := by
  obtain ⟨row,hr,q,hq,rfl⟩ := (candidate_shape A B g c candidate).mp listed
  obtain ⟨parent,known,_,word,_,_⟩ := good row hr
  exact ⟨row.1,c,parent,rfl,known,(congrArg (· ++ [c]) word).symm⟩

theorem recover_found_word (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (arena : List (Node σ τ)) (valid : ParentLinks arena)
    (g : Group σ τ) (good : groupSound A B arena g) (c : Scalar)
    (found : Node σ τ) (candidate : found ∈ candidates A B g c) :
    ∃ p a, found.parent = some (p,a) ∧
      (reconstruct arena arena.length p).map (· ++ [a]) = some found.word := by
  obtain ⟨p,a,parent,link,atParent,word⟩ := candidate_parent A B arena g good c found candidate
  refine ⟨p,a,link,?_⟩
  rw [reconstruct_linked arena valid _ _ (RustDerivativeSearch.Fifo.get_index_lt atParent) parent atParent]
  simp [word]

theorem scan_append_terminal (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap : Nat)
    (tested remaining : List (Node σ τ)) (s out : ScanState σ τ) (node : Node σ τ)
    (terminal : scan A B cap tested s = .found out node ∨
      scan A B cap tested s = .limit out node) :
    scan A B cap (tested ++ remaining) s = scan A B cap tested s := by
  induction tested generalizing s with
  | nil => rcases terminal with done | done <;> cases done
  | cons c cs ih =>
      simp only [scan,List.cons_append] at terminal ⊢
      cases h : decideAdmission A B cap s.chain s.arena c with
      | found | stateLimit => rfl
      | skipped | inserted =>
          exact ih _ (by simpa only [h] using terminal)

structure LayerClock where
  deadline : Nat
  beforeLayer : Nat → Nat
  beforeGroup : Nat → Nat → Nat

def clockedGroups (clock : LayerClock) (depth : Nat) (groups : List (Group σ τ)) :
    List (Group σ τ) :=
  ((groups.zipIdx).takeWhile (fun g => decide (clock.beforeGroup depth g.2 < clock.deadline))).map Prod.fst

omit [LinearOrder σ] [DecidableEq τ] in
theorem clockedGroups_prefix (clock : LayerClock) (depth : Nat) (groups : List (Group σ τ)) :
    clockedGroups clock depth groups <+: groups := by
  have prefixPairs : (groups.zipIdx.takeWhile (fun g =>
      decide (clock.beforeGroup depth g.2 < clock.deadline))) <+: groups.zipIdx := List.takeWhile_prefix _
  simpa [clockedGroups] using prefixPairs.map Prod.fst

inductive Stop where
  | found (word : List Scalar)
  | exhausted
  | stateLimit
  | timeout
  | fuelLimit
  deriving DecidableEq

def runLayers (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar) (cap : Nat)
    (clock : LayerClock) : Nat → Nat → ScanState σ τ → List (Group σ τ) → Stop
  | fuel, depth, state, groups =>
    if groups.isEmpty then .exhausted
    else if clock.deadline ≤ clock.beforeLayer depth then .timeout
    else match fuel with
    | 0 => .fuelLimit
    | gas+1 =>
        let allowed := clockedGroups clock depth groups
        let events := layerCandidates A B reps allowed
        match scan A B cap events state with
        | .found _ n => .found n.word
        | .limit _ _ => .stateLimit
        | .complete after =>
            if allowed.length = groups.length then
              runLayers A B reps cap clock gas (depth+1) after (regroup B after.arena events)
            else .timeout

def StopSound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : Stop → Prop
  | .found w => disagree A B w ∧ ∀ other, disagree A B other → Shortlex w other
  | .exhausted => ∀ w, ¬ disagree A B w
  | _ => True

theorem runLayers_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps) (cap : Nat) (clock : LayerClock)
    (fuel depth : Nat) (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) :
    StopSound A B (runLayers A B reps cap clock fuel depth state groups) := by
  induction fuel generalizing depth state groups with
  | zero =>
      rw [runLayers]
      by_cases empty : groups.isEmpty = true
      · rw [ite_eq_left empty]
        have noGroups := List.isEmpty_iff.mp empty
        subst groups
        exact fun w => cut_rejects A B reps parts state.arena none
          (empty_frontier_cut A B reps depth state ready) w trivial
      · rw [ite_eq_right empty]
        split <;> trivial
  | succ fuel ih =>
      rw [runLayers]
      by_cases empty : groups.isEmpty = true
      · rw [ite_eq_left empty]
        have noGroups := List.isEmpty_iff.mp empty
        subst groups
        exact fun w => cut_rejects A B reps parts state.arena none
          (empty_frontier_cut A B reps depth state ready) w trivial
      · rw [ite_eq_right empty]
        by_cases expired : clock.deadline ≤ clock.beforeLayer depth
        · rw [ite_eq_left expired]; trivial
        · rw [ite_eq_right expired]
          let allowed := clockedGroups clock depth groups
          let events := layerCandidates A B reps allowed
          change StopSound A B (match scan A B cap events state with
            | .found _ n => .found n.word
            | .limit _ _ => .stateLimit
            | .complete after =>
                if allowed.length = groups.length then
                  runLayers A B reps cap clock fuel (depth+1) after (regroup B after.arena events)
                else .timeout)
          cases result : scan A B cap events state with
          | limit => trivial
          | found after n =>
              obtain ⟨extra,all⟩ := clockedGroups_prefix clock depth groups
              have eventEq : layerCandidates A B reps groups =
                  events ++ layerCandidates A B reps extra := by
                rw [show groups = allowed ++ extra from all.symm]
                simp only [layerCandidates,List.flatMap_append,events]
              have full : scan A B cap (layerCandidates A B reps groups) state = .found after n := by
                rw [eventEq,scan_append_terminal A B cap events _ state after n (Or.inl result),result]
              exact found_by_grouped_layer A B cap reps parts depth state groups ready after n full
          | complete after =>
              by_cases h : allowed.length = groups.length
              · simp only [ite_eq_left h]
                have all : allowed = groups :=
                  (clockedGroups_prefix clock depth groups).eq_of_length h
                have full : scan A B cap (layerCandidates A B reps groups) state = .complete after := by
                  simpa only [events,all] using result
                have next := complete_layer_ready A B cap reps parts depth state groups ready after full
                exact ih (depth+1) after (regroup B after.arena events)
                  (by simpa only [events,all] using next)
              · simp only [ite_eq_right h]
                trivial

def run (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar) (cap : Nat)
    (clock : LayerClock) (fuel : Nat) : Stop :=
  if A.acceptSet A.start && !B.acceptSet B.start then .found []
  else if cap < (initialArena A B).length then .stateLimit
  else runLayers A B reps cap clock fuel 0 (initialState A B) (initialGroups A B)

theorem grouped_driver_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps) (cap : Nat) (clock : LayerClock) (fuel : Nat) :
    StopSound A B (run A B reps cap clock fuel) := by
  unfold run
  by_cases emptyWitness : (A.acceptSet A.start && !B.acceptSet B.start) = true
  · rw [ite_eq_left emptyWitness]
    have h : A.acceptSet A.start = true ∧ B.acceptSet B.start = false := by simpa using emptyWitness
    exact ⟨h,fun w _ => WordOrder.nil_le _⟩
  · rw [ite_eq_right emptyWitness]
    split
    · trivial
    · have no : ¬ disagree A B [] := by
        intro h
        change A.acceptSet A.start = true ∧ B.acceptSet B.start = false at h
        exact emptyWitness (by simpa using h)
      exact runLayers_sound A B reps parts cap clock fuel 0 _ _ (initial_layer_ready A B reps no)


theorem grouped_search_contract {ra rb : RustNfaArena.Resources} {a b : RustNfaArena.Nfa}
    (awf : RustNfaArena.NfaWF ra a) (bwf : RustNfaArena.NfaWF rb b)
    (cap : Nat) (clock : LayerClock) (fuel : Nat) :
    let reps := RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)
    StopSound (preparedMachine a) (preparedMachine b)
      (run (preparedMachine a) (preparedMachine b) reps cap clock fuel) :=
  grouped_driver_sound _ _ _ (source_partitions awf bwf) cap clock fuel

end RegexRel.RustAntichainInclusion
