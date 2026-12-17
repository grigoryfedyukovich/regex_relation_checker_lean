module

public import RegexRel.RustAntichainInclusion
public import RegexRel.AntichainComplete

@[expose] public section

namespace RegexRel.RustAntichainEquivalence

open RustAntichainInclusion
open RustSearchOrder (Shortlex scalars)

variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]

inductive DepthStop (σ τ : Type) where
  | ready
  | overflow
  | timeout
  | hit (node : Node σ τ)

structure DepthResult (σ τ : Type) where
  after : ScanState σ τ
  stop : DepthStop σ τ

structure Clock where
  deadline : Nat
  beforeLayer : Nat → Nat
  atGroup : Bool → Nat → Nat → Nat
  atPart : Bool → Nat → Nat → Nat → Nat

def expiration {α : Type} (expired : Prop) [Decidable expired] : List (Option α) :=
  if expired then [none] else []

def events (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (clock : Clock) (reverse : Bool) (depth : Nat) (groups : List (Group σ τ)) :
    List (Option (Node σ τ)) :=
  groups.zipIdx.flatMap (fun (g,i) =>
    expiration (clock.deadline ≤ clock.atGroup reverse depth i) ++
    reps.zipIdx.flatMap (fun (c,j) =>
      expiration (clock.deadline ≤ clock.atPart reverse depth i j) ++
      (candidates A B g c).map some))

theorem events_candidates (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (clock : Clock) (reverse : Bool) (depth : Nat) (groups : List (Group σ τ)) :
    (events A B reps clock reverse depth groups).filterMap id = layerCandidates A B reps groups := by
  have dropTick (h : Prop) [Decidable h] : (expiration (α := Node σ τ) h).filterMap id = [] := by
    by_cases h' : h <;> simp [expiration,h']
  have keep (xs : List (Node σ τ)) : (xs.map some).filterMap id = xs := by simp
  have letters (g : Group σ τ) (i : Nat) (pairs : List (Scalar × Nat)) :
      ((pairs.flatMap (fun (c,j) =>
        expiration (clock.deadline ≤ clock.atPart reverse depth i j) ++
          (candidates A B g c).map some)).filterMap id) =
        (pairs.map Prod.fst).flatMap (candidates A B g) := by
    induction pairs with
    | nil => rfl
    | cons c rest ih =>
        obtain ⟨c,j⟩ := c
        simp only [List.flatMap_cons,List.filterMap_append,dropTick,List.nil_append,keep,ih,List.map_cons]
  have all (pairs : List (Group σ τ × Nat)) :
      (pairs.flatMap (fun (g,i) =>
        expiration (clock.deadline ≤ clock.atGroup reverse depth i) ++
        reps.zipIdx.flatMap (fun (c,j) =>
          expiration (clock.deadline ≤ clock.atPart reverse depth i j) ++
          (candidates A B g c).map some))).filterMap id =
        layerCandidates A B reps (pairs.map Prod.fst) := by
    induction pairs with
    | nil => rfl
    | cons pair rest ih =>
        obtain ⟨g,i⟩ := pair
        simp only [List.flatMap_cons,List.filterMap_append,dropTick,List.nil_append,letters,
          ih,List.map_cons,List.zipIdx_map_fst,layerCandidates]
  simpa only [events,List.zipIdx_map_fst] using all groups.zipIdx

/-- Exhaustion of retention room is latched. The remainder of this depth
still checks for a witness. Expiration remains an immediate interruption. -/
def scanDepth (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap otherUsed : Nat) :
    List (Option (Node σ τ)) → ScanState σ τ → Bool → DepthResult σ τ
  | [], s, overflow => ⟨s, if overflow then .overflow else .ready⟩
  | none :: _, s, _ => ⟨s,.timeout⟩
  | some n :: rest, s, overflow =>
      if danger A B n then ⟨s,.hit n⟩
      else if Antichain.Covered s.chain n.left n.right then scanDepth A B cap otherUsed rest s overflow
      else if cap ≤ s.arena.length + otherUsed then scanDepth A B cap otherUsed rest s true
      else scanDepth A B cap otherUsed rest
        ⟨s.arena ++ [n],Antichain.insertMinimal s.chain n.left n.right⟩ overflow

def Checked (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (items : List (Node σ τ)) : DepthStop σ τ → Prop
  | .ready | .overflow => ∀ n ∈ items, danger A B n = false
  | .timeout => True
  | .hit n => ∃ prior rest, items = prior ++ n :: rest ∧ danger A B n = true ∧
      ∀ p ∈ prior, danger A B p = false

omit [LinearOrder σ] [LinearOrder τ] in
private theorem checked_prepend (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (n : Node σ τ)
    (items : List (Node σ τ)) (s : DepthStop σ τ) (no : danger A B n = false)
    (checked : Checked A B items s) : Checked A B (n :: items) s := by
  cases s with
  | timeout => trivial
  | overflow | ready =>
      intro p hp
      exact (List.mem_cons.mp hp).elim (fun e => e.symm ▸ no) (checked p)
  | hit hit =>
      obtain ⟨prior,rest,form,yes,before⟩ := checked
      exact ⟨n :: prior,rest,congrArg (List.cons n) form,yes,fun p hp =>
        (List.mem_cons.mp hp).elim (fun e => e.symm ▸ no) (before p)⟩

theorem scanDepth_checked (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap used : Nat)
    (ev : List (Option (Node σ τ))) (s : ScanState σ τ) (overflow : Bool) :
    Checked A B (ev.filterMap id) (scanDepth A B cap used ev s overflow).stop := by
  induction ev generalizing s overflow with
  | nil => cases overflow <;> simp [scanDepth,Checked]
  | cons e ev ih =>
      cases e with
      | none => exact trivial
      | some n =>
        simp only [scanDepth]
        by_cases yes : danger A B n = true
        · simp only [ite_eq_left yes,Checked]
          exact ⟨[],ev.filterMap id,rfl,yes,fun p hp => by cases hp⟩
        · simp only [ite_eq_right yes]
          split
          · exact checked_prepend A B n _ _ (Bool.eq_false_iff.mpr yes) (ih _ _)
          · split <;> exact checked_prepend A B n _ _ (Bool.eq_false_iff.mpr yes) (ih _ _)

theorem scanDepth_regular (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap used : Nat)
    (ev : List (Option (Node σ τ))) (state : ScanState σ τ) (overflow : Bool)
    (ready : (scanDepth A B cap used ev state overflow).stop = .ready) :
    overflow = false ∧ scan A B (cap-used) (ev.filterMap id) state =
      .complete (scanDepth A B cap used ev state overflow).after := by
  induction ev generalizing state overflow with
  | nil =>
      cases overflow
      · exact ⟨rfl,rfl⟩
      · cases ready
  | cons e ev ih =>
      cases e with
      | none => cases ready
      | some n =>
        simp only [scanDepth] at ready ⊢
        by_cases bad : danger A B n = true
        · simp [bad] at ready
        · simp only [ite_eq_right bad] at ready ⊢
          change overflow = false ∧ scan A B (cap-used) (n :: ev.filterMap id) state = _
          rw [scan,decideAdmission,ite_eq_right bad]
          by_cases known : Antichain.Covered state.chain n.left n.right
          · simp only [ite_eq_left known] at ready ⊢
            exact ih _ _ ready
          · simp only [ite_eq_right known] at ready ⊢
            by_cases full : cap ≤ state.arena.length + used
            · simp only [ite_eq_left full] at ready
              cases (ih _ _ ready).1
            · have localFull : ¬ cap - used ≤ state.arena.length := by omega
              simp only [ite_eq_right full] at ready ⊢
              simp only [ite_eq_right localFull]
              exact ih _ _ ready

/-- Coverage through strictly earlier layers is sufficient. At this layer
the stream only needs to test the corresponding candidates, even when
retaining their successor arena entries was refused. -/
theorem no_earlier_from_checks (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps) (depth : Nat)
    (state : ScanState σ τ) (groups : List (Group σ τ)) (ready : LayerReady A B reps depth state groups)
    (cutoff : Option (List Scalar))
    (tested : ∀ n ∈ layerCandidates A B reps groups, Before cutoff n.word → danger A B n = false)
    (w : List Scalar) (length : w.length ≤ depth+1) (before : Before cutoff w) :
    ¬ disagree A B w := by
  have rejects (suffix : List Scalar) :
      ∀ n ∈ state.arena, (n.word ++ suffix).length ≤ depth+1 →
        Before cutoff (n.word ++ suffix) →
        A.AcceptsFrom n.left suffix → B.AcceptsSet n.right suffix := by
    induction suffix with
    | nil =>
        intro n hn _ _ yes
        have h := (ready.safe n hn).2
        have a : A.accept n.left = true := yes
        have b : B.acceptSet n.right = true := by simpa [danger,a] using h
        exact (B.acceptsSet_nil n.right).mpr b
    | cons c suffix ih =>
        intro n hn fits old yes
        obtain ⟨q,hq,continuation⟩ := yes
        obtain ⟨r,hr,le,left,right⟩ := parts.covers n.left c q hq
        have thenWord := RustSearchOrder.siblings_in_order n.word r c le
        have cEarlier : Before cutoff ((n.word ++ [r]) ++ suffix) :=
          before_down cutoff (RustSearchOrder.continuation_order thenWord _) (by
            simpa only [List.append_assoc,List.singleton_append] using old)
        have step : q ∈ A.step n.left r := left.symm ▸ hq
        have tail : B.AcceptsSet (B.post n.right r) suffix := by
          rcases Nat.lt_or_eq_of_le (ready.depthBound n hn) with prior | now
          · obtain ⟨next,used,dom⟩ := ready.expanded n hn prior r hr q step
            have ttl := RustSearchOrder.continuation_order dom.2.2 suffix
            have smaller := RustSearchOrder.shortlex_length ttl
            have nextFits : (next.word ++ suffix).length ≤ depth+1 := by
              simp only [List.length_append,List.length_cons,List.length_nil] at smaller fits ⊢
              omega
            exact B.acceptsSet_mono dom.2.1 suffix
              (ih next used nextFits (before_down cutoff ttl cEarlier) (dom.1.symm ▸ continuation))
          · have empty : suffix = [] := List.length_eq_zero_iff.mp (by
              simp only [List.length_append,List.length_cons,now] at fits
              omega)
            subst suffix
            obtain ⟨child,hchild,qeq,beq,weq⟩ :=
              layer_route_candidate A B reps depth state groups ready n hn now r hr q step
            have no := tested child hchild (by simpa only [weq,List.append_nil] using cEarlier)
            have a : A.accept child.left = true := by rw [qeq]; exact continuation
            have b : B.acceptSet child.right = true := by simpa [danger,a] using no
            exact (B.acceptsSet_nil _).mpr (beq ▸ b)
        exact (B.acceptsSet_cons n.right c suffix).mpr (right n.right ▸ tail)
  intro mismatch
  obtain ⟨q,hq,path⟩ := (A.subset_accepts_spec w).mp mismatch.1
  obtain ⟨n,hn,dom⟩ := ready.starts q hq
  have order : Shortlex (n.word ++ w) w := by
    simpa only [List.nil_append] using RustSearchOrder.continuation_order dom.2.2 w
  have h := rejects w n hn ((RustSearchOrder.shortlex_length order).trans length)
    (before_down cutoff order before) (dom.1.symm ▸ path)
  have yes := (B.subset_accepts_spec w).mpr (B.acceptsSet_mono dom.2.1 w h)
  rw [mismatch.2] at yes
  cases yes

def DepthSound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (d : Nat) :
    DepthStop σ τ → Prop
  | .timeout => True
  | .ready | .overflow => ∀ w, w.length ≤ d+1 → ¬ disagree A B w
  | .hit n => n.word.length = d+1 ∧ disagree A B n.word ∧
      ∀ w, disagree A B w → Shortlex n.word w

theorem checked_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps)
    (depth : Nat) (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) (out : DepthStop σ τ)
    (checks : Checked A B (layerCandidates A B reps groups) out) : DepthSound A B depth out := by
  cases out with
  | timeout => trivial
  | ready | overflow =>
      intro w hw
      exact no_earlier_from_checks A B reps parts depth state groups ready none
        (fun n hn _ => checks n hn) w hw trivial
  | hit node =>
      obtain ⟨prior,rest,shape,yes,old⟩ := checks
      have source : node ∈ layerCandidates A B reps groups := by
        rw [shape]
        exact List.mem_append_right _ List.mem_cons_self
      have len := layer_candidate_depth A B reps groups depth ready.groupDepth node source
      obtain ⟨g,hg,more⟩ := List.mem_flatMap.mp source
      obtain ⟨c,hc,hc'⟩ := List.mem_flatMap.mp more
      have real := (candidate_support A B state.arena g (ready.groupSoundness g hg) c node hc').1
      refine ⟨len,danger_sound A B node real yes,?_⟩
      intro w bad
      by_contra earlier
      have le : w.length ≤ depth+1 := by
        rcases WordOrder.total (scalars w) (scalars node.word) with le | gt
        · exact (RustSearchOrder.shortlex_length le).trans len.le
        · exact False.elim (earlier gt)
      apply no_earlier_from_checks A B reps parts depth state groups ready (some node.word) ?_ w le earlier bad
      intro n hn before
      rw [shape] at hn
      rcases List.mem_append.mp hn with past | future
      · exact old n past
      · have order := layer_ordered A B reps parts.sorted groups ready.groupOrder
        rw [shape] at order
        have suffix := (List.pairwise_append.mp order).2.1
        rcases List.mem_cons.mp future with rfl | later
        · exact False.elim (before (WordOrder.refl _))
        · exact False.elim (before ((List.pairwise_cons.mp suffix).1 n later))

theorem depth_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps) (clock : Clock) (rev : Bool)
    (depth : Nat) (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps depth state groups) (cap used : Nat) :
    DepthSound A B depth (scanDepth A B cap used (events A B reps clock rev depth groups) state false).stop := by
  apply checked_sound A B reps parts depth state groups ready
  rw [← events_candidates A B reps clock rev depth groups]
  exact scanDepth_checked A B cap used _ state false

inductive Stop where
  | left (word : List Scalar)
  | right (word : List Scalar)
  | timeout
  | stateLimit
  | exhausted
  | fuelLimit
  | next
  deriving DecidableEq

def resolve (a : DepthStop σ τ) (b : DepthStop τ σ) : Stop :=
  match a,b with
  | .timeout,_ | _,.timeout => .timeout
  | .hit l,.hit r => if Shortlex l.word r.word then .left l.word else .right r.word
  | .hit l,_ => .left l.word
  | _,.hit r => .right r.word
  | .overflow,_ | _,.overflow => .stateLimit
  | .ready,.ready => .next

def Difference (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (w : List Scalar) : Prop :=
  disagree A B w ∨ disagree B A w

def Sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : Stop → Prop
  | .left w => disagree A B w ∧ ∀ v, Difference A B v → Shortlex w v
  | .right w => disagree B A w ∧ ∀ v, Difference A B v → Shortlex w v
  | .exhausted => ∀ w, ¬ Difference A B w
  | _ => True

private theorem hit_vs_clear_left (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (depth : Nat)
    (node : Node σ τ) (hit : DepthSound A B depth (.hit node))
    (clear : ∀ v, v.length ≤ depth+1 → ¬ disagree B A v) :
    Sound A B (.left node.word) := by
  obtain ⟨length,yes,least⟩ := hit
  refine ⟨yes,fun v h => h.elim (least v) ?_⟩
  intro vbad
  by_cases short : v.length ≤ depth+1
  · exact False.elim (clear v short vbad)
  · exact Or.inl (by simp only [scalars,List.length_map,length]; omega)

private theorem hit_vs_clear_right (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (depth : Nat)
    (node : Node τ σ) (hit : DepthSound B A depth (.hit node))
    (clear : ∀ v, v.length ≤ depth+1 → ¬ disagree A B v) :
    Sound A B (.right node.word) := by
  obtain ⟨length,yes,least⟩ := hit
  refine ⟨yes,fun v h => h.elim ?_ (least v)⟩
  intro vbad
  by_cases short : v.length ≤ depth+1
  · exact False.elim (clear v short vbad)
  · exact Or.inl (by simp only [scalars,List.length_map,length]; omega)

theorem resolve_correct (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (depth : Nat)
    (left : DepthStop σ τ) (right : DepthStop τ σ)
    (one : DepthSound A B depth left) (two : DepthSound B A depth right) :
    Sound A B (resolve left right) := by
  cases left with
  | timeout => cases right <;> trivial
  | ready | overflow =>
    cases right with
    | ready | overflow | timeout => trivial
    | hit r => exact hit_vs_clear_right A B depth r two one
  | hit l =>
    cases right with
    | timeout => trivial
    | ready | overflow => exact hit_vs_clear_left A B depth l one two
    | hit r =>
        change Sound A B (if Shortlex l.word r.word then .left l.word else .right r.word)
        obtain ⟨_,leftHit,leftLeast⟩ := one
        obtain ⟨_,rightHit,rightLeast⟩ := two
        by_cases order : Shortlex l.word r.word
        · rw [ite_eq_left order]
          exact ⟨leftHit,fun v h => h.elim (leftLeast v) (fun h => order.trans (rightLeast v h))⟩
        · have reverse : Shortlex r.word l.word := by
            exact (WordOrder.total (scalars l.word) (scalars r.word)).elim
              (fun h => False.elim (order h)) id
          rw [ite_eq_right order]
          exact ⟨rightHit,fun v h => h.elim (fun h => reverse.trans (leftLeast v h)) (rightLeast v)⟩

omit [LinearOrder σ] [LinearOrder τ] in
theorem ready_resolve (a : DepthStop σ τ) (b : DepthStop τ σ) (h : resolve a b = .next) :
    a = .ready ∧ b = .ready := by
  cases a <;> cases b <;> simp_all [resolve]
  split at h <;> cases h

def readyState (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (after : ScanState σ τ) (groups : List (Group σ τ)) :
    List (Group σ τ) :=
  regroup B after.arena (layerCandidates A B reps groups)

def runLayers (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar) (cap : Nat) (clock : Clock) :
    Nat → Nat → ScanState σ τ → List (Group σ τ) → ScanState τ σ → List (Group τ σ) → Stop
  | fuel,d,a,as,b,bs =>
      if as.isEmpty && bs.isEmpty then .exhausted
      else if clock.deadline ≤ clock.beforeLayer d then .timeout
      else match fuel with
      | 0 => .fuelLimit
      | gas+1 =>
        let one := scanDepth A B cap b.arena.length (events A B reps clock false d as) a false
        let two := scanDepth B A cap one.after.arena.length (events B A reps clock true d bs) b false
        match resolve one.stop two.stop with
        | .next =>
          runLayers A B reps cap clock gas (d+1)
            one.after (readyState A B reps one.after as) two.after (readyState B A reps two.after bs)
        | result => result

theorem exhaustion_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (ab : Partition A B reps) (ba : Partition B A reps) (d : Nat)
    (a : ScanState σ τ) (b : ScanState τ σ)
    (one : LayerReady A B reps d a []) (two : LayerReady B A reps d b []) :
    Sound A B .exhausted := by
  intro w h
  exact h.elim (cut_rejects A B reps ab a.arena none (empty_frontier_cut A B reps d a one) w trivial)
    (cut_rejects B A reps ba b.arena none (empty_frontier_cut B A reps d b two) w trivial)

omit [LinearOrder σ] [LinearOrder τ] in
private theorem frontier_empty (as : List (Group σ τ)) (bs : List (Group τ σ))
    (h : (as.isEmpty && bs.isEmpty) = true) : as = [] ∧ bs = [] := by
  simpa using h

private theorem ready_advance (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (parts : Partition A B reps) (cap used : Nat) (clock : Clock)
    (rev : Bool) (d : Nat) (state : ScanState σ τ) (groups : List (Group σ τ))
    (ready : LayerReady A B reps d state groups)
    (checked : (scanDepth A B cap used (events A B reps clock rev d groups) state false).stop = .ready) :
    let after := (scanDepth A B cap used (events A B reps clock rev d groups) state false).after
    LayerReady A B reps (d+1) after (readyState A B reps after groups) := by
  have step := (scanDepth_regular A B cap used _ state false checked).2
  rw [events_candidates A B reps clock rev d groups] at step
  exact complete_layer_ready A B (cap-used) reps parts d state groups ready _ step

theorem runLayers_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (ab : Partition A B reps) (ba : Partition B A reps) (cap : Nat) (clock : Clock)
    (fuel d : Nat) (a : ScanState σ τ) (as : List (Group σ τ))
    (b : ScanState τ σ) (bs : List (Group τ σ))
    (left : LayerReady A B reps d a as) (right : LayerReady B A reps d b bs) :
    Sound A B (runLayers A B reps cap clock fuel d a as b bs) := by
  induction fuel generalizing d a as b bs with
  | zero =>
      rw [runLayers]
      by_cases empty : (as.isEmpty && bs.isEmpty) = true
      · rw [ite_eq_left empty]
        obtain ⟨rfl,rfl⟩ := frontier_empty as bs empty
        exact exhaustion_sound A B reps ab ba d a b left right
      · rw [ite_eq_right empty]
        split <;> trivial
  | succ gas ih =>
      rw [runLayers]
      by_cases empty : (as.isEmpty && bs.isEmpty) = true
      · rw [ite_eq_left empty]
        obtain ⟨rfl,rfl⟩ := frontier_empty as bs empty
        exact exhaustion_sound A B reps ab ba d a b left right
      · rw [ite_eq_right empty]
        by_cases expired : clock.deadline ≤ clock.beforeLayer d
        · rw [ite_eq_left expired]; trivial
        · rw [ite_eq_right expired]
          let one := scanDepth A B cap b.arena.length (events A B reps clock false d as) a false
          let two := scanDepth B A cap one.after.arena.length (events B A reps clock true d bs) b false
          change Sound A B (match resolve one.stop two.stop with
            | .next => runLayers A B reps cap clock gas (d+1)
                one.after (readyState A B reps one.after as) two.after (readyState B A reps two.after bs)
            | result => result)
          have resolved := resolve_correct A B d one.stop two.stop
            (depth_sound A B reps ab clock false d a as left cap b.arena.length)
            (depth_sound B A reps ba clock true d b bs right cap one.after.arena.length)
          cases mark : resolve one.stop two.stop with
          | next =>
              obtain ⟨first,second⟩ := ready_resolve one.stop two.stop mark
              exact ih _ _ _ _ _
                (ready_advance A B reps ab cap b.arena.length clock false d a as left first)
                (ready_advance B A reps ba cap one.after.arena.length clock true d b bs right second)
          | left | right | timeout | stateLimit | exhausted | fuelLimit =>
              rw [mark] at resolved
              exact resolved

instance (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (w : List Scalar) :
    Decidable (disagree A B w) := by
  unfold disagree
  infer_instance

def check (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar) (cap fuel : Nat)
    (clock : Clock) : Stop :=
  if disagree A B [] then .left []
  else if disagree B A [] then .right []
  else
    let a := initialState A B
    let b := initialState B A
    if cap < a.arena.length + b.arena.length then .stateLimit
    else runLayers A B reps cap clock fuel 0 a (initialGroups A B) b (initialGroups B A)

theorem check_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (ab : Partition A B reps) (ba : Partition B A reps) (cap fuel : Nat) (clock : Clock) :
    Sound A B (check A B reps cap fuel clock) := by
  have nil_le (v : List Scalar) : Shortlex [] v := by
    cases v with
    | nil => exact WordOrder.refl _
    | cons c rest => exact Or.inl (by simp [scalars])
  unfold check
  split
  · rename_i found
    exact ⟨found,fun v _ => nil_le v⟩
  · rename_i leftSafe
    split
    · rename_i found
      exact ⟨found,fun v _ => nil_le v⟩
    · rename_i rightSafe
      simp only
      split
      · trivial
      · exact runLayers_sound A B reps ab ba cap clock fuel 0 _ _ _ _
          (initial_layer_ready A B reps leftSafe) (initial_layer_ready B A reps rightSafe)

section Budget
variable [Fintype σ] [Fintype τ]

def capacity (σ τ : Type) [Fintype σ] [Fintype τ] : Nat :=
  Fintype.card (σ × Finset τ)

def Charged (s : ScanState σ τ) : Prop :=
  s.arena.length ≤ (AntichainComplete.coveredPairs s.chain).card

theorem charged_bound (s : ScanState σ τ) (h : Charged s) :
    s.arena.length ≤ capacity σ τ :=
  h.trans (Finset.card_le_univ _)

theorem initial_charged (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : Charged (initialState A B) := by
  have bound : (A.start.image (fun q => (q,B.start))).card ≤
      (AntichainComplete.coveredPairs (initialState A B).chain).card := by
    apply Finset.card_le_card
    intro pair hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    apply (AntichainComplete.coveredPairs_mem _ _).mpr
    refine ⟨(q,B.start),?_,rfl,Finset.Subset.refl _⟩
    exact Finset.mem_image.mpr ⟨⟨q,B.start,[],none⟩, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨q,(Finset.mem_sort _).mpr hq,rfl⟩),rfl⟩
  simpa [Charged,initialState,initialArena,Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] using bound

def Nonexpiring (clock : Clock) : Prop :=
  (∀ d, clock.beforeLayer d < clock.deadline) ∧
  (∀ rev d i, clock.atGroup rev d i < clock.deadline) ∧
  (∀ rev d i j, clock.atPart rev d i j < clock.deadline)

omit [Fintype σ] [Fintype τ] in
theorem events_uninterrupted (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (clock : Clock) (live : Nonexpiring clock) (rev : Bool) (d : Nat) (groups : List (Group σ τ)) :
    none ∉ events A B reps clock rev d groups := by
  simp [events,expiration,Nat.not_le.mpr (live.2.1 rev d _),Nat.not_le.mpr (live.2.2 rev d _ _)]

theorem scanDepth_space (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (cap used : Nat)
    (room : capacity σ τ + used ≤ cap) (ev : List (Option (Node σ τ))) (live : none ∉ ev)
    (s : ScanState σ τ) (charged : Charged s) :
    let out := scanDepth A B cap used ev s false
    Charged out.after ∧ (∃ suffix, out.after.arena = s.arena ++ suffix) ∧
      (out.stop = .ready ∨ ∃ n, out.stop = .hit n) := by
  induction ev generalizing s with
  | nil => exact ⟨charged,⟨[],by simp [scanDepth]⟩,Or.inl rfl⟩
  | cons e ev ih =>
      have remaining : none ∉ ev := fun h => live (List.mem_cons_of_mem _ h)
      cases e with
      | none => exact False.elim (live List.mem_cons_self)
      | some n =>
        simp only [scanDepth]
        by_cases bad : danger A B n = true
        · rw [ite_eq_left bad]
          exact ⟨charged,⟨[],by simp⟩,Or.inr ⟨n,rfl⟩⟩
        · rw [ite_eq_right bad]
          by_cases known : Antichain.Covered s.chain n.left n.right
          · rw [ite_eq_left known]
            exact ih remaining s charged
          · rw [ite_eq_right known]
            let next : ScanState σ τ := ⟨s.arena ++ [n],Antichain.insertMinimal s.chain n.left n.right⟩
            have grows := AntichainComplete.coveredPairs_strict s.chain (n.left,n.right) known
            have paid : Charged next := by
              have old : s.arena.length ≤ (AntichainComplete.coveredPairs s.chain).card := charged
              simpa [Charged,next] using Nat.succ_le_of_lt (old.trans_lt grows)
            have bound := charged_bound next paid
            simp only [next,List.length_append,List.length_cons,List.length_nil] at bound
            rw [ite_eq_right (show ¬ cap ≤ s.arena.length + used by omega)]
            obtain ⟨valid,⟨suffix,shape⟩,result⟩ := ih remaining next paid
            exact ⟨valid,⟨n :: suffix,by
              rw [shape]
              exact List.append_assoc s.arena [n] suffix⟩,result⟩

def Definitive : Stop → Prop
  | .left _ | .right _ | .exhausted => True
  | _ => False

omit [LinearOrder σ] [LinearOrder τ] [Fintype σ] [Fintype τ] in
theorem resolve_space (a : DepthStop σ τ) (b : DepthStop τ σ)
    (one : a = .ready ∨ ∃ n, a = .hit n) (two : b = .ready ∨ ∃ n, b = .hit n) :
    resolve a b = .next ∨ Definitive (resolve a b) := by
  rcases one with rfl | ⟨n,rfl⟩ <;> rcases two with rfl | ⟨m,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr trivial
  · exact Or.inr trivial
  · right
    change Definitive (if Shortlex n.word m.word then .left n.word else .right m.word)
    split <;> trivial

omit [Fintype σ] [Fintype τ] in
private theorem advance_consumes (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (d : Nat) (s after : ScanState σ τ) (groups : List (Group σ τ))
    (old : LayerReady A B reps d s groups)
    (new : LayerReady A B reps (d+1) after (readyState A B reps after groups))
    (extension : ∃ suffix, after.arena = s.arena ++ suffix) :
    s.arena.length ≤ after.arena.length ∧
      (readyState A B reps after groups ≠ [] → s.arena.length < after.arena.length) := by
  obtain ⟨suffix,shape⟩ := extension
  have le : s.arena.length ≤ after.arena.length := by simp [shape]
  refine ⟨le,?_⟩
  intro nonempty
  by_contra! same
  have suffixEmpty : suffix = [] := List.length_eq_zero_iff.mp (by
    rw [shape,List.length_append] at same
    omega)
  have sameArena : after.arena = s.arena := by simp [shape,suffixEmpty]
  cases form : readyState A B reps after groups with
  | nil => exact nonempty form
  | cons g gs =>
      have member : g ∈ readyState A B reps after groups := form ▸ List.mem_cons_self
      have hasRows := (List.mem_filter.mp member).2
      cases rows : g.lefts with
      | nil => simp [rows] at hasRows
      | cons row rest =>
          obtain ⟨n,indexed,_,word,_,_⟩ :=
            new.groupSoundness g member row (rows ▸ List.mem_cons_self)
          have seen : n ∈ s.arena := by
            rw [← sameArena]
            exact List.mem_of_getElem? indexed
          have oldDepth := old.depthBound n seen
          have newDepth := new.groupDepth g member
          rw [word,newDepth] at oldDepth
          omega

theorem runLayers_definitive (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (reps : List Scalar)
    (ab : Partition A B reps) (ba : Partition B A reps) (cap : Nat)
    (budget : capacity σ τ + capacity τ σ ≤ cap) (clock : Clock) (live : Nonexpiring clock)
    (fuel d : Nat) (a : ScanState σ τ) (as : List (Group σ τ))
    (b : ScanState τ σ) (bs : List (Group τ σ))
    (left : LayerReady A B reps d a as) (right : LayerReady B A reps d b bs)
    (ca : Charged a) (cb : Charged b)
    (gasEnough : capacity σ τ + capacity τ σ < fuel + a.arena.length + b.arena.length) :
    Definitive (runLayers A B reps cap clock fuel d a as b bs) := by
  induction fuel generalizing d a as b bs with
  | zero =>
      have l := charged_bound a ca
      have r := charged_bound b cb
      omega
  | succ gas ih =>
      rw [runLayers]
      by_cases empty : (as.isEmpty && bs.isEmpty) = true
      · rw [ite_eq_left empty]; trivial
      · rw [ite_eq_right empty,ite_eq_right (Nat.not_le.mpr (live.1 d))]
        let one := scanDepth A B cap b.arena.length (events A B reps clock false d as) a false
        let two := scanDepth B A cap one.after.arena.length (events B A reps clock true d bs) b false
        let nextA := readyState A B reps one.after as
        let nextB := readyState B A reps two.after bs
        change Definitive (match resolve one.stop two.stop with
          | .next => runLayers A B reps cap clock gas (d+1) one.after nextA two.after nextB
          | result => result)
        have rightBound := charged_bound b cb
        have hOne := scanDepth_space A B cap b.arena.length (by omega)
          _ (events_uninterrupted A B reps clock live false d as) _ ca
        change Charged one.after ∧ _ at hOne
        have leftBound := charged_bound one.after hOne.1
        have hTwo := scanDepth_space B A cap one.after.arena.length (by omega)
          _ (events_uninterrupted B A reps clock live true d bs) _ cb
        change Charged two.after ∧ _ at hTwo
        rcases resolve_space one.stop two.stop hOne.2.2 hTwo.2.2 with next | terminal
        · rw [next]
          obtain ⟨first,second⟩ := ready_resolve one.stop two.stop next
          have ra := ready_advance A B reps ab cap b.arena.length clock false d a as left first
          have rb := ready_advance B A reps ba cap one.after.arena.length clock true d b bs right second
          by_cases done : (nextA.isEmpty && nextB.isEmpty) = true
          · cases gas <;> rw [runLayers,ite_eq_left done] <;> trivial
          · have consumeA := advance_consumes A B reps d a one.after as left ra hOne.2.1
            have consumeB := advance_consumes B A reps d b two.after bs right rb hTwo.2.1
            have grows : a.arena.length + b.arena.length < one.after.arena.length + two.after.arena.length := by
              by_cases ae : nextA = []
              · have bn : nextB ≠ [] := by
                  intro be
                  exact done (by simp [ae,be])
                have more := consumeB.2 bn
                have le := consumeA.1
                omega
              · have more := consumeA.2 ae
                have le := consumeB.1
                omega
            exact ih _ _ _ _ _ ra rb hOne.1 hTwo.1 (by omega)
        · cases result : resolve one.stop two.stop <;> rw [result] at terminal <;>
            exact (by first | exact terminal | exact False.elim terminal)

theorem bounded_layer_contract (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (ab : Partition A B reps) (ba : Partition B A reps)
    (cap fuel : Nat) (clock : Clock) :
    Sound A B (check A B reps cap fuel clock) ∧
    (capacity σ τ + capacity τ σ ≤ cap →
      capacity σ τ + capacity τ σ < fuel → Nonexpiring clock →
      Definitive (check A B reps cap fuel clock)) := by
  refine ⟨check_sound A B reps ab ba cap fuel clock,?_⟩
  intro budget gasEnough live
  unfold check
  split
  · trivial
  · rename_i leftSafe
    split
    · trivial
    · rename_i rightSafe
      let a := initialState A B
      let b := initialState B A
      change Definitive (if cap < a.arena.length + b.arena.length then .stateLimit
        else runLayers A B reps cap clock fuel 0 a (initialGroups A B) b (initialGroups B A))
      have ca := initial_charged A B
      have cb := initial_charged B A
      have la := charged_bound a ca
      have lb := charged_bound b cb
      rw [ite_eq_right (show ¬ cap < a.arena.length + b.arena.length by omega)]
      exact runLayers_definitive A B reps ab ba cap budget clock live fuel 0
        a (initialGroups A B) b (initialGroups B A)
        (initial_layer_ready A B reps leftSafe) (initial_layer_ready B A reps rightSafe)
        ca cb (by omega)

end Budget

theorem reversed_partition {ra rb : RustNfaArena.Resources} {a b : RustNfaArena.Nfa}
    (awf : RustNfaArena.NfaWF ra a) (bwf : RustNfaArena.NfaWF rb b) :
    Partition (preparedMachine b) (preparedMachine a)
      (RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)) := by
  have rev := source_partitions bwf awf
  refine ⟨RustDerivativeSearch.symbolic_sorted _,?_⟩
  intro q c t edge
  obtain ⟨r,hr,le,fromLeft,fromRight⟩ := rev.covers q c t edge
  refine ⟨r,?_ ,le,fromLeft,fromRight⟩
  rw [RustDerivativeSearch.symbolic_mem] at hr ⊢
  constructor
  · simpa [RustIntervals.boundaries,RustIntervals.rawBoundaries, List.flatten_append,
      List.flatMap_append,or_left_comm,or_assoc,or_comm] using hr.1
  · simpa [or_comm] using hr.2

theorem prepared_bounded_layer_contract {ra rb : RustNfaArena.Resources} {a b : RustNfaArena.Nfa}
    (awf : RustNfaArena.NfaWF ra a) (bwf : RustNfaArena.NfaWF rb b)
    (cap fuel : Nat) (clock : Clock) :
    let A := preparedMachine a
    let B := preparedMachine b
    let reps := RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)
    Sound A B (check A B reps cap fuel clock) ∧
      (capacity (Fin a.states.length) (Fin b.states.length) +
        capacity (Fin b.states.length) (Fin a.states.length) ≤ cap →
       capacity (Fin a.states.length) (Fin b.states.length) +
        capacity (Fin b.states.length) (Fin a.states.length) < fuel →
       Nonexpiring clock → Definitive (check A B reps cap fuel clock)) :=
  bounded_layer_contract _ _ _ (source_partitions awf bwf) (reversed_partition awf bwf) cap fuel clock

end RegexRel.RustAntichainEquivalence
