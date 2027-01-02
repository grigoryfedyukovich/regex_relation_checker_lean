import RegexRel.OneReader.RelocateFrame

/-! A full assignment activates a previously uninitialized local. Before
that assignment, relocation can pair the other cells and require the code
to neither read nor borrow the omitted local. This permits reusing an old
run whose private initial return placeholder differs from the live frame. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def without (ρ : Map) (local_ : Nat) : Map where
  cell r q p := r ≠ local_ ∧ ρ r q p
  tok := ρ.tok

theorem without_fit {ρ : Map} {local_ : Nat} (fit : ρ.Fit) : (without ρ local_).Fit :=
  ⟨fun a b => fit.one a.2 b.2, fun a b => fit.inj a.2 b.2⟩

mutual
theorem same_without {ρ : Map} {local_ : Nat} : ∀ {v V : Val}, Same (without ρ local_) v V → Same ρ v V
  | _, _, .nat n => .nat n
  | _, _, .bool b => .bool b
  | _, _, .str t => .str t
  | _, _, .int n => .int n
  | _, _, .char c => .char c
  | _, _, .erased p => .erased p
  | _, _, .released => .released
  | _, _, .node t fields => .node t (sameList_without fields)
  | _, _, .ref p pair => .ref p pair.2
  | _, _, .dyn t p flat pair => .dyn t p flat pair.2
  | _, _, .token t r p looked => .token t r p looked
  | _, _, .box t a p pair => .box t a p pair.2
  | _, _, .raw k a p pair => .raw k a p pair.2

theorem sameList_without {ρ : Map} {local_ : Nat} :
    ∀ {xs ys}, SameL (without ρ local_) xs ys → SameL ρ xs ys
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (same_without head) (sameList_without tail)
end

theorem kept_without {ρ : Map} {local_ : Nat} {s S : Store} (fit : ρ.Fit) (mark : ρ local_ local_ [])
    (kept : Kept (without ρ local_) s S) : Kept ρ s S := by
  intro q
  refine ⟨fun free => (kept q).1 (fun r p pair => free r p pair.2), fun r p pair => ?_⟩
  by_cases other : r ≠ local_
  · exact (kept q).2 r p ⟨other,pair⟩
  · have h : r = local_ := Classical.not_not.mp other
    subst r
    obtain ⟨rfl,rfl⟩ := fit.one pair mark
    exact ⟨S q,rfl⟩

def wholeLocal (r : Nat) : Loc := ⟨r,[]⟩

theorem whole_store (r : Nat) (s : Store) (v : Val) :
    store s (wholeLocal r) v = some (s.set r v) := rfl

theorem activate {ρ : Map} {local_ : Nat} {s S : Store} {v V : Val}
    (fit : ρ.Fit) (mark : ρ local_ local_ []) (rel : Rel (without ρ local_) s S)
    (same : Same (without ρ local_) v V) :
    Rel ρ (s.set local_ v) (S.set local_ V) ∧ Kept ρ S (S.set local_ V) := by
  refine ⟨?_,?_⟩
  · intro r q p pair
    by_cases dead : r = local_
    · subst r
      obtain ⟨rfl,rfl⟩ := fit.one pair mark
      exact ⟨V,by simp [sub,Store.set],by simpa [Store.set] using same_without same⟩
    · have away : q ≠ local_ := fun eq => dead (fit.inj (eq ▸ pair) mark)
      obtain ⟨x,seen,holds⟩ := rel r q p ⟨dead,pair⟩
      exact ⟨x,by simpa [Store.set,away] using seen,by simpa [Store.set,dead] using same_without holds⟩
  · intro q
    by_cases same : q = local_
    · subst q
      refine ⟨fun free => False.elim (free local_ [] mark),fun r p pair => ?_⟩
      have eq : r = local_ := fit.inj pair mark
      subst r
      obtain ⟨_,rfl⟩ := fit.one pair mark
      exact ⟨V,by simp [put,Store.set]⟩
    · refine ⟨fun _ => by simp [Store.set,same],fun r p pair => ?_⟩
      have away : r ≠ local_ := fun eq => same (fit.one (eq ▸ pair) mark).1
      obtain ⟨x,seen,_⟩ := rel r q p ⟨away,pair⟩
      exact ⟨x,by simpa [Store.set,same] using put_same seen⟩

theorem whole_fixed {ρ : Map} {r : Nat} (mark : ρ r r []) : Loc.Fixed ρ (wholeLocal r) :=
  ⟨mark,by simp [wholeLocal]⟩

variable {ρ : Map} {r : Nat} {w W : World}

structure DormantOps (ρ : Map) (r : Nat) (w W : World) : Prop where
  full : Ops ρ w W
  before : Ops (without ρ r) w W

structure DormantAnswers (ρ : Map) (r : Nat) (W : World) (call : CallRecord) : Prop where
  full : Answers ρ W call
  before : Answers (without ρ r) W call

abbrev PlaceBefore (ρ : Map) (r : Nat) (p : Loc) : Prop :=
  p = wholeLocal r ∨ Loc.Fixed (without ρ r) p

abbrev AssignmentBefore (ρ : Map) (r : Nat) (assignment : Loc × Rhs) : Prop :=
  PlaceBefore ρ r assignment.1 ∧ Rhs.Fixed (without ρ r) assignment.2

def assignmentWrites (r : Nat) (x : Loc × Rhs) : Bool := decide (x.1 = wholeLocal r)

theorem assignmentWrites_yes {r x} (flag : assignmentWrites r x = true) : x.1 = wholeLocal r :=
  of_decide_eq_true flag

theorem assign_before (fit : ρ.Fit) (mark : ρ r r []) (ops : DormantOps ρ r w W)
    (g : List (Loc × Rhs))
    (full : ∀ x ∈ g, Loc.Fixed ρ x.1 ∧ Rhs.Fixed ρ x.2)
    (before : ∀ x ∈ g, AssignmentBefore ρ r x)
    {s S t : Store} (rel : Rel (without ρ r) s S) (ran : assignAll w s g = some t) :
    ∃ T, assignAll W S g = some T ∧ Kept ρ S T ∧
      if g.any (assignmentWrites r) then Rel ρ t T else Rel (without ρ r) t T := by
  induction g generalizing s S with
  | nil =>
    simp only [assignAll,List.foldlM_nil,Pure.pure,Option.some.injEq] at ran
    subst t
    exact ⟨S,rfl,kept_without fit mark (Kept.refl rel),rel⟩
  | cons x xs ih =>
    obtain ⟨p,a⟩ := x
    simp only [assignAll,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ran
    obtain ⟨u,⟨v,value,wrote⟩,rest⟩ := ran
    have checked := before (p,a) (by simp)
    obtain ⟨V,value',same⟩ := rhs_moves ops.before rel checked.2 value
    by_cases target : p = wholeLocal r
    · subst p
      rw [whole_store] at wrote
      cases Option.some.inj wrote
      obtain ⟨holds,kept⟩ := activate fit mark rel same
      obtain ⟨T,done,related,stays⟩ := assign_moves fit ops.full
        (fun y mem => full y (by simp [mem])) holds rest
      refine ⟨T,?_,kept.trans stays,?_⟩
      · simpa only [assignAll,List.foldlM_cons,Bind.bind,value',Option.bind_some,whole_store] using done
      · simpa [List.any_cons,assignmentWrites] using related
    · have at_ := checked.1.resolve_left target
      obtain ⟨U,found,holds,kept⟩ := store_moves (without_fit fit) rel at_ same wrote
      obtain ⟨T,done,stays,related⟩ := ih (fun x mem => full x (by simp [mem]))
        (fun x mem => before x (by simp [mem])) holds rest
      refine ⟨T,?_,(kept_without fit mark kept).trans stays,?_⟩
      · simpa only [assignAll,List.foldlM_cons,Bind.bind,value',Option.bind_some,found] using done
      · have no : assignmentWrites r (p,a) = false := by
          change decide (p = wholeLocal r) = false
          exact decide_eq_false target
        rw [List.any_cons,no]
        exact related

def successors : End → List Nat
  | .goto n | .call _ _ _ n | .drop _ n | .check _ _ n => [n]
  | .switch _ arms fallback => arms.map Prod.snd ++ fallback.toList
  | _ => []

theorem recorded_successor {w : World} {e : End} {pc n : Nat} {s t : Store} {calls : List CallRecord}
    (ran : recordedNext w pc s e = some ((n,t),calls)) : n ∈ successors e := by
  cases e with
  | ret | stop => contradiction
  | goto d => have h := congrArg (fun result => result.map (fun p => p.1.1)) ran; simpa [recordedNext,End.next,successors] using h.symm
  | check _ _ d =>
    obtain ⟨step,next,eq⟩ := Option.map_eq_some_iff.mp ran
    cases Option.some.inj (congrArg (fun result => some result.1) eq)
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at next
    obtain ⟨_,_,next⟩ := next
    split at next
    · have h := congrArg (fun result => result.map Prod.fst) next
      simpa [successors] using h.symm
    · contradiction
  | call _ _ _ d =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨_,_,_,_,_,_,⟨rfl,_⟩,_⟩ := ran
    simp [successors]
  | drop _ d =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨_,_,_,_,_,done,rfl,_⟩ := ran
    unfold finishDrop at done
    split at done
    · simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨_,_,_,_,rfl,_⟩ := done
      simp [successors]
    · contradiction
  | switch a arms fallback =>
    obtain ⟨step,found,eq⟩ := Option.map_eq_some_iff.mp ran
    have stepEq : step = (n,t) := congrArg Prod.fst eq
    subst step
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at found
    obtain ⟨_,_,found⟩ := found
    split at found
    · rename_i p mem
      have pair := Option.some.inj found
      exact List.mem_append_left _ (List.mem_map.mpr ⟨p,List.mem_of_find?_eq_some mem,(Prod.mk.inj pair).1⟩)
    · obtain ⟨_,chosen,pair⟩ := Option.map_eq_some_iff.mp found
      exact List.mem_append_right _ (by simpa [(Prod.mk.inj pair).1] using (Option.mem_toList.mpr chosen))

def BeforeEnd (ρ : Map) (r : Nat) (ready : Nat → Prop) (end_ : End) : Prop :=
  (∃ name args n, end_ = .call (wholeLocal r) name args n ∧
    ∀ a ∈ args, Arg.Fixed (without ρ r) a) ∨
  (end_ ≠ .ret ∧ End.Fixed (without ρ r) end_ ∧ ∀ n ∈ successors end_, ready n)

def BeforeCode (ρ : Map) (r : Nat) (ready : Nat → Prop) (g : List Code) : Prop :=
  ∀ pc block, g[pc]? = some block → ready pc →
    (∀ x ∈ block.body, AssignmentBefore ρ r x) ∧
    (block.body.any (assignmentWrites r) = true ∨ BeforeEnd ρ r ready block.last)

theorem next_before (fit : ρ.Fit) (mark : ρ r r []) (ops : DormantOps ρ r w W)
    {ready : Nat → Prop} {pc n : Nat} {s S t : Store} {e : End} {records : List CallRecord}
    (before : BeforeEnd ρ r ready e) (rel : Rel (without ρ r) s S)
    (ran : recordedNext w pc s e = some ((n,t),records))
    (answers : ∀ c ∈ records, DormantAnswers ρ r W c) :
    ∃ T, e.next W S = some (n,T) ∧ Kept ρ S T ∧
      (Rel ρ t T ∨ (ready n ∧ Rel (without ρ r) t T)) := by
  rcases before with ⟨name,args,destination,rfl,checked⟩ | ⟨_,fixed,hop⟩
  · simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq,whole_store] at ran
    obtain ⟨vs,read,⟨v,old⟩,called,ran⟩ := ran
    obtain ⟨_,rfl,⟨rfl,rfl⟩,rfl⟩ := ran
    obtain ⟨VS,seen,moved⟩ := args_move ops.before rel checked read
    obtain ⟨V,U,result,related,holds,kept⟩ := (answers ⟨pc,name,vs,s,v,old,false⟩ (by simp)).before VS S moved rel
    obtain ⟨active,done⟩ := activate fit mark holds related
    exact ⟨U.set r V,by simp [End.next,seen,result,whole_store],
      (kept_without fit mark kept).trans done,Or.inl active⟩
  · obtain ⟨T,done,good,kept⟩ := next_moves (without_fit fit) ops.before rel fixed ran
      (fun c mem => (answers c mem).before)
    exact ⟨T,done,kept_without fit mark kept,Or.inr ⟨hop _ (recorded_successor ran),good⟩⟩

/-- Transfer the old run until its first full write, then apply ordinary
relocation. The checked control-flow region is closed under all earlier
edges and contains no return without an initializing assignment. -/
theorem run_moves_dead (fit : ρ.Fit) (mark : ρ r r []) (ops : DormantOps ρ r w W)
    {g : List Code} {ready : Nat → Prop}
    (fixed : ∀ c ∈ g, Code.Fixed ρ c) (checked : BeforeCode ρ r ready g)
    {fuel pc : Nat} {s S t : Store} {records : List CallRecord}
    (readyPc : ready pc) (start : Rel (without ρ r) s S)
    (ran : runCalls w g fuel pc s = some (t,records))
    (answers : ∀ c ∈ records, DormantAnswers ρ r W c) :
    ∃ T, run W g fuel pc S = some T ∧ Rel ρ t T ∧ Kept ρ S T := by
  induction fuel generalizing pc s S records with
  | zero => simp [runCalls] at ran
  | succ fuel ih =>
    simp only [runCalls,Bind.bind,Option.bind_eq_some_iff] at ran
    obtain ⟨block,found,u,body,ran⟩ := ran
    have here := fixed block (List.mem_of_getElem? found)
    obtain ⟨before,tailChecked⟩ := checked pc block found readyPc
    obtain ⟨U,done,kept,related⟩ := assign_before fit mark ops block.body here.1 before start body
    by_cases wrote : block.body.any (assignmentWrites r) = true
    · simp [wrote] at related
      split at ran
      · rename_i ret
        simp only [Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨U,by simp [run,found,done,ret],related,kept⟩
      · rename_i live
        simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨⟨⟨q,z⟩,first⟩,step,⟨result,rest⟩,tail,rfl,rfl⟩ := ran
        obtain ⟨Z,step',phase,kept'⟩ := next_moves fit ops.full related here.2 step
          (fun c mem => (answers c (List.mem_append_left _ mem)).full)
        obtain ⟨T,ran',good,more⟩ := run_moves fit ops.full fixed phase tail
          (fun c mem => (answers c (List.mem_append_right _ mem)).full)
        exact ⟨T,by simp [run,found,done,live,step',ran'],good,(kept.trans kept').trans more⟩
    · simp [wrote] at related
      have checkedLast := tailChecked.resolve_left wrote
      have live : block.last ≠ .ret := by
        rcases checkedLast with ⟨_,_,_,h,_⟩ | ⟨h,_⟩
        · simp [h]
        · exact h
      simp only [live,↓reduceIte,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨⟨⟨q,z⟩,first⟩,step,⟨result,rest⟩,tail,rfl,rfl⟩ := ran
      obtain ⟨Z,step',kept',phase⟩ := next_before fit mark ops checkedLast related step
        (fun c mem => answers c (List.mem_append_left _ mem))
      have reached : ∃ T, run W g fuel q Z = some T ∧ Rel ρ result T ∧ Kept ρ Z T := by
        rcases phase with active | ⟨ready,hold⟩
        · exact run_moves fit ops.full fixed active tail
            (fun c mem => (answers c (List.mem_append_right _ mem)).full)
        · exact ih ready hold tail (fun c mem => answers c (List.mem_append_right _ mem))
      obtain ⟨T,ran',good,more⟩ := reached
      exact ⟨T,by simp [run,found,done,live,step',ran'],good,(kept.trans kept').trans more⟩

end RegexRel.OneReader.Relocate
