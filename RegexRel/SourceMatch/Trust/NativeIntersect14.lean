module

public import RegexRel.SourceMatch.Trust.NativeGrow14
public import RegexRel.SourceMatch.Trust.MirIntersectAdmission14

/-! Execution of the captured two-index intersection with byte-backed
operands and an empty byte-backed result Vec. Each iteration reloads
the indexed source intervals from the current heap. The constructor
return is pushed before the appropriate index advances. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeIntersect14

open MirIntervalBytes14 (readInterval)
open MirNormalization14 (WordInterval project)
open MirIntersect14 (allowed common)
open MirUnion14 (index_of_suffix inside_of_suffix advance_suffix)
open NativeDomain14 (Slot fetch apart)
open NativeGrow14 (State push fold)

def appendCommon (a b : Slot) (s : State) (left right : WordInterval) : Option State := do
  let item := common left right
  if item.lo.val ≤ item.hi.val then
    let .interval lo hi ← MirInterval14.result (MirInterval14.entry item.lo item.hi) | none
    push [a,b] s ⟨lo,hi⟩
  else some s

def loop (a b : Slot) (leftLen rightLen : Nat) : Nat → Nat → Nat → State → Option State
  | 0,_,_,_ => none
  | fuel+1,i,j,s => do
    if i < leftLen ∧ j < rightLen then
      let left ← readInterval s.bytes (a.region.data+8*i)
      let right ← readInterval s.bytes (b.region.data+8*j)
      let next ← appendCommon a b s left right
      if left.hi.val < right.hi.val then
        if i+1 < 2^64 then loop a b leftLen rightLen fuel (i+1) j next else none
      else
        if j+1 < 2^64 then loop a b leftLen rightLen fuel i (j+1) next else none
    else some s

def Separated (a b d : Slot) : Prop := apart a b ∧ apart a d ∧ apart b d

instance (a b d : Slot) : Decidable (Separated a b d) := by
  unfold Separated
  infer_instance

def intersect (a b : Slot) (s : State) : Option State := do
  if Separated a b s.slot then
    let left ← fetch s.bytes a
    let right ← fetch s.bytes b
    let [] ← fetch s.bytes s.slot | none
    loop a b left.length right.length (left.length+right.length+1) 0 0 s
  else none

/-- Reject modified MIR before accessing the byte-backed state. -/
def pinned (rows : List String) (a b : Slot) (s : State) : Option State := do
  let _ ← MirIntersectAdmission14.load rows
  intersect a b s

/-! These lists specify the emission sequence for the refinement theorems.
The executable loop obtains its operands directly from interval addresses. -/

def commonWords (a b : WordInterval) : List WordInterval :=
  if allowed a b then [common a b] else []

def intersectWords (left right : List WordInterval) : List WordInterval :=
  match left,right with
  | [],_ | _,[] => []
  | a::as,b::bs =>
    commonWords a b ++
      (if a.hi.val < b.hi.val then intersectWords as (b::bs) else intersectWords (a::as) bs)
termination_by left.length+right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

private theorem commonWords_project (a b : WordInterval) (rest : List Interval) :
    (commonWords a b).map project ++ rest =
      RustCharsetIntersection.emit (project a) (project b) rest := by
  have test : allowed a b ↔
      (RustCharsetIntersection.common (project a) (project b)).lo ≤
        (RustCharsetIntersection.common (project a) (project b)).hi := by
    rw [← MirIntersect14.common_project]
    rfl
  by_cases emits : allowed a b
  · simp [commonWords,emits,RustCharsetIntersection.emit,test.mp emits,
      MirIntersect14.common_project]
  · exact (by simp [commonWords,emits,RustCharsetIntersection.emit,show ¬ _ from
      fun h => emits (test.mpr h)])

theorem intersectWords_project (left right : List WordInterval) :
    (intersectWords left right).map project =
      RustCharsetIntersection.intersect (left.map project) (right.map project) := by
  cases left with
  | nil => simp [intersectWords,RustCharsetIntersection.intersect]
  | cons a as =>
    cases right with
    | nil => simp [intersectWords,RustCharsetIntersection.intersect]
    | cons b bs =>
      rw [intersectWords,List.map_append,List.map_cons,List.map_cons,RustCharsetIntersection.intersect]
      by_cases leftFirst : a.hi.val < b.hi.val
      · have tested : (project a).hi < (project b).hi := leftFirst
        rw [ite_eq_left leftFirst,ite_eq_left tested,intersectWords_project as (b::bs)]
        exact commonWords_project _ _ _
      · have tested : ¬ (project a).hi < (project b).hi := leftFirst
        rw [ite_eq_right leftFirst,ite_eq_right tested,intersectWords_project (a::as) bs]
        exact commonWords_project _ _ _
termination_by left.length+right.length
decreasing_by all_goals (simp_all only [List.length_cons]; omega)

private theorem appendCommon_eq_fold (a b : Slot) (s : State) (left right : WordInterval) :
    appendCommon a b s left right = fold [a,b] s (commonWords left right) := by
  by_cases h : (common left right).lo.val ≤ (common left right).hi.val
  · simp [appendCommon,commonWords,MirIntersect14.allowed,MirInterval14.return_exact,h,fold]
  · simp [appendCommon,commonWords,MirIntersect14.allowed,h,fold]

/-- The runtime loop and byte-writing push sequence agree, including any
refusal after a previously successful append. -/
theorem loop_eq_fold {a b : Slot} {xs ys : List WordInterval}
    (left right : List WordInterval) (i j : Nat) (s : State)
    (readL : fetch s.bytes a = some xs) (readR : fetch s.bytes b = some ys)
    (suffixL : xs.drop i = left) (suffixR : ys.drop j = right) :
    loop a b xs.length ys.length (left.length+right.length+1) i j s =
      fold [a,b] s (intersectWords left right) := by
  cases left with
  | nil =>
    have past := List.drop_eq_nil_iff.mp suffixL
    simp [loop,Nat.not_lt_of_ge past,intersectWords,fold]
  | cons l ls =>
    cases right with
    | nil =>
      have past := List.drop_eq_nil_iff.mp suffixR
      simp [loop,Nat.not_lt_of_ge past,intersectWords,fold]
    | cons r rs =>
      have insideL := inside_of_suffix xs i l ls suffixL
      have insideR := inside_of_suffix ys j r rs suffixR
      have byteL := NativeSet14.item readL (index_of_suffix xs i l ls suffixL)
      have byteR := NativeSet14.item readR (index_of_suffix ys j r rs suffixR)
      have wL := NativeSet14.width readL
      have wR := NativeSet14.width readR
      have fitL : i+1 < 2^64 := by omega
      have fitR : j+1 < 2^64 := by omega
      rw [loop,intersectWords,NativeGrow14.fold_append]
      simp only [ite_eq_left (And.intro insideL insideR),byteL,byteR,Bind.bind,Option.bind_some,
        appendCommon_eq_fold]
      by_cases leftFirst : l.hi.val < r.hi.val
      · simp only [ite_eq_left leftFirst,ite_eq_left fitL]
        cases pushed : fold [a,b] s (commonWords l r) with
        | none => rfl
        | some mid =>
          simp only [Option.bind_some]
          have keepL := NativeGrow14.fold_preserved pushed (show a ∈ [a,b] from by simp) readL
          have keepR := NativeGrow14.fold_preserved pushed (show b ∈ [a,b] from by simp) readR
          have recur := loop_eq_fold ls (r::rs) (i+1) j mid keepL keepR
            (advance_suffix xs i l ls suffixL) suffixR
          rw [show (l::ls).length+(r::rs).length = ls.length+(r::rs).length+1 by simp; omega]
          exact recur
      · simp only [ite_eq_right leftFirst,ite_eq_left fitR]
        cases pushed : fold [a,b] s (commonWords l r) with
        | none => rfl
        | some mid =>
          simp only [Option.bind_some]
          have keepL := NativeGrow14.fold_preserved pushed (show a ∈ [a,b] from by simp) readL
          have keepR := NativeGrow14.fold_preserved pushed (show b ∈ [a,b] from by simp) readR
          have recur := loop_eq_fold (l::ls) rs i (j+1) mid keepL keepR suffixL
            (advance_suffix ys j r rs suffixR)
          simp only [List.length_cons] at recur ⊢
          rw [show ls.length+1+(rs.length+1) = ls.length+1+rs.length+1 by omega]
          exact recur
termination_by left.length+right.length
decreasing_by all_goals (simp_all only [List.length_cons]; omega)

theorem intersect_agrees_fold {a b s xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot) :
    intersect a b s = fold [a,b] s (intersectWords xs ys) := by
  simpa [intersect,sep,left,right,empty] using loop_eq_fold xs ys 0 0 s left right rfl rfl

/-- Successful entry validated both sources and the empty result header. -/
theorem inputs {a b s out} (ran : intersect a b s = some out) :
    ∃ xs ys, fetch s.bytes a = some xs ∧ fetch s.bytes b = some ys ∧
      fetch s.bytes s.slot = some [] ∧ Separated a b s.slot := by
  unfold intersect at ran
  split at ran
  · rename_i sep
    obtain ⟨xs,left,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ys,right,body⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨dst,loaded,tail⟩ := Option.bind_eq_some_iff.mp body
    cases dst with
    | nil => exact ⟨xs,ys,left,right,loaded,sep⟩
    | cons => contradiction
  · contradiction

private theorem ran_fold {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out) : fold [a,b] s (intersectWords xs ys) = some out := by
  obtain ⟨l,r,gotL,gotR,empty,sep⟩ := inputs ran
  have sameL := Option.some.inj (gotL.symm.trans left)
  have sameR := Option.some.inj (gotR.symm.trans right)
  subst l
  subst r
  rwa [← intersect_agrees_fold left right empty sep]

theorem exact {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out) :
    fetch out.bytes out.slot = some (intersectWords xs ys) ∧
      fetch out.bytes a = some xs ∧ fetch out.bytes b = some ys := by
  obtain ⟨_,_,_,_,empty,_⟩ := inputs ran
  have computed := ran_fold left right ran
  exact ⟨by simpa using NativeGrow14.fold_exact empty computed,
    NativeGrow14.fold_preserved computed (by simp) left,
    NativeGrow14.fold_preserved computed (by simp) right⟩

theorem projected {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out) :
    NativeDomain14.values out.bytes out.slot =
      some (RustCharsetIntersection.intersect (xs.map project) (ys.map project)) := by
  simp [NativeDomain14.values,(exact left right ran).1,intersectWords_project]

theorem agrees_with_call {a b d s out logical xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out)
    (other : NativeDomain14.binary .intersect s.bytes a b d = some logical) :
    NativeDomain14.values out.bytes out.slot = NativeDomain14.values logical d := by
  rw [projected left right ran]
  refine (NativeDomain14.binary_result (op := .intersect) ?_ ?_ other).symm
  · simp [NativeDomain14.values,left]
  · simp [NativeDomain14.values,right]

theorem attempt {a b s xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot)
    (ready : NativeGrow14.PlanReady [a,b] s 0 (intersectWords xs ys).length) :
    ∃ out, intersect a b s = some out := by
  rw [intersect_agrees_fold left right empty sep]
  exact NativeGrow14.fold_attempt empty ready

theorem schedule {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out) :
    NativeGrow14.schedule [a,b] s.slot s.plan 0 (intersectWords xs ys).length =
      some (out.slot,out.plan) := by
  obtain ⟨_,_,_,_,empty,_⟩ := inputs ran
  exact NativeGrow14.fold_schedule empty (ran_fold left right ran)

theorem capacity {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out) :
    (intersectWords xs ys).length ≤ out.slot.region.capacity :=
  (NativeSet14.read_spec (exact left right ran).1).2.2.1.1

theorem identity {a b s out} (ran : intersect a b s = some out) :
    out.slot.place.header = s.slot.place.header ∧
      out.slot.region.owner = s.slot.region.owner ∧
      out.slot.place.owner = s.slot.place.owner := by
  obtain ⟨_,_,left,right,_,_⟩ := inputs ran
  exact NativeGrow14.fold_identity (ran_fold left right ran)

theorem frame {a b s out} (ran : intersect a b s = some out) (q : Nat)
    (head : NativeGrow14.Outside s.slot.place.header 24 q)
    (data : NativeGrow14.Outside s.slot.region.data (8*s.slot.region.capacity) q)
    (plan : ∀ r ∈ s.plan, NativeGrow14.Outside r.data (8*r.capacity) q) :
    out.bytes q = s.bytes q := by
  obtain ⟨_,_,left,right,_,_⟩ := inputs ran
  exact NativeGrow14.fold_frame (ran_fold left right ran) q head data plan

theorem membership {a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : intersect a b s = some out)
    (normalL : RustIntervals.Normalized (xs.map project))
    (normalR : RustIntervals.Normalized (ys.map project)) :
    ∃ zs, fetch out.bytes out.slot = some zs ∧ RustIntervals.Normalized (zs.map project) ∧
      ∀ ch, RustIntervals.test (zs.map project) ch = true ↔
        RustIntervals.test (xs.map project) ch = true ∧ RustIntervals.test (ys.map project) ch = true := by
  refine ⟨_,(exact left right ran).1,?_⟩
  rw [intersectWords_project]
  exact NativeBinary14.projected_membership (op := .intersect) normalL normalR (by intro h; cases h)

theorem refuse_separation {a b s} (bad : ¬ Separated a b s.slot) : intersect a b s = none := by
  simp [intersect,bad]

theorem refuse_schedule {a b s xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (refused : NativeGrow14.schedule [a,b] s.slot s.plan 0 (intersectWords xs ys).length = none) :
    intersect a b s = none := by
  cases ran : intersect a b s with
  | none => rfl
  | some out =>
    have done := schedule left right ran
    rw [refused] at done
    contradiction

theorem refuse_image {rows a b s} (bad : MirIntersectAdmission14.load rows = none) :
    pinned rows a b s = none := by simp [pinned,bad]

private theorem project_injective : Function.Injective project := by
  intro a b equal
  cases a with
  | mk lo hi =>
    cases b with
    | mk lo' hi' =>
      have sameLo := Fin.ext (congrArg Interval.lo equal)
      have sameHi := Fin.ext (congrArg Interval.hi equal)
      cases sameLo
      cases sameHi
      rfl

/-- The admitted MIR returns exactly the words decoded from the native
result allocation. Its logical output vector has been moved out. -/
theorem pinned_exact {rows a b s out xs ys}
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (ran : pinned rows a b s = some out) :
    MirCursorAdmission14.BoundTemplate rows MirIntersectAdmission14.intersect ∧
      ∃ receipt,
        MirIntersect14.body (NativeBinary14.borrow a.region xs) (NativeBinary14.borrow b.region ys)
          (NativeBinary14.ref a.region xs) (NativeBinary14.ref b.region ys) = some receipt ∧
        receipt.output.contents = none ∧ fetch out.bytes out.slot = some receipt.value ∧
        fetch out.bytes a = some xs ∧ fetch out.bytes b = some ys := by
  obtain ⟨image,_,execution⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨bound,receipt,mir,dead,value⟩ := image.execution _ _ _ _ xs ys
    (NativeBinary14.read_borrow a.region xs) (NativeBinary14.read_borrow b.region ys)
    (by have width := NativeSet14.width left; omega)
    (by have width := NativeSet14.width right; omega)
  have eq : receipt.value = intersectWords xs ys :=
    List.map_injective_iff.mpr project_injective (value.trans (intersectWords_project xs ys).symm)
  obtain ⟨got,keepL,keepR⟩ := exact left right execution
  exact ⟨bound,receipt,mir,dead,eq.symm ▸ got,keepL,keepR⟩

theorem pinned_attempt {rows a b s xs ys} {image : MirIntersectAdmission14.Image rows}
    (loaded : MirIntersectAdmission14.load rows = some image)
    (left : fetch s.bytes a = some xs) (right : fetch s.bytes b = some ys)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot)
    (ready : NativeGrow14.PlanReady [a,b] s 0 (intersectWords xs ys).length) :
    ∃ out, pinned rows a b s = some out := by
  obtain ⟨out,ran⟩ := attempt left right empty sep ready
  exact ⟨out,by simp [pinned,loaded,ran]⟩

end RegexRel.SourceMatch.Trust.NativeIntersect14
