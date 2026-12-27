module

public import RegexRel.SourceMatch.Trust.MirPushMerged14
public import RegexRel.SourceMatch.Trust.MirNormalizeLookup14
public import RegexRel.SourceMatch.Trust.CharsetUnion12

/-! Typed logical union loop. The two input Vecs are read from their live
receivers; numbered index locals _10 and _11 determine every element read.
Both source lengths and each increment must fit usize. The comparator
uses the actual u32 endpoint pairs, and the chosen interval is passed to
the independently executed push_merged body. At return the owned output
vector is consumed. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirUnion14

open MirNormalization14 (WordInterval Vector project pushValue)
open MirNormalizationEntry14 (keyCmp)
open MirVectorLoans14

inductive Choice where
  | done
  | left (item : WordInterval) (next : Nat)
  | right (item : WordInterval) (next : Nat)

def takeLeft (xs : List WordInterval) (i : Nat) : Option Choice := do
  let item ← xs[i]?
  if i+1 < 2^64 then some (.left item (i+1)) else none

def takeRight (ys : List WordInterval) (j : Nat) : Option Choice := do
  let item ← ys[j]?
  if j+1 < 2^64 then some (.right item (j+1)) else none

/-- Actual bound checks and lexicographic key comparison. The key reads
and the selected copy come from the same immutable slice and index. -/
def choose (xs ys : List WordInterval) (i j : Nat) : Option Choice := do
  if !(i < xs.length || j < ys.length) then return .done
  else if j = ys.length then takeLeft xs i
  else if i < xs.length then
    let a ← xs[i]?
    let b ← ys[j]?
    if keyCmp a b then takeLeft xs i else takeRight ys j
  else takeRight ys j

theorem index_of_suffix (xs : List WordInterval) (i : Nat) (x : WordInterval) (rest : List WordInterval)
    (suffix : xs.drop i = x::rest) : xs[i]? = some x := by
  rw [← List.head?_drop,suffix]
  rfl

theorem inside_of_suffix (xs : List WordInterval) (i : Nat) (x : WordInterval) (rest : List WordInterval)
    (suffix : xs.drop i = x::rest) : i < xs.length := by
  have h := congrArg List.length suffix
  rw [List.length_drop,List.length_cons] at h
  omega

theorem advance_suffix (xs : List WordInterval) (i : Nat) (x : WordInterval) (rest : List WordInterval)
    (suffix : xs.drop i = x::rest) : xs.drop (i+1) = rest := by
  rw [← List.drop_drop,suffix]
  rfl

theorem choose_done (xs ys : List WordInterval) (i j : Nat)
    (left : xs.drop i = []) (right : ys.drop j = []) :
    choose xs ys i j = some .done := by
  have hl := List.drop_eq_nil_iff.mp left
  have hr := List.drop_eq_nil_iff.mp right
  simp [choose,Nat.not_lt_of_ge hl,Nat.not_lt_of_ge hr]

theorem choose_left_only (xs ys : List WordInterval) (i j : Nat) (a : WordInterval) (as : List WordInterval)
    (left : xs.drop i = a::as) (right : ys.drop j = []) (jBound : j ≤ ys.length)
    (width : xs.length+ys.length < 2^64) :
    choose xs ys i j = some (.left a (i+1)) := by
  have hl := inside_of_suffix xs i a as left
  have hr := List.drop_eq_nil_iff.mp right
  have eq : j = ys.length := by omega
  have fit : i+1 < 18446744073709551616 := by omega
  have ha : xs[i] = a := Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (index_of_suffix xs i a as left))
  simp [choose,hl,eq,takeLeft,ha,fit]

theorem choose_right_only (xs ys : List WordInterval) (i j : Nat) (b : WordInterval) (bs : List WordInterval)
    (left : xs.drop i = []) (right : ys.drop j = b::bs)
    (width : xs.length+ys.length < 2^64) :
    choose xs ys i j = some (.right b (j+1)) := by
  have hl := List.drop_eq_nil_iff.mp left
  have hr := inside_of_suffix ys j b bs right
  have ne : j ≠ ys.length := by omega
  have fit : j+1 < 18446744073709551616 := by omega
  have hb : ys[j] = b := Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans (index_of_suffix ys j b bs right))
  simp [choose,Nat.not_lt_of_ge hl,hr,ne,takeRight,hb,fit]

theorem choose_both (xs ys : List WordInterval) (i j : Nat) (a b : WordInterval)
    (as bs : List WordInterval) (left : xs.drop i = a::as) (right : ys.drop j = b::bs)
    (width : xs.length+ys.length < 2^64) :
    choose xs ys i j = some (if keyCmp a b then .left a (i+1) else .right b (j+1)) := by
  have hl := inside_of_suffix xs i a as left
  have hr := inside_of_suffix ys j b bs right
  have ne : j ≠ ys.length := by omega
  have fitL : i+1 < 18446744073709551616 := by omega
  have fitR : j+1 < 18446744073709551616 := by omega
  have ha : xs[i] = a := Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (index_of_suffix xs i a as left))
  have hb : ys[j] = b := Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans (index_of_suffix ys j b bs right))
  cases h : keyCmp a b <;> simp [choose,hl,hr,ne,h,takeLeft,takeRight,ha,hb,fitL,fitR]

def selected (left right : List WordInterval) : List WordInterval :=
  match left,right with
  | [],_ => right
  | _,[] => left
  | a::as,b::bs => if keyCmp a b then a::selected as (b::bs) else b::selected (a::as) bs
termination_by left.length+right.length
decreasing_by all_goals simp <;> omega

@[simp] theorem selected_nil_right (xs : List WordInterval) : selected xs [] = xs := by
  cases xs <;> simp [selected]

theorem selected_project (left right : List WordInterval) :
    (selected left right).map project = RustCharsetUnion.selected (left.map project) (right.map project) := by
  cases hL : left with
  | nil => simp [selected,RustCharsetUnion.selected]
  | cons a as =>
    cases hR : right with
    | nil => simp [selected,RustCharsetUnion.selected]
    | cons b bs =>
      rw [selected.eq_def]
      simp only [List.map_cons]
      rw [RustCharsetUnion.selected.eq_def]
      have key : keyCmp a b = RustCharsetNormalize.lexOrder (project a) (project b) := rfl
      change (if keyCmp a b then a::selected as (b::bs) else b::selected (a::as) bs).map project =
        (if RustCharsetNormalize.lexOrder (project a) (project b) then
          project a :: RustCharsetUnion.selected (as.map project) ((b::bs).map project)
        else project b :: RustCharsetUnion.selected ((a::as).map project) (bs.map project))
      rw [← key]
      split
      · simp only [List.map_cons,List.cons.injEq,true_and]
        exact selected_project as (b::bs)
      · simp only [List.map_cons,List.cons.injEq,true_and]
        exact selected_project (a::as) bs
termination_by left.length+right.length
decreasing_by all_goals simp_wf; all_goals simp_all only [List.length_cons,List.length_nil] <;> omega

structure Receipt where
  output : Vector
  value : List WordInterval

def loop (xs ys : List WordInterval) : Nat → Nat → Nat → Vector → Option Receipt
  | 0,_,_,_ => none
  | fuel+1,i,j,out => do
    let step ← choose xs ys i j
    match step with
    | .done =>
      let (dead,rev) ← moveOut out
      return ⟨dead,rev.reverse⟩
    | .left item next => loop xs ys fuel next j (← MirPushMerged14.body out item)
    | .right item next => loop xs ys fuel i next (← MirPushMerged14.body out item)

/-- Arbitrary input suffixes, with indices checked against the immutable
lengths; the consumed output owner is empty and its result exact. -/
theorem loop_exact (xs ys : List WordInterval) (left right : List WordInterval)
    (i j : Nat) (out : Vector) (acc : List WordInterval)
    (hl : xs.drop i = left) (hr : ys.drop j = right)
    (ib : i ≤ xs.length) (jb : j ≤ ys.length)
    (width : xs.length+ys.length < 2^64) (free : out.loans = [])
    (contents : out.contents = some acc) :
    ∃ receipt, loop xs ys (left.length+right.length+1) i j out = some receipt ∧
      receipt.output.contents = none ∧ receipt.output.owner = out.owner ∧
      receipt.value = ((selected left right).foldl pushValue acc).reverse := by
  cases hL : left with
  | nil =>
    rw [hL] at hl
    cases hR : right with
    | nil =>
      rw [hR] at hr
      refine ⟨⟨moved out,acc.reverse⟩,?_,rfl,rfl,?_⟩
      · simp [loop,choose_done xs ys i j hl hr,move_exact out acc free contents]
      · simp [selected]
    | cons b bs =>
      rw [hR] at hr
      obtain ⟨next,pushed,ncontent,nfree,nowner⟩ := MirPushMerged14.contents_exact out b acc free contents
      have hstep := choose_right_only xs ys i j b bs hl hr width
      have bound := inside_of_suffix ys j b bs hr
      obtain ⟨receipt,ran,dead,owner,output⟩ := loop_exact xs ys [] bs i (j+1) next (pushValue acc b)
        hl (advance_suffix ys j b bs hr) ib (by omega) width nfree ncontent
      refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
      · simpa [loop,hstep,pushed] using ran
      · simpa [selected] using output
  | cons a as =>
    rw [hL] at hl
    cases hR : right with
    | nil =>
      rw [hR] at hr
      obtain ⟨next,pushed,ncontent,nfree,nowner⟩ := MirPushMerged14.contents_exact out a acc free contents
      have hstep := choose_left_only xs ys i j a as hl hr jb width
      have bound := inside_of_suffix xs i a as hl
      obtain ⟨receipt,ran,dead,owner,output⟩ := loop_exact xs ys as [] (i+1) j next (pushValue acc a)
        (advance_suffix xs i a as hl) hr (by omega) jb width nfree ncontent
      refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
      · simpa [loop,hstep,pushed] using ran
      · simpa [selected] using output
    | cons b bs =>
      rw [hR] at hr
      have hstep := choose_both xs ys i j a b as bs hl hr width
      cases chooseLeft : keyCmp a b with
      | true =>
        obtain ⟨next,pushed,ncontent,nfree,nowner⟩ := MirPushMerged14.contents_exact out a acc free contents
        have bound := inside_of_suffix xs i a as hl
        obtain ⟨receipt,ran,dead,owner,output⟩ := loop_exact xs ys as (b::bs) (i+1) j next (pushValue acc a)
          (advance_suffix xs i a as hl) hr (by omega) jb width nfree ncontent
        refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
        · simpa [loop,hstep,chooseLeft,pushed,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ran
        · simpa [selected,chooseLeft] using output
      | false =>
        obtain ⟨next,pushed,ncontent,nfree,nowner⟩ := MirPushMerged14.contents_exact out b acc free contents
        have bound := inside_of_suffix ys j b bs hr
        obtain ⟨receipt,ran,dead,owner,output⟩ := loop_exact xs ys (a::as) bs i (j+1) next (pushValue acc b)
          hl (advance_suffix ys j b bs hr) ib (by omega) width nfree ncontent
        refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
        · simpa [loop,hstep,chooseLeft,pushed,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ran
        · simpa [selected,chooseLeft] using output
termination_by left.length+right.length
decreasing_by all_goals simp_wf; all_goals simp_all only [List.length_cons,List.length_nil] <;> omega

def body (left right : Vector) (l r : MirBorrow14.Ref) : Option Receipt := do
  let xs ← MirBorrow14.read left l
  let ys ← MirBorrow14.read right r
  if xs.length+ys.length < 2^64 then
    loop xs ys (xs.length+ys.length+1) 0 0 (MirBorrow14.fresh (max left.owner right.owner+1) [])
  else none

theorem body_exact (left right : Vector) (l r : MirBorrow14.Ref) (xs ys : List WordInterval)
    (hl : MirBorrow14.read left l = some xs) (hr : MirBorrow14.read right r = some ys)
    (width : xs.length+ys.length < 2^64) :
    ∃ receipt, body left right l r = some receipt ∧ receipt.output.contents = none ∧
      receipt.value.map project =
        RustCharsetUnion.union RustCharsetPrimitives.u32Max (xs.map project) (ys.map project) := by
  let out := MirBorrow14.fresh (max left.owner right.owner+1) ([] : List WordInterval)
  obtain ⟨receipt,ran,dead,_,output⟩ := loop_exact xs ys xs ys 0 0 out [] rfl rfl
    (by omega) (by omega) width rfl rfl
  refine ⟨receipt,?_,dead,?_⟩
  · unfold body
    rw [hl]
    change (MirBorrow14.read right r).bind _ = _
    rw [hr]
    change (if xs.length+ys.length < 2^64 then loop xs ys (xs.length+ys.length+1) 0 0 out else none) = _
    rw [if_pos width,ran]
  · rw [output,List.map_reverse,MirNormalizationEntry14.fold_refines,selected_project]
    have push : MatchRelA3Charset.pinnedNormalize.merge.push RustCharsetPrimitives.u32Max =
      RustCharsetNormalize.pushMerged RustCharsetPrimitives.u32Max := by
      funext accumulated item
      cases accumulated <;> simp [MatchRelA3Charset.pinnedNormalize,MatchRelA3Charset.PushProgram.push,
        MatchRelA3Charset.BoundField.read,RustCharsetNormalize.pushMerged,RustCharsetNormalize.saturatingSuccessor]
    rw [push]
    rfl

theorem membership (left right : Vector) (l r : MirBorrow14.Ref) (xs ys : List WordInterval)
    (hl : MirBorrow14.read left l = some xs) (hr : MirBorrow14.read right r = some ys)
    (width : xs.length+ys.length < 2^64)
    (ordL : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) (ordR : ∀ i ∈ ys, i.lo.val ≤ i.hi.val)
    (normL : RustIntervals.Normalized (xs.map project)) (normR : RustIntervals.Normalized (ys.map project)) :
    ∃ receipt, body left right l r = some receipt ∧
      RustIntervals.Normalized (receipt.value.map project) ∧
      ∀ ch, RustIntervals.test (receipt.value.map project) ch = true ↔
        RustIntervals.test (xs.map project) ch = true ∨ RustIntervals.test (ys.map project) ch = true := by
  obtain ⟨receipt,ran,_,projected⟩ := body_exact left right l r xs ys hl hr width
  refine ⟨receipt,ran,?_⟩
  rw [projected]
  obtain ⟨_,norm,member,_,_,_⟩ := RustCharsetUnion.union_contract RustCharsetPrimitives.u32Max
    (xs.map project) (ys.map project) (MirNormalizeLookup14.bounded xs ordL)
    (MirNormalizeLookup14.bounded ys ordR) normL normR
  exact ⟨norm,member⟩

end RegexRel.SourceMatch.Trust.MirUnion14
