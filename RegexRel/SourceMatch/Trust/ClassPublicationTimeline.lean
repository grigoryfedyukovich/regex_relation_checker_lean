module

public import RegexRel.SourceMatch.Trust.ClassPublicationStorage
public import RegexRel.SourceMatch.Trust.ClassUnionBudget

/-! Chronological Interval backing storage for the closing bracket. The
normalized alphabet stays live through the output loop. A full output
buffer can require both its old and replacement allocations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassPublicationTimeline

open PublicPin (Body pin29550 pin30663 pin30701 pin33110 pin33139 pin33160 pin33173
  pin33195 pin57282)
open ClassUnionStorage (Buffer ready pushCapacity)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)

def bodies : List Body :=
  [pin29550,pin30663,pin30701,pin33110,pin33139,pin33160,pin33173,pin33195,pin57282]

def decode (mir : String) : Bool :=
  ClassPublicationStorage.decode mir && bodies.all (·.check (Artifact.rows mir))

theorem decoded_bodies {mir : String} (ok : decode mir = true) :
    ClassPublicationStorage.decode mir = true ∧
      ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  simp only [decode, Bool.and_eq_true, List.all_eq_true, PublicPin.Body.check_iff] at ok
  exact ok

def domainSlots : Alphabet → Nat
  | .ascii => 1
  | .unicode => 2

theorem domain_length (alphabet : Alphabet) :
    (RustCharsetPrimitives.alphabetIntervals alphabet).length = domainSlots alphabet := by
  cases alphabet <;> rfl

/-- Pinned LLVM dispatch for the Interval specialization. Its short path
returns immediately below two rows, or calls insertion sort through twenty
rows. The out-of-domain Driftsort edge remains in the checked body. -/
def sortDispatch : String := r###"define void @_RINvNtCs5SeityxpVkl_5alloc5slice11stable_sortNtNtCscqiEWZIRrUC_8regexrel7charset8IntervalNCINvMB2_SBH_11sort_by_keyTmmENCNvMs_BJ_NtBJ_7CharSet18from_u32_intervals0E0EBL_(ptr align 4 %v.0, i64 %v.1, ptr %0) unnamed_addr #0 personality ptr @rust_eh_personality !guid !1590 {
start:
  %is_less = alloca [8 x i8], align 8
  store ptr %0, ptr %is_less, align 8
  br label %bb5

bb5:                                              ; preds = %start
  %b = icmp ult i64 %v.1, 2
  br i1 %b, label %bb8, label %bb9

bb9:                                              ; preds = %bb5
  %b1 = icmp ule i64 %v.1, 20
  br i1 %b1, label %bb11, label %bb12

bb8:                                              ; preds = %bb5
  br label %bb7

bb12:                                             ; preds = %bb9
; call core::slice::sort::stable::driftsort_main::<regexrel::charset::Interval, <[regexrel::charset::Interval]>::sort_by_key<(u32, u32), <regexrel::charset::CharSet>::from_u32_intervals::{closure#0}>::{closure#0}, alloc::vec::Vec<regexrel::charset::Interval>>
  call void @_RINvNtNtNtCsiNekjdl96nZ_4core5slice4sort6stable14driftsort_mainNtNtCscqiEWZIRrUC_8regexrel7charset8IntervalNCINvMNtCs5SeityxpVkl_5alloc5sliceSBZ_11sort_by_keyTmmENCNvMs_B11_NtB11_7CharSet18from_u32_intervals0E0INtNtB1P_3vec3VecBZ_EEB13_(ptr align 4 %v.0, i64 %v.1, ptr align 8 %is_less) #23
  br label %bb6

bb11:                                             ; preds = %bb9
; call core::slice::sort::shared::smallsort::insertion_sort_shift_left::<regexrel::charset::Interval, <[regexrel::charset::Interval]>::sort_by_key<(u32, u32), <regexrel::charset::CharSet>::from_u32_intervals::{closure#0}>::{closure#0}>
  call void @_RINvNtNtNtNtCsiNekjdl96nZ_4core5slice4sort6shared9smallsort25insertion_sort_shift_leftNtNtCscqiEWZIRrUC_8regexrel7charset8IntervalNCINvMNtCs5SeityxpVkl_5alloc5sliceSB1m_11sort_by_keyTmmENCNvMs_B1o_NtB1o_7CharSet18from_u32_intervals0E0EB1q_(ptr align 4 %v.0, i64 %v.1, i64 1, ptr align 8 %is_less) #23
  br label %bb14

bb6:                                              ; preds = %bb12
  br label %bb4

bb4:                                              ; preds = %bb7, %bb6
  ret void

bb14:                                             ; preds = %bb11
  br label %bb7

bb7:                                              ; preds = %bb8, %bb14
  br label %bb4

bb2:                                              ; No predecessors!
  unreachable

bb3:                                              ; No predecessors!
  unreachable
}"###

def decodeSort (llvm : String) : Bool :=
  let head := sortDispatch.splitOn "\n" |>.head!
  match llvm.splitOn (head ++ "\n") with
  | [_,after] => (head ++ "\n" ++ (after.splitOn "\n}").head! ++ "\n}") == sortDispatch
  | _ => false

inductive SortPath where
  | trivial
  | insertion
  | driftsort
  deriving DecidableEq, Repr

def sortPath (length : Nat) : SortPath :=
  if length < 2 then .trivial else if length ≤ 20 then .insertion else .driftsort

theorem domain_sort_path :
    sortPath (domainSlots .ascii) = .trivial ∧
      sortPath (domainSlots .unicode) = .insertion := by decide +kernel

/-- The old block occupies space alongside its replacement only when
the push changes capacity. -/
def pushSlots (already : Nat) : Nat :=
  let old := pushCapacity already
  let new := pushCapacity (already + 1)
  if old = new then new else old + new

theorem push_slots_exact (already : Nat) :
    pushSlots already =
      if pushCapacity already = already then pushCapacity already + pushCapacity (already + 1)
      else pushCapacity (already + 1) := by
  have covers := ClassUnionStorage.push_capacity_covers already
  have grows := ClassUnionStorage.growth_iff_full already
  have mono : pushCapacity already ≤ pushCapacity (already + 1) := by
    show pushCapacity already ≤ SourceRelation.Checked.NativeTarget.grow (pushCapacity already) (already + 1) 4
    unfold SourceRelation.Checked.NativeTarget.grow
    split <;> omega
  unfold pushSlots
  by_cases full : pushCapacity already = already
  · rw [ite_eq_right (Nat.ne_of_lt (grows.mpr full)), ite_eq_left full]
  · have same : pushCapacity already = pushCapacity (already + 1) := by omega
    rw [ite_eq_left same, ite_eq_right full]

inductive Stage where
  | copyDomain
  | sortDomain
  | reserveDomain
  | releaseInput
  | push (index : Nat)
  | releaseDomain
  | moveToExpr
  | releaseAccumulator
  deriving Repr, DecidableEq

structure Cut where
  stage : Stage
  slots : Nat
  deriving Repr, DecidableEq

def Cut.bytes (c : Cut) : Nat := 8 * c.slots

/-- At bb3 the normalizer owns two buffers. The input moves into the
iterator at bb4 and is released at bb10. In both publication wrappers
bb4 releases the normalized domain. Parser bb23 moves the result into
the expression, and bb75 releases the borrowed raw accumulator. -/
def cuts (alphabet : Alphabet) (raw : Buffer) (rows : List Interval) : List Cut :=
  let domain := domainSlots alphabet
  [⟨.copyDomain,raw.capacity + domain⟩,
   ⟨.sortDomain,raw.capacity + domain⟩,
   ⟨.reserveDomain,raw.capacity + 2 * domain⟩,
   ⟨.releaseInput,raw.capacity + domain⟩] ++
  ((List.range rows.length).map fun i => ⟨.push i,raw.capacity + domain + pushSlots i⟩) ++
  [⟨.releaseDomain,raw.capacity + pushCapacity rows.length⟩,
   ⟨.moveToExpr,raw.capacity + pushCapacity rows.length⟩,
   ⟨.releaseAccumulator,pushCapacity rows.length⟩]

theorem push_cut {alphabet : Alphabet} {raw : Buffer} {rows : List Interval} {i : Nat}
    (beforeEnd : i < rows.length) :
    (⟨.push i,raw.capacity + domainSlots alphabet + pushSlots i⟩ : Cut) ∈ cuts alphabet raw rows := by
  simp only [cuts,List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr beforeEnd,rfl⟩))

theorem last_cut (alphabet : Alphabet) (raw : Buffer) (rows : List Interval) :
    (cuts alphabet raw rows).getLast? =
      some ⟨.releaseAccumulator,(ClassPublicationStorage.published rows).capacity⟩ := by
  unfold cuts
  rw [List.getLast?_append]
  rfl

theorem cut_bound (alphabet : Alphabet) (raw : Buffer) (rows : List Interval) (c : Cut)
    (visit : c ∈ cuts alphabet raw rows) :
    c.bytes ≤ 8 * (raw.capacity + 2 * domainSlots alphabet + 2 * max 4 (2 * rows.length)) := by
  have finalCapacity := ClassUnionStorage.push_capacity_bound rows.length
  simp only [cuts,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_map,
    List.mem_range] at visit
  rcases visit with (((rfl | rfl | rfl | rfl) | ⟨i,index,rfl⟩) | (rfl | rfl | rfl))
  all_goals simp only [Cut.bytes]
  all_goals try omega
  have old := ClassUnionStorage.push_capacity_bound i
  have new := ClassUnionStorage.push_capacity_bound (i + 1)
  rw [push_slots_exact]
  split <;> omega

def firstDenial (budget : Nat) (trace : List Cut) : Option Cut :=
  trace.find? fun cut => budget < cut.bytes

theorem first_denial_exact {budget : Nat} {trace : List Cut} {cut : Cut} :
    firstDenial budget trace = some cut ↔
      ∃ prior tail, trace = prior ++ cut :: tail ∧
        (∀ c ∈ prior, c.bytes ≤ budget) ∧ budget < cut.bytes := by
  simp only [firstDenial,List.find?_eq_some_iff_append,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt]
  constructor
  · rintro ⟨over,prior,tail,split,safe⟩
    exact ⟨prior,tail,split,safe,over⟩
  · rintro ⟨prior,tail,split,safe,over⟩
    exact ⟨over,prior,tail,split,safe⟩

theorem admitted_iff {budget : Nat} {trace : List Cut} :
    firstDenial budget trace = none ↔ ∀ c ∈ trace, c.bytes ≤ budget := by
  simp [firstDenial, List.find?_eq_none]

inductive Refusal where
  | union (fault : ClassUnionBudget.Refusal)
  | closing (cut : Cut)

structure Receipt where
  union : ClassUnionBudget.Checked
  closing : List Cut
  output : Except Refusal (Result (Buffer × Nat))

/-- Meter the checked publication only after the inherited accumulator
calls and successful scanner close. A malformed bracket cannot run a
publication allocation and a denied union cannot advance to the close. -/
def run (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) : Receipt :=
  let union := ClassUnionBudget.run im a policy budget s i
  match union.output with
  | .error fault => ⟨union,[],.error (.union fault)⟩
  | .ok (.error fault) => ⟨union,[],.ok (.error fault)⟩
  | .ok (.ok (rows,stop)) =>
    let trace := cuts policy.alphabet union.meter.retained rows
    let out := match firstDenial budget trace with
      | some cut => .error (.closing cut)
      | none => .ok (.ok (ClassPublicationStorage.published rows,stop))
    ⟨union,trace,out⟩

theorem published_iff (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i stop : Nat) (rows : List Interval) :
    let measured := ClassUnionBudget.run im a policy budget s i
    (run im a policy budget s i).output = .ok (.ok (ClassPublicationStorage.published rows,stop)) ↔
      measured.output = .ok (.ok (rows,stop)) ∧
        ∀ c ∈ cuts policy.alphabet measured.meter.retained rows, c.bytes ≤ budget := by
  dsimp only
  unfold run
  cases h : (ClassUnionBudget.run im a policy budget s i).output with
  | error fault => simp [h]
  | ok val =>
    cases val with
    | error fault => simp [h]
    | ok pair =>
      obtain ⟨actual,close⟩ := pair
      simp only [h]
      split
      · rename_i hit denied
        constructor
        · intro impossible
          cases impossible
        simp only [Except.ok.injEq,Prod.mk.injEq]
        rintro ⟨⟨equal,rfl⟩,all⟩
        subst actual
        have admitted := admitted_iff.mpr all
        rw [admitted] at denied
        contradiction
      · rename_i admitted
        simp only [Except.ok.injEq,Prod.mk.injEq]
        constructor
        · rintro ⟨same,rfl⟩
          have equal := congrArg Buffer.rows same
          change actual = rows at equal
          subst actual
          exact ⟨⟨rfl,rfl⟩,admitted_iff.mp admitted⟩
        · rintro ⟨⟨rfl,rfl⟩,_⟩
          exact ⟨rfl,rfl⟩

end RegexRel.SourceMatch.Trust.ClassPublicationTimeline
