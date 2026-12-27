module

public import RegexRel.SourceMatch.Trust.NativeMerge14
public import RegexRel.SourceMatch.Trust.MirUnionAdmission14

/-! The reserved union writes its destination as it selects operands.
The a/b cursors are indices into live source Vec payloads. The comparison
and the chosen copy use those addresses, and push_merged updates the
destination immediately at each iteration. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUnionLoop14

open MirIntervalBytes14 (Heap readInterval)
open MirNormalization14 (WordInterval project)
open MirNormalizationEntry14 (keyCmp)
open MirUnion14 (Choice selected inside_of_suffix advance_suffix)
open NativeDomain14 (Slot fetch apart)
open NativeSet14 (Ready install)

def item (mem : Heap) (source : Slot) (len i : Nat) : Option WordInterval :=
  if i < len then readInterval mem (source.region.data+8*i) else none

def take (mem : Heap) (source : Slot) (len i : Nat) (next : WordInterval → Nat → Choice) :
    Option Choice := do
  let x ← item mem source len i
  if i+1 < 2^64 then some (next x (i+1)) else none

def choose (mem : Heap) (a b : Slot) (leftLen rightLen i j : Nat) : Option Choice := do
  if !(i < leftLen || j < rightLen) then return .done
  else if j = rightLen then take mem a leftLen i .left
  else if i < leftLen then
    let left ← item mem a leftLen i
    let right ← item mem b rightLen j
    if keyCmp left right then take mem a leftLen i .left
    else take mem b rightLen j .right
  else take mem b rightLen j .right

def loop (a b d : Slot) (leftLen rightLen : Nat) : Nat → Nat → Nat → Heap → Option Heap
  | 0,_,_,_ => none
  | fuel+1,i,j,mem => do
    let selection ← choose mem a b leftLen rightLen i j
    match selection with
    | .done => return mem
    | .left x next =>
      loop a b d leftLen rightLen fuel next j (← NativeMerge14.step mem d.region d.place x)
    | .right x next =>
      loop a b d leftLen rightLen fuel i next (← NativeMerge14.step mem d.region d.place x)

def union (mem : Heap) (a b d : Slot) : Option Heap := do
  let xs ← fetch mem a
  let ys ← fetch mem b
  if apart a d ∧ apart b d ∧ Ready mem d.region d.place (xs.length+ys.length) then
    let h := install mem d.region d.place []
    loop a b d xs.length ys.length (xs.length+ys.length+1) 0 0 h
  else none

def pinned (rows : List String) (mem : Heap) (a b d : Slot) : Option Heap := do
  let _ ← MirUnionAdmission14.load rows
  union mem a b d

theorem item_exact {mem source xs} (read : fetch mem source = some xs) (i : Nat) :
    item mem source xs.length i = xs[i]? := by
  by_cases inside : i < xs.length
  · rw [item,ite_eq_left inside]
    rw [List.getElem?_eq_getElem inside]
    exact NativeSet14.item read (List.getElem?_eq_getElem inside)
  · rw [item,ite_eq_right inside,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)]

theorem choose_exact {mem a b xs ys} (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (i j : Nat) : choose mem a b xs.length ys.length i j = MirUnion14.choose xs ys i j := by
  simp only [choose,MirUnion14.choose,take,MirUnion14.takeLeft,MirUnion14.takeRight,
    item_exact left,item_exact right]

private theorem step_keeps {mem dst src x out xs}
    (step : NativeMerge14.step mem dst.region dst.place x = some out)
    (sep : apart src dst) (read : fetch mem src = some xs) : fetch out src = some xs :=
  NativeBinary14.preserved (NativeMerge14.step_frame step) sep read

/-- Selection from the current source bytes agrees with the ordered
stream used to specify the output. The equality includes every write
made by step and any refusal returned by it. -/
theorem loop_eq_loop {a b d : Slot} {xs ys : List WordInterval}
    (left right : List WordInterval) (i j : Nat) (mem : Heap)
    (readL : fetch mem a = some xs) (readR : fetch mem b = some ys)
    (suffixL : xs.drop i = left) (suffixR : ys.drop j = right)
    (iBound : i ≤ xs.length) (jBound : j ≤ ys.length)
    (sepL : apart a d) (sepR : apart b d) :
    loop a b d xs.length ys.length (left.length+right.length+1) i j mem =
      NativeMerge14.loop d.region d.place mem (selected left right) := by
  have wL := NativeSet14.width readL
  have wR := NativeSet14.width readR
  have width : xs.length+ys.length < 2^64 := by omega
  cases left with
  | nil =>
    cases right with
    | nil =>
      simp [loop,choose_exact readL readR,MirUnion14.choose_done xs ys i j suffixL suffixR,
        NativeMerge14.loop]
    | cons r rs =>
      have choice := MirUnion14.choose_right_only xs ys i j r rs suffixL suffixR width
      have inside := inside_of_suffix ys j r rs suffixR
      rw [loop,choose_exact readL readR,choice]
      simp only [Bind.bind,Option.bind_some,selected,NativeMerge14.loop]
      cases first : NativeMerge14.step mem d.region d.place r with
      | none => rfl
      | some mid =>
        have rest := loop_eq_loop [] rs i (j+1) mid (step_keeps first sepL readL)
          (step_keeps first sepR readR) suffixL (advance_suffix ys j r rs suffixR)
          iBound (by omega) sepL sepR
        simpa only [List.length_cons,List.length_nil,Nat.zero_add,selected,Option.bind_some] using rest
  | cons l ls =>
    cases right with
    | nil =>
      have choice := MirUnion14.choose_left_only xs ys i j l ls suffixL suffixR jBound width
      have inside := inside_of_suffix xs i l ls suffixL
      rw [loop,choose_exact readL readR,choice]
      simp only [Bind.bind,Option.bind_some,MirUnion14.selected_nil_right,NativeMerge14.loop]
      cases first : NativeMerge14.step mem d.region d.place l with
      | none => rfl
      | some mid =>
        have rest := loop_eq_loop ls [] (i+1) j mid (step_keeps first sepL readL)
          (step_keeps first sepR readR) (advance_suffix xs i l ls suffixL) suffixR
          (by omega) jBound sepL sepR
        simpa only [List.length_cons,List.length_nil,Nat.add_zero,MirUnion14.selected_nil_right,
          Option.bind_some] using rest
    | cons r rs =>
      have choice := MirUnion14.choose_both xs ys i j l r ls rs suffixL suffixR width
      have insideL := inside_of_suffix xs i l ls suffixL
      have insideR := inside_of_suffix ys j r rs suffixR
      rw [loop,choose_exact readL readR,choice,selected]
      cases keyCmp l r with
      | true =>
        simp only [ite_true,Bind.bind,Option.bind_some,NativeMerge14.loop]
        cases first : NativeMerge14.step mem d.region d.place l with
        | none => rfl
        | some mid =>
          have rest := loop_eq_loop ls (r::rs) (i+1) j mid (step_keeps first sepL readL)
            (step_keeps first sepR readR) (advance_suffix xs i l ls suffixL) suffixR
            (by omega) jBound sepL sepR
          simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
            Option.bind_some] using rest
      | false =>
        simp only [Bool.false_eq_true,ite_false,Bind.bind,Option.bind_some,NativeMerge14.loop]
        cases first : NativeMerge14.step mem d.region d.place r with
        | none => rfl
        | some mid =>
          have rest := loop_eq_loop (l::ls) rs i (j+1) mid (step_keeps first sepL readL)
            (step_keeps first sepR readR) suffixL (advance_suffix ys j r rs suffixR)
            iBound (by omega) sepL sepR
          simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
            Option.bind_some] using rest
termination_by left.length+right.length
decreasing_by all_goals (simp_all only [List.length_cons]; omega)

theorem union_eq (mem : Heap) (a b d : Slot) : union mem a b d = NativeMerge14.union mem a b d := by
  cases left : fetch mem a with
  | none => simp [union,NativeMerge14.union,left]
  | some xs =>
    cases right : fetch mem b with
    | none => simp [union,NativeMerge14.union,left,right]
    | some ys =>
      by_cases ready : apart a d ∧ apart b d ∧ Ready mem d.region d.place (xs.length+ys.length)
      · have before (src : Slot) (vs : List WordInterval) (sep : apart src d)
            (got : fetch mem src = some vs) :
            fetch (install mem d.region d.place []) src = some vs := by
          refine NativeBinary14.preserved ?_ sep got
          intro q outside _
          exact VecHeader14.write_outside _ _ _ q outside
        have l := before a xs ready.1 left
        have r := before b ys ready.2.1 right
        simpa [union,NativeMerge14.union,left,right,ready] using
          loop_eq_loop xs ys 0 0 (install mem d.region d.place []) l r rfl rfl
            (Nat.zero_le _) (Nat.zero_le _) ready.1 ready.2.1
      · simp [union,NativeMerge14.union,left,right,ready]

theorem reservation {mem a b d xs ys}
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (small : d.region.capacity < xs.length+ys.length) : union mem a b d = none := by
  rw [union_eq]
  exact NativeMerge14.reservation left right small

theorem union_exact {mem a b d xs ys} (code : CharsetAdmission12.Program)
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (sep : apart a d ∧ apart b d)
    (reserve : Ready mem d.region d.place (xs.length+ys.length)) :
    ∃ out zs, union mem a b d = some out ∧ fetch out d = some zs ∧
      code.union.val.run (xs.map project) (ys.map project) = some (.ok (zs.map project)) := by
  rw [union_eq]
  exact NativeMerge14.union_exact code left right sep reserve

theorem union_frame {mem a b d out} (ran : union mem a b d = some out)
    (q : Nat) (header : q < d.place.header ∨ d.place.header+24 ≤ q)
    (payload : q < d.region.data ∨ d.region.data+8*d.region.capacity ≤ q) : out q = mem q := by
  rw [union_eq] at ran
  exact NativeMerge14.union_frame ran q header payload

theorem agrees_with_call {mem a b d xs ys logical}
    (code : CharsetAdmission12.Program)
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (sep : apart a d ∧ apart b d)
    (reserve : Ready mem d.region d.place (xs.length+ys.length))
    (ran : NativeDomain14.binary .union mem a b d = some logical) :
    ∃ out, union mem a b d = some out ∧ fetch out a = some xs ∧ fetch out b = some ys ∧
      NativeDomain14.values out d = NativeDomain14.values logical d := by
  rw [union_eq]
  exact NativeMerge14.agrees_with_call code left right sep reserve ran

end RegexRel.SourceMatch.Trust.NativeUnionLoop14
