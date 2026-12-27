module

public import RegexRel.SourceMatch.Trust.NativeTransfer14

/-! In-place updates of a Vec<Interval> with pre-reserved capacity.
Union reserves the sum of the input lengths before its first iteration.
Each step loads the registered header and live payload, then overwrites
the last interval or appends a single element. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeMerge14
open MirIntervalBytes14 (Heap writeInterval readInterval)
open MirNormalization14 (project WordInterval pushValue combined adjacent)
open NativeSet14 (Region View descriptor Ready)
open NativeDomain14 (Slot fetch apart)

def putEnd (mem : Heap) (r : Region) (p : View) (i : Nat) (x : WordInterval) : Heap :=
  VecHeader14.write (writeInterval mem (r.data+8*i) x) p.header (descriptor r (i+1))

theorem putEnd_frame {mem r p i x} (q : Nat) (hh : q < p.header ∨ p.header+24 ≤ q)
    (hd : q < r.data+8*i ∨ r.data+8*i+8 ≤ q) :
    putEnd mem r p i x q = mem q := by
  unfold putEnd
  rw [VecHeader14.write_outside _ _ _ _ hh,MirIntervalBytes14.interval_noninterference _ _ _ _ hd]

theorem putEnd_exact {mem r p xs} (x : WordInterval) (before tail : List WordInterval)
    (read : NativeSet14.read mem r p = some xs) (splitAt : xs = before ++ tail)
    (room : before.length < r.capacity) :
    NativeSet14.read (putEnd mem r p before.length x) r p = some (before ++ [x]) := by
  obtain ⟨cur,header,legal,payload⟩ := NativeSet14.read_spec read
  obtain ⟨nonzero,align,bound,_⟩ := VecHeader14.read_valid _ _ _ header
  have fit : (descriptor r (before.length+1)).legal := ⟨room,legal.2⟩
  let h := putEnd mem r p before.length x
  have hd : VecHeader14.read h p.header = some (descriptor r (before.length+1)) :=
    VecHeader14.read_write _ _ _ nonzero align bound fit
  have pl : VecPayload14.read h r.data (before.length+1) = some (before ++ [x]) := by
    apply (VecPayload14.read_eq_some_iff _ _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro i y hit
    have span := cur.2.2.2
    by_cases lt : i < before.length
    · rw [List.getElem?_append_left lt] at hit
      have src := NativeSet14.item read
        (show xs[i]? = some y by rw [splitAt,List.getElem?_append_left lt];exact hit)
      rw [← src]
      apply VecPayload14.read_interval_congr
      intro q lo hi
      exact putEnd_frame _ (by omega) (by omega)
    · have endAt : i = before.length := by
        obtain ⟨lim,_⟩ := List.getElem?_eq_some_iff.mp hit
        simp only [List.length_append,List.length_cons,List.length_nil] at lim
        omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hit
      have eq : x = y := Option.some.inj hit
      subst y
      rw [VecPayload14.read_interval_congr h (writeInterval mem (r.data+8*before.length) x) _ (by
        intro q lo hi
        exact VecHeader14.write_outside _ _ _ _ (by omega))]
      exact MirIntervalBytes14.read_write_interval _ _ _
  change NativeSet14.read h r p = _
  simp [NativeSet14.read,cur,hd,descriptor,pl]

def step (mem : Heap) (r : Region) (p : View) (x : WordInterval) : Option Heap := do
  let xs ← NativeSet14.read mem r p
  match xs.reverse with
  | [] => if 0 < r.capacity then some (putEnd mem r p 0 x) else none
  | last::rest =>
    if adjacent last x then some (putEnd mem r p rest.length (combined last x))
    else if xs.length < r.capacity then some (putEnd mem r p xs.length x)
    else none

theorem step_exact {mem r p} (x : WordInterval) (acc : List WordInterval)
    (read : NativeSet14.read mem r p = some acc.reverse) (room : acc.length < r.capacity) :
    ∃ out, step mem r p x = some out ∧ NativeSet14.read out r p = some (pushValue acc x).reverse := by
  cases acc with
  | nil =>
    have cap : 0 < r.capacity := room
    refine ⟨putEnd mem r p 0 x,by simp [step,read,cap],?_⟩
    exact putEnd_exact x [] [] read rfl room
  | cons last rest =>
    by_cases close : adjacent last x = true
    · refine ⟨putEnd mem r p rest.length (combined last x),by simp [step,read,close],?_⟩
      simp only [pushValue,close,↓reduceIte,List.reverse_cons]
      simpa using putEnd_exact (combined last x) rest.reverse [last] read
        (by simp) (by simp at room ⊢;omega)
    · refine ⟨putEnd mem r p (last::rest).length x,?_,?_⟩
      · simp only [step,read,Bind.bind,Option.bind_some,List.reverse_reverse,close,
          List.length_reverse,room,Bool.false_eq_true,↓reduceIte]
      · rw [pushValue,ite_eq_right close,List.reverse_cons]
        simpa only [List.length_reverse] using putEnd_exact x (last::rest).reverse [] read
          (by simp) (by simpa using room)

def loop (r : Region) (p : View) (mem : Heap) : List WordInterval → Option Heap
  | [] => some mem
  | x::xs => (step mem r p x).bind fun after => loop r p after xs

theorem loop_exact {r p mem} (xs acc : List WordInterval)
    (read : NativeSet14.read mem r p = some acc.reverse) (room : acc.length+xs.length ≤ r.capacity) :
    ∃ out, loop r p mem xs = some out ∧
      NativeSet14.read out r p = some (xs.foldl pushValue acc).reverse := by
  induction xs generalizing mem acc with
  | nil => exact ⟨mem,rfl,read⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨h,ran,got⟩ := step_exact x acc read (by omega)
    have le := MirNormalizeLookup14.push_length acc x
    obtain ⟨out,rest,returned⟩ := ih _ got (by omega)
    exact ⟨out,by simp [loop,ran,rest],returned⟩

def union (mem : Heap) (a b d : Slot) : Option Heap := do
  let xs ← fetch mem a
  let ys ← fetch mem b
  if apart a d ∧ apart b d ∧ Ready mem d.region d.place (xs.length+ys.length) then
    let start := NativeSet14.install mem d.region d.place []
    loop d.region d.place start (MirUnion14.selected xs ys)
  else none

theorem reservation {mem a b d xs ys}
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (small : d.region.capacity < xs.length+ys.length) : union mem a b d = none := by
  have no : ¬ Ready mem d.region d.place (xs.length+ys.length) := by
    intro h
    exact Nat.not_le.mpr small h.2.2.2.2.1.1
  simp [union,left,right,no]

theorem union_exact {mem a b d xs ys} (code : CharsetAdmission12.Program)
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (sep : apart a d ∧ apart b d)
    (reserve : Ready mem d.region d.place (xs.length+ys.length)) :
    ∃ out zs, union mem a b d = some out ∧ fetch out d = some zs ∧
      code.union.val.run (xs.map project) (ys.map project) = some (.ok (zs.map project)) := by
  obtain ⟨live,h,align,bound,legal,hole,free⟩ := reserve
  have ready : Ready mem d.region d.place 0 :=
    ⟨live,h,align,bound,⟨Nat.zero_le _,legal.2⟩,hole,rfl⟩
  have start := NativeSet14.read_install (xs := []) ready
  have len := (RustCharsetUnion.selected_perm (xs.map project) (ys.map project)).length_eq
  rw [← MirUnion14.selected_project,List.length_map,List.length_append,List.length_map,List.length_map] at len
  have le : xs.length+ys.length ≤ d.region.capacity := legal.1
  obtain ⟨out,ran,got⟩ := loop_exact (MirUnion14.selected xs ys) [] start (by simp [len,le])
  refine ⟨out,_,?_,got,?_⟩
  · have full : Ready mem d.region d.place (xs.length+ys.length) := by
      exact ⟨live,h,align,bound,legal,hole,free⟩
    simp [union,left,right,sep,full,ran]
  · have hl := NativeSet14.width left
    have hr := NativeSet14.width right
    rw [code.union_exact,MatchRelA3Charset.pinned_union_exact _ _ (by simp only [List.length_map];omega),
      List.map_reverse,MirNormalizationEntry14.fold_refines,MirUnion14.selected_project]
    have push : MatchRelA3Charset.pinnedNormalize.merge.push RustCharsetPrimitives.u32Max =
        RustCharsetNormalize.pushMerged RustCharsetPrimitives.u32Max := by
      funext accumulated item
      cases accumulated <;> simp [MatchRelA3Charset.pinnedNormalize,MatchRelA3Charset.PushProgram.push,
        MatchRelA3Charset.BoundField.read,RustCharsetNormalize.pushMerged,RustCharsetNormalize.saturatingSuccessor]
    rw [push]
    rfl

theorem step_frame {r p mem x out} (ran : step mem r p x = some out)
    (q : Nat) (head : q < p.header ∨ p.header+24 ≤ q)
    (data : q < r.data ∨ r.data+8*r.capacity ≤ q) : out q = mem q := by
  unfold step at ran
  obtain ⟨xs,read,body⟩ := Option.bind_eq_some_iff.mp ran
  have cap : xs.length ≤ r.capacity := (NativeSet14.read_spec read).2.2.1.1
  cases rev : xs.reverse with
  | nil =>
    simp only [rev] at body
    split at body
    · cases body
      exact putEnd_frame q head (by omega)
    · contradiction
  | cons last rest =>
    have len := congrArg List.length rev
    simp only [List.length_reverse,List.length_cons] at len
    simp only [rev] at body
    split at body
    · cases body
      exact putEnd_frame q head (by omega)
    · split at body
      · cases body
        exact putEnd_frame q head (by omega)
      · contradiction

theorem loop_frame {r p mem xs out} (ran : loop r p mem xs = some out)
    (q : Nat) (head : q < p.header ∨ p.header+24 ≤ q)
    (data : q < r.data ∨ r.data+8*r.capacity ≤ q) : out q = mem q := by
  induction xs generalizing mem with
  | nil => cases ran; rfl
  | cons x xs ih =>
    obtain ⟨h,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih rest).trans (step_frame one q head data)

theorem union_frame {mem a b d out} (ran : union mem a b d = some out)
    (q : Nat) (head : q < d.place.header ∨ d.place.header+24 ≤ q)
    (data : q < d.region.data ∨ d.region.data+8*d.region.capacity ≤ q) : out q = mem q := by
  unfold union at ran
  obtain ⟨xs,_,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ys,_,body⟩ := Option.bind_eq_some_iff.mp rest
  split at body
  · rw [loop_frame body q head data]
    exact VecHeader14.write_outside _ _ _ q head
  · contradiction

/-- The reserved loop and the logical publication path return the same
projected intervals. Both source descriptors still read their old values. -/
theorem agrees_with_call {mem a b d xs ys logical}
    (code : CharsetAdmission12.Program)
    (left : fetch mem a = some xs) (right : fetch mem b = some ys)
    (sep : apart a d ∧ apart b d)
    (reserve : Ready mem d.region d.place (xs.length+ys.length))
    (ran : NativeDomain14.binary .union mem a b d = some logical) :
    ∃ out, union mem a b d = some out ∧ fetch out a = some xs ∧ fetch out b = some ys ∧
      NativeDomain14.values out d = NativeDomain14.values logical d := by
  obtain ⟨out,zs,actual,returned,result⟩ := union_exact code left right sep reserve
  refine ⟨out,actual,NativeBinary14.preserved (union_frame actual) sep.1 left,
    NativeBinary14.preserved (union_frame actual) sep.2 right,?_⟩
  have wl := NativeSet14.width left
  have wr := NativeSet14.width right
  rw [code.union_exact,MatchRelA3Charset.pinned_union_exact _ _ (by simp only [List.length_map];omega),
    Option.some.injEq,Except.ok.injEq] at result
  have hl : NativeDomain14.values mem a = some (xs.map project) := by simp [NativeDomain14.values,left]
  have hr : NativeDomain14.values mem b = some (ys.map project) := by simp [NativeDomain14.values,right]
  rw [NativeDomain14.binary_result hl hr ran,NativeDomain14.values,returned,Option.map_some,← result]
  rfl

end RegexRel.SourceMatch.Trust.NativeMerge14
