module

public import RegexRel.MatchText

@[expose] public section

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def Hit (x p : ByteArray) (i : Nat) :=
  i + p.size ≤ x.size ∧ x.extract i (i + p.size) = p

theorem at_split (a p t : ByteArray) : Hit (a ++ (p ++ t)) p a.size := by
  constructor
  · simp [ByteArray.size_append]
  · have e := @ByteArray.extract_append_size_add a (p ++ t) 0 p.size
    rw [Nat.add_zero] at e
    rw [e,ByteArray.extract_append_eq_left rfl]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem decompose {x p : ByteArray} {i : Nat} (h : Hit x p i) :
    x = x.extract 0 i ++ (p ++ x.extract (i+p.size) x.size) := by
  have e := ByteArray.extract_eq_extract_append_extract (a := x) (i := 0) (k := x.size)
    i (by omega) (by have := h.1; omega)
  rw [ByteArray.extract_zero_size,ByteArray.extract_eq_extract_append_extract
    (i := i) (k := x.size) (i+p.size) (by omega) h.1,h.2] at e
  exact e

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem hit_iff (x p : ByteArray) (i : Nat) :
    Hit x p i ↔ ∃ a t : ByteArray, x = a ++ (p ++ t) ∧ a.size = i := by
  constructor
  · intro h
    exact ⟨_,_,decompose h,by rw [ByteArray.size_extract]; have := h.1; omega⟩
  · rintro ⟨a,t,rfl,rfl⟩
    exact at_split ..

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem shift (a x p : ByteArray) (i : Nat) :
    Hit (a ++ x) p (a.size + i) ↔ Hit x p i := by
  simp only [Hit,Nat.add_assoc,ByteArray.extract_append_size_add,ByteArray.size_append,
    Nat.add_le_add_iff_left]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem unique_slices {a b p t u : ByteArray} (e : a ++ (p ++ t) = b ++ (p ++ u))
    (s : a.size = b.size) : a = b ∧ t = u := by
  have eq := ByteArray.append_inj_left e s
  subst b
  have aux {x y z : ByteArray} (h : x ++ y = x ++ z) : y = z := by
    simpa only [ByteArray.ext_iff,ByteArray.data_append,Array.append_right_inj] using h
  exact ⟨rfl,aux (aux e)⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def fits (x p : ByteArray) (i : Nat) := decide (p.size ≤ x.size) && decide (i ≤ x.size - p.size)

theorem fits_iff (x p : ByteArray) (i : Nat) :
    fits x p i = true ↔ i + p.size ≤ x.size := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem endpoint_bound {x p : ByteArray} {i max : Nat} (h : fits x p i = true)
    (w : x.size ≤ max) : i ≤ max ∧ p.size ≤ max ∧ i + p.size ≤ max := by
  have := (fits_iff ..).mp h
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def probe (x p : ByteArray) (i : Nat) :=
  fits x p i && decide (x.extract i (i + p.size) = p)

theorem probe_iff (x p : ByteArray) (i : Nat) :
    probe x p i = true ↔ Hit x p i := by
  rw [probe,Bool.and_eq_true,fits_iff,decide_eq_true_eq,Hit]

theorem probe_false (x p : ByteArray) (i : Nat) :
    probe x p i = false ↔ ¬Hit x p i := by
  rw [← probe_iff]
  cases probe x p i <;> decide

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def scanBack (x p : ByteArray) : Nat → Option Nat
  | 0 => none
  | n+1 => if probe x p n then some n else scanBack x p n

theorem scan_sound {x p : ByteArray} {n i : Nat} (e : scanBack x p n = some i) :
    i < n ∧ Hit x p i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scanBack] at e
    split at e
    · rename_i h
      cases e
      exact ⟨Nat.lt_succ_self _,(probe_iff ..).mp h⟩
    · obtain ⟨a,b⟩ := ih e
      exact ⟨Nat.lt_succ_of_lt a,b⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem exhausted (x p : ByteArray) (n : Nat) :
    scanBack x p n = none ↔ ∀ i, i < n → ¬ Hit x p i := by
  induction n with
  | zero => simp [scanBack]
  | succ n ih =>
    rw [scanBack]
    split
    · rename_i h
      exact iff_of_false (by simp) (fun k => k n (by omega) ((probe_iff ..).mp h))
    · rename_i h
      rw [ih]
      constructor
      · intro old i lt
        by_cases e : i = n
        · subst i
          exact fun ok => h ((probe_iff ..).mpr ok)
        · exact old i (by omega)
      · exact fun all i lt => all i (by omega)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem scan_greatest {x p : ByteArray} {n i : Nat} (e : scanBack x p n = some i)
    (j : Nat) (lt : j < n) (h : Hit x p j) : j ≤ i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scanBack] at e
    split at e
    · cases e; omega
    · rename_i miss
      have ne : j ≠ n := by rintro rfl; exact miss ((probe_iff ..).mpr h)
      exact ih e (by omega)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem found_in_range {x p : ByteArray} {n j : Nat} (lt : j < n) (h : Hit x p j) :
    ∃ i, scanBack x p n = some i ∧ j ≤ i ∧ i < n := by
  cases e : scanBack x p n with
  | none => exact False.elim ((exhausted ..).mp e j lt h)
  | some i => exact ⟨i,rfl,scan_greatest e j lt h,(scan_sound e).1⟩

theorem scan_iff (x p : ByteArray) (n i : Nat) :
    scanBack x p n = some i ↔ i < n ∧ Hit x p i ∧ ∀ j, j < n → Hit x p j → j ≤ i := by
  constructor
  · intro h
    exact ⟨(scan_sound h).1,(scan_sound h).2,scan_greatest h⟩
  · rintro ⟨lt,h,m⟩
    obtain ⟨k,e,u,v⟩ := found_in_range lt h
    exact e.trans (congrArg some (Nat.le_antisymm (m k v (scan_sound e).2) u))

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def candidates (x p : ByteArray) := if p.size ≤ x.size then x.size - p.size + 1 else 0

theorem candidate (x p : ByteArray) (i : Nat) :
    i < candidates x p ↔ i + p.size ≤ x.size := by
  unfold candidates
  split <;> omega

theorem candidate_limit (x p : ByteArray) (ne : 0 < p.size) : candidates x p ≤ x.size := by
  unfold candidates
  split <;> omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def rfind (x p : ByteArray) := scanBack x p (candidates x p)

theorem rfind_some (x p : ByteArray) (i : Nat) :
    rfind x p = some i ↔ Hit x p i ∧ ∀ j, Hit x p j → j ≤ i := by
  rw [rfind,scan_iff]
  constructor
  · rintro ⟨_,h,m⟩
    exact ⟨h,fun j e => m j ((candidate ..).mpr e.1) e⟩
  · rintro ⟨h,m⟩
    exact ⟨(candidate ..).mpr h.1,h,fun j _ => m j⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem rfind_none (x p : ByteArray) :
    rfind x p = none ↔ ∀ a t : ByteArray, x ≠ a ++ (p ++ t) := by
  rw [rfind,exhausted]
  constructor
  · rintro h a t rfl
    have k := at_split a p t
    exact h a.size ((candidate ..).mpr k.1) k
  · intro h i _ e
    exact h _ _ (decompose e)

theorem too_wide {x p : ByteArray} (h : x.size < p.size) : rfind x p = none := by
  rw [rfind,candidates,ite_eq_right (Nat.not_le.mpr h)]
  rfl

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem suffix_hit (a p : ByteArray) : rfind (a ++ p) p = some a.size := by
  apply (rfind_some ..).mpr
  constructor
  · simpa using at_split a p ByteArray.empty
  · intro j h
    have := h.1
    rw [ByteArray.size_append] at this
    omega

theorem empty_needle (x : ByteArray) : rfind x ByteArray.empty = some x.size := by
  simpa using suffix_hit x ByteArray.empty

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem prepend_hit {x p : ByteArray} {i : Nat} (e : rfind x p = some i)
    (a : ByteArray) : rfind (a ++ x) p = some (a.size+i) := by
  obtain ⟨h,g⟩ := (rfind_some ..).mp e
  refine (rfind_some ..).mpr ⟨(shift ..).mpr h,?_⟩
  intro j z
  by_cases k : a.size ≤ j
  · have u := (shift a x p (j-a.size)).mp (by rw [Nat.add_sub_of_le k]; exact z)
    have := g _ u
    omega
  · omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem overlapping (u v : ByteArray) (h : 0 < u.size) :
    let x := u ++ (v ++ u)
    let s := x ++ (v ++ u)
    Hit s x 0 ∧ rfind s x = some (u.size + v.size) ∧ u.size + v.size < x.size := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa using at_split ByteArray.empty (u ++ (v ++ u)) (v ++ u)
  · simpa only [ByteArray.append_assoc,ByteArray.size_append] using
      suffix_hit (u ++ v) (u ++ (v ++ u))
  · simp only [ByteArray.size_append]
    omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem encoding_injective (x y : Text) : x.utf8Encode = y.utf8Encode ↔ x = y := by
  rw [← String.toByteArray_ofList,← String.toByteArray_ofList,String.toByteArray_inj]
  exact ⟨fun e => by simpa using congrArg String.toList e,congrArg String.ofList⟩

theorem encoded_positive (p : Text) : 0 < p.utf8Encode.size ↔ p ≠ [] := by
  rw [show 0 < p.utf8Encode.size ↔ p.utf8Encode.size ≠ 0 by omega,Ne,ByteArray.size_eq_zero_iff,List.utf8Encode_eq_empty]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def Boundary (x : Text) (i : Nat) := String.Pos.Raw.IsValid (String.ofList x) ⟨i⟩

theorem aligned {x p : Text} {i : Nat} (ne : p ≠ [])
    (h : Hit x.utf8Encode p.utf8Encode i) :
    Boundary x i ∧ Boundary x (i + p.utf8Encode.size) := by
  have endOk : (⟨i+p.utf8Encode.size⟩ : String.Pos.Raw) ≤ (String.ofList x).rawEndPos := by
    rw [String.Pos.Raw.le_iff,String.byteIdx_rawEndPos,← String.size_toByteArray,
      String.toByteArray_ofList]
    exact h.1
  have frag := String.Pos.Raw.isValidUTF8_extract_iff ⟨i⟩ _ (String.Pos.Raw.le_iff.mpr
    (Nat.le_add_right i p.utf8Encode.size)) endOk
  rw [String.toByteArray_ofList] at frag
  have ok : (x.utf8Encode.extract i (i+p.utf8Encode.size)).IsValidUTF8 := by
    rw [h.2]
    exact ByteArray.isValidUTF8_utf8Encode
  refine (frag.mp ok).resolve_left ?_
  intro same
  have eq : i = i + p.utf8Encode.size := congrArg String.Pos.Raw.byteIdx same
  have := (encoded_positive p).mpr ne
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem boundary_left {x : Text} {i : Nat} (h : Boundary x i) :
    (x.utf8Encode.extract 0 i).IsValidUTF8 := by
  have a := String.Pos.Raw.IsValid.isValidUTF8_extract_zero h
  rw [String.toByteArray_ofList] at a
  exact a

theorem boundary_right {x : Text} {i : Nat} (h : Boundary x i) :
    (x.utf8Encode.extract i x.utf8Encode.size).IsValidUTF8 := by
  have a := String.Pos.Raw.IsValid.isValidUTF8_extract_utf8ByteSize h
  rw [← String.size_toByteArray,String.toByteArray_ofList] at a
  exact a

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem hit_to_text {x p : Text} {i : Nat} (ne : p ≠ [])
    (h : Hit x.utf8Encode p.utf8Encode i) :
    ∃ a t : Text, x = a ++ (p ++ t) ∧ a.utf8Encode.size = i := by
  have ⟨l,r⟩ := aligned ne h
  obtain ⟨a,ha⟩ := boundary_left l
  obtain ⟨t,ht⟩ := boundary_right r
  refine ⟨a,t,(encoding_injective ..).mp ?_,?_⟩
  · rw [List.utf8Encode_append,List.utf8Encode_append,← ha,← ht]
    exact decompose h
  · rw [← ha,ByteArray.size_extract]
    have := h.1
    omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem text_hit (a p t : Text) :
    Hit (a ++ (p ++ t)).utf8Encode p.utf8Encode a.utf8Encode.size := by
  rw [List.utf8Encode_append,List.utf8Encode_append]
  exact at_split ..

theorem utf_hit (x p : Text) (ne : p ≠ []) (i : Nat) :
    Hit x.utf8Encode p.utf8Encode i ↔
    ∃ a t : Text, x = a ++ (p ++ t) ∧ a.utf8Encode.size = i := by
  constructor
  · exact hit_to_text ne
  · rintro ⟨a,t,rfl,rfl⟩
    exact text_hit ..

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem utf_none (x p : Text) (ne : p ≠ []) :
    rfind x.utf8Encode p.utf8Encode = none ↔ Absent p x := by
  rw [rfind,exhausted]
  constructor
  · rintro h a t rfl
    have k := text_hit a p t
    exact h _ ((candidate ..).mpr k.1) k
  · intro h i _ k
    obtain ⟨a,t,e,_⟩ := hit_to_text ne k
    exact h a t e

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem rfind_locate (x p : Text) (ne : p ≠ []) :
    rfind x.utf8Encode p.utf8Encode =
      (locate p x).map (fun (a,_) => a.utf8Encode.size) := by
  cases h : locate p x with
  | none => exact (utf_none x p ne).mpr ((miss_iff ne).mp h)
  | some z =>
    obtain ⟨a,t⟩ := z
    refine (rfind_some ..).mpr ⟨(utf_hit x p ne _).mpr ⟨a,t,reconstruct h,rfl⟩,?_⟩
    intro j k
    obtain ⟨b,u,e,rfl⟩ := hit_to_text ne k
    exact (maximal ne h e).2

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem terminal (x : Text) : Boundary x x.utf8Encode.size := by
  unfold Boundary
  rw [← String.toByteArray_ofList,String.size_toByteArray]
  exact String.Pos.Raw.isValid_rawEndPos

theorem utf_empty (x : Text) :
    rfind x.utf8Encode ([] : Text).utf8Encode = some x.utf8Encode.size := by
  rw [List.utf8Encode_nil,empty_needle]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem valid_result {x p : Text} {i : Nat}
    (h : rfind x.utf8Encode p.utf8Encode = some i) :
    Boundary x i ∧ Boundary x (i + p.utf8Encode.size) := by
  by_cases n : p = []
  · subst p
    rw [utf_empty] at h
    cases h
    rw [List.utf8Encode_nil,ByteArray.size_empty,Nat.add_zero]
    exact ⟨terminal x,terminal x⟩
  · exact aligned n ((rfind_some ..).mp h).1

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def safeRange (x : ByteArray) (i j : Nat) :=
  decide (i ≤ j) && decide (j ≤ x.size) &&
    decide (x.extract 0 i).IsValidUTF8 && decide (x.extract j x.size).IsValidUTF8

theorem safe_iff (x : ByteArray) (i j : Nat) :
    safeRange x i j = true ↔ i ≤ j ∧ j ≤ x.size ∧ (x.extract 0 i).IsValidUTF8 ∧
      (x.extract j x.size).IsValidUTF8 := by
  simp only [safeRange,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem boundary_test (x : Text) (i j : Nat) :
    safeRange x.utf8Encode i j = true ↔ i ≤ j ∧ Boundary x i ∧ Boundary x j := by
  rw [safe_iff,Boundary,Boundary,String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero,
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize]
  simp only [String.Pos.Raw.le_iff,String.byteIdx_rawEndPos,← String.size_toByteArray,
    String.toByteArray_ofList]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,⟨Nat.le_trans a b,c⟩,b,d⟩,
    fun ⟨a,⟨_,c⟩,b,d⟩ => ⟨a,b,c,d⟩⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem search_safe {x p : ByteArray} {i : Nat} (a : x.IsValidUTF8) (b : p.IsValidUTF8)
    (h : rfind x p = some i) : safeRange x i (i+p.size) = true := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨p,rfl⟩ := b
  exact (boundary_test ..).mpr ⟨Nat.le_add_right ..,valid_result h⟩

theorem cut_valid {x : Text} {i j : Nat} (h : safeRange x.utf8Encode i j = true) :
    (x.utf8Encode.extract i j).IsValidUTF8 := by
  have ⟨le,u,v⟩ := (boundary_test ..).mp h
  have endOk := String.Pos.Raw.IsValid.le_rawEndPos v
  rw [← String.toByteArray_ofList]
  exact (String.Pos.Raw.isValidUTF8_extract_iff ⟨i⟩ ⟨j⟩
    (String.Pos.Raw.le_iff.mpr le) endOk).mpr (.inr ⟨u,v⟩)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def joinRange (x r : ByteArray) (i j : Nat) :=
  x.extract 0 i ++ r ++ x.extract j x.size

def replaceRange (x r : ByteArray) (i j : Nat) : Option ByteArray :=
  if safeRange x i j && decide r.IsValidUTF8 then some (joinRange x r i j) else none

theorem range_some (x r : ByteArray) (i j : Nat) (y : ByteArray) :
    replaceRange x r i j = some y ↔
      safeRange x i j = true ∧ r.IsValidUTF8 ∧ y = joinRange x r i j := by
  unfold replaceRange
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> rename_i h
  · simp [h.1,h.2,eq_comm]
  · exact iff_of_false (by simp) (fun k => h ⟨k.1,k.2.1⟩)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem range_none (x r : ByteArray) (i j : Nat) :
    replaceRange x r i j = none ↔
      j < i ∨ x.size < j ∨ ¬ (x.extract 0 i).IsValidUTF8 ∨
      ¬ (x.extract j x.size).IsValidUTF8 ∨ ¬r.IsValidUTF8 := by
  simp only [replaceRange,Bool.and_eq_true,decide_eq_true_eq,safe_iff]
  split
  · rename_i h
    obtain ⟨⟨a,b,c,d⟩,e⟩ := h
    simp [Nat.not_lt.mpr a,Nat.not_lt.mpr b,c,d,e]
  · rename_i h
    simp only [true_iff]
    by_cases a : i ≤ j
    · by_cases b : j ≤ x.size
      · by_cases c : (x.extract 0 i).IsValidUTF8
        · by_cases d : (x.extract j x.size).IsValidUTF8
          · exact .inr (.inr (.inr (.inr (fun e => h ⟨⟨a,b,c,d⟩,e⟩))))
          · exact .inr (.inr (.inr (.inl d)))
        · exact .inr (.inr (.inl c))
      · exact .inr (.inl (by omega))
    · exact .inl (by omega)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem range_valid {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    y.IsValidUTF8 := by
  obtain ⟨e,b,rfl⟩ := (range_some ..).mp h
  obtain ⟨_,_,a,t⟩ := (safe_iff ..).mp e
  exact (a.append b).append t

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem range_size {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    y.size + (j-i) = x.size + r.size := by
  obtain ⟨e,_,rfl⟩ := (range_some ..).mp h
  obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp e
  simp only [joinRange,ByteArray.size_append,ByteArray.size_extract]
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem inserted {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    Hit y r i := by
  obtain ⟨e,_,rfl⟩ := (range_some ..).mp h
  obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp e
  exact (hit_iff ..).mpr ⟨_,_,ByteArray.append_assoc,by rw [ByteArray.size_extract]; omega⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem frames {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    y.extract 0 i = x.extract 0 i ∧
      y.extract (i+r.size) y.size = x.extract j x.size := by
  have h' := inserted h
  obtain ⟨e,_,eq⟩ := (range_some ..).mp h
  obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp e
  apply unique_slices ((decompose h').symm.trans (eq.trans ByteArray.append_assoc))
  rw [ByteArray.size_extract,ByteArray.size_extract]
  have := h'.1
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem reusable {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    safeRange y i (i+r.size) = true := by
  rw [safe_iff,(frames h).1,(frames h).2]
  obtain ⟨_,_,a,b⟩ := (safe_iff ..).mp ((range_some ..).mp h).1
  exact ⟨Nat.le_add_right ..,(inserted h).1,a,b⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem overwrite {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y)
    (s : ByteArray) : replaceRange y s i (i+r.size) = replaceRange x s i j := by
  simp only [replaceRange,reusable h,((range_some ..).mp h).1,joinRange,
    (frames h).1,(frames h).2]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem restore {x : Text} {r y : ByteArray} {i j : Nat}
    (h : replaceRange x.utf8Encode r i j = some y) :
    replaceRange y (x.utf8Encode.extract i j) i (i+r.size) = some x.utf8Encode := by
  have ok := ((range_some ..).mp h).1
  obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp ok
  rw [overwrite h,range_some]
  refine ⟨ok,cut_valid ok,?_⟩
  unfold joinRange
  rw [← ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) a,
    ← ByteArray.extract_eq_extract_append_extract j (Nat.zero_le _) b,
    ByteArray.extract_zero_size]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem unchanged {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y) :
    y = x ↔ r = x.extract i j := by
  constructor
  · rintro rfl
    have eq := range_size h
    have a := ((safe_iff ..).mp ((range_some ..).mp h).1).1
    have e : i + r.size = j := by omega
    simpa only [e] using (inserted h).2.symm
  · intro eq
    obtain ⟨ok,_,rfl⟩ := (range_some ..).mp h
    obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp ok
    unfold joinRange
    rw [eq,← ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) a,
      ← ByteArray.extract_eq_extract_append_extract j (Nat.zero_le _) b,
      ByteArray.extract_zero_size]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def patchBytes (x p r : ByteArray) : Option ByteArray :=
  match rfind x p with
  | none => some x
  | some i => replaceRange x r i (i+p.size)

theorem patch_hit {x p r : ByteArray} {i : Nat} (a : x.IsValidUTF8) (b : p.IsValidUTF8)
    (c : r.IsValidUTF8) (h : rfind x p = some i) :
    patchBytes x p r = some (splice x i p.size r) := by
  rw [patchBytes,h]
  exact (range_some ..).mpr ⟨search_safe a b h,c,rfl⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem patch_reject {x p : ByteArray} (a : x.IsValidUTF8) (b : p.IsValidUTF8)
    (r : ByteArray) : patchBytes x p r = none ↔ (∃ i, Hit x p i) ∧ ¬r.IsValidUTF8 := by
  cases h : rfind x p with
  | none =>
    have no := (exhausted ..).mp h
    exact iff_of_false (by simp [patchBytes,h])
      (fun ⟨⟨i,k⟩,_⟩ => no i ((candidate ..).mpr k.1) k)
  | some i =>
    have yes : ∃ i, Hit x p i := ⟨i,((rfind_some ..).mp h).1⟩
    simp [patchBytes,h,replaceRange,search_safe a b h,yes]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem patch_same {x p r : ByteArray} (a : x.IsValidUTF8) (b : p.IsValidUTF8)
    (c : r.IsValidUTF8) :
    patchBytes x p r = some x ↔ rfind x p = none ∨ r = p := by
  cases h : rfind x p with
  | none => simp [patchBytes,h]
  | some i =>
    have e : replaceRange x r i (i+p.size) = some (joinRange x r i (i+p.size)) :=
      (range_some ..).mpr ⟨search_safe a b h,c,rfl⟩
    simp [patchBytes,h,e,unchanged e,((rfind_some ..).mp h).1.2]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem patch_empty {x r : ByteArray} (a : x.IsValidUTF8) (c : r.IsValidUTF8) :
    patchBytes x ByteArray.empty r = some (x ++ r) := by
  rw [patch_hit a ByteArray.isValidUTF8_empty c (empty_needle x)]
  simpa using congrArg some (splice_eq x ByteArray.empty r ByteArray.empty)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem refined (x p r : Text) (ne : p ≠ []) :
    patchBytes x.utf8Encode p.utf8Encode r.utf8Encode =
      some (replaceLast p r x).utf8Encode := by
  have e := rfind_locate x p ne
  unfold replaceLast
  cases k : locate p x with
  | none =>
    rw [k] at e
    rw [patchBytes,e]
    rfl
  | some z =>
    obtain ⟨a,t⟩ := z
    rw [k] at e
    have found : rfind x.utf8Encode p.utf8Encode = some a.utf8Encode.size := e
    rw [patch_hit ByteArray.isValidUTF8_utf8Encode ByteArray.isValidUTF8_utf8Encode
      ByteArray.isValidUTF8_utf8Encode found,reconstruct k]
    simp only [List.utf8Encode_append,splice_eq]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def edit (x p r : Text) := if p = [] then x ++ r else replaceLast p r x

theorem unicode (x p r : Text) :
    patchBytes x.utf8Encode p.utf8Encode r.utf8Encode = some (edit x p r).utf8Encode := by
  unfold edit
  split
  · subst p
    rw [List.utf8Encode_nil,List.utf8Encode_append]
    exact patch_empty ByteArray.isValidUTF8_utf8Encode ByteArray.isValidUTF8_utf8Encode
  · exact refined x p r (by assumption)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem decode_patch {x p r : ByteArray} {s t u : Text}
    (hx : readText x = some s) (hp : readText p = some t) (hr : readText r = some u) :
    (patchBytes x p r).bind readText = some (edit s t u) := by
  rw [(text_iff ..).mp hx,(text_iff ..).mp hp,(text_iff ..).mp hr,unicode,
    Option.bind_some,text_iff]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem edit_length (x p r : Text) :
    (edit x p r).utf8Encode.size =
      if (rfind x.utf8Encode p.utf8Encode).isSome then
        x.utf8Encode.size - p.utf8Encode.size + r.utf8Encode.size
      else x.utf8Encode.size := by
  have h := unicode x p r
  rw [patchBytes] at h
  cases k : rfind x.utf8Encode p.utf8Encode with
  | none =>
    rw [k] at h
    exact congrArg ByteArray.size (Option.some.inj h).symm
  | some i =>
    rw [k] at h
    have b := range_size h
    have := ((rfind_some ..).mp k).1.1
    simp only [Option.isSome_some,↓reduceIte]
    omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def copyBytes (x : ByteArray) (start : Nat) (acc : ByteArray) : Nat → Option ByteArray
  | 0 => some acc
  | k+1 => if h : start+k < x.size then
      (copyBytes x start acc k).map (fun z => z.push x[start+k])
    else none

theorem copy_size {x acc y : ByteArray} {i n : Nat} (h : copyBytes x i acc n = some y) :
    y.size = acc.size + n := by
  induction n generalizing y with
  | zero => cases h; rfl
  | succ n ih =>
    rw [copyBytes] at h
    split at h
    · obtain ⟨z,old,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ByteArray.size_push,ih old,Nat.add_assoc]
    · contradiction

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem copy_domain (x acc : ByteArray) (i n : Nat) :
    (copyBytes x i acc n).isSome = true ↔ n = 0 ∨ i+n ≤ x.size := by
  induction n with
  | zero => simp [copyBytes]
  | succ k ih =>
    rw [copyBytes]
    split
    · simp only [Option.isSome_map,ih]
      omega
    · exact iff_of_false (by decide) (by omega)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem copy_extract (x acc : ByteArray) (i n : Nat) (b : i+n ≤ x.size) :
    copyBytes x i acc n = some (acc ++ x.extract i (i+n)) := by
  induction n with
  | zero =>
    have e : x.extract i (i+0) = ByteArray.empty :=
      ByteArray.size_eq_zero_iff.mp (by rw [ByteArray.size_extract]; omega)
    rw [copyBytes,e,ByteArray.append_empty]
  | succ k ih =>
    rw [copyBytes,dite_eq_left (show i+k < x.size by omega),ih (by omega),
      ByteArray.extract_eq_extract_append_extract (k := i+(k+1)) (i+k) (by omega) (by omega),
      ← Nat.add_assoc i k 1,ByteArray.extract_add_one (by omega),← ByteArray.append_assoc,
      ByteArray.append_toByteArray_singleton]
    rfl

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem copy_all (x acc : ByteArray) : copyBytes x 0 acc x.size = some (acc ++ x) := by
  rw [copy_extract _ _ _ _ (by omega),Nat.zero_add,ByteArray.extract_zero_size]

theorem copy_tail (x acc : ByteArray) (j : Nat) (b : j ≤ x.size) :
    copyBytes x j acc (x.size-j) = some (acc ++ x.extract j x.size) := by
  rw [copy_extract _ _ _ _ (by omega),Nat.add_sub_of_le b]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def assemble (x r : ByteArray) (i j : Nat) : Option ByteArray := do
  let a ← copyBytes x 0 ByteArray.empty i
  let b ← copyBytes r 0 a r.size
  copyBytes x j b (x.size-j)

theorem assembled (x r : ByteArray) (i j : Nat) (a : i ≤ j) (b : j ≤ x.size) :
    assemble x r i j = some (joinRange x r i j) := by
  simp only [assemble,copy_extract x ByteArray.empty 0 i (by omega),Nat.zero_add,
    ByteArray.empty_append,Option.bind_eq_bind,Option.bind_some,copy_all,copy_tail x _ j b,
    joinRange]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def needed (x r : ByteArray) (i j : Nat) := i + r.size + (x.size - j)

def bounded (cap : Nat) (x r : ByteArray) (i j : Nat) : Option ByteArray :=
  if safeRange x i j && decide r.IsValidUTF8 && decide (needed x r i j ≤ cap) then
    assemble x r i j
  else none

theorem join_size (x r : ByteArray) (i j : Nat) (h : safeRange x i j = true) :
    (joinRange x r i j).size = needed x r i j := by
  obtain ⟨a,b,_,_⟩ := (safe_iff ..).mp h
  simp only [joinRange,ByteArray.size_append,ByteArray.size_extract,needed]
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem bounded_iff (cap : Nat) (x r : ByteArray) (i j : Nat) (y : ByteArray) :
    bounded cap x r i j = some y ↔ replaceRange x r i j = some y ∧ y.size ≤ cap := by
  rw [range_some]
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨⟨e,v⟩,b⟩ := h
    have a := (safe_iff ..).mp e
    rw [assembled _ _ _ _ a.1 a.2.1]
    constructor
    · rintro h
      cases h
      exact ⟨⟨e,v,rfl⟩,by rw [join_size _ _ _ _ e]; exact b⟩
    · exact fun k => congrArg some k.1.2.2.symm
  · rename_i h
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨e,v,rfl⟩,b⟩
    rw [join_size _ _ _ _ e] at b
    exact h ⟨⟨e,v⟩,b⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem bounded_none (cap : Nat) (x r : ByteArray) (i j : Nat) :
    bounded cap x r i j = none ↔
      replaceRange x r i j = none ∨ cap < needed x r i j := by
  cases h : replaceRange x r i j with
  | none =>
    cases k : bounded cap x r i j with
    | none => simp
    | some y => exact absurd ((bounded_iff ..).mp k).1 (by rw [h]; simp)
  | some y =>
    obtain ⟨e,_,rfl⟩ := (range_some ..).mp h
    have eq := bounded_iff cap x r i j (joinRange x r i j)
    rw [h,join_size _ _ _ _ e] at eq
    cases k : bounded cap x r i j with
    | none => rw [k] at eq; simp at eq; simp [eq]
    | some z =>
      have b := (bounded_iff ..).mp k
      have u := b.2
      rw [Option.some.inj (b.1.symm.trans h),join_size _ _ _ _ e] at u
      simp [Nat.not_lt.mpr u]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem threshold {x r y : ByteArray} {i j : Nat} (h : replaceRange x r i j = some y)
    (cap : Nat) : bounded cap x r i j =
      if y.size ≤ cap then some y else none := by
  split
  · exact (bounded_iff ..).mpr ⟨h,by assumption⟩
  · apply (bounded_none ..).mpr
    right
    obtain ⟨e,_,rfl⟩ := (range_some ..).mp h
    rw [← join_size _ _ _ _ e]
    omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem intermediate {cap i j : Nat} {x r y : ByteArray} (h : bounded cap x r i j = some y) :
    (∀ k z, k ≤ i → copyBytes x 0 ByteArray.empty k = some z → z.size ≤ cap) ∧
    (∀ k z, k ≤ r.size → copyBytes r 0 (x.extract 0 i) k = some z → z.size ≤ cap) ∧
    (∀ k z, k ≤ x.size-j →
      copyBytes x j (x.extract 0 i ++ r) k = some z → z.size ≤ cap) := by
  obtain ⟨e,b⟩ := (bounded_iff ..).mp h
  obtain ⟨s,_,rfl⟩ := (range_some ..).mp e
  rw [join_size _ _ _ _ s,needed] at b
  refine ⟨?_,?_,?_⟩ <;> intro k z lt w <;>
    simp only [copy_size w,ByteArray.size_empty,ByteArray.size_append,ByteArray.size_extract] <;>
    omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def byteEq (x p : ByteArray) (i k : Nat) :=
  if h : i+k < x.size ∧ k < p.size then
    decide (x[i+k]'h.1 = p[k]'h.2)
  else false

def agree (x p : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | k+1 => byteEq x p i k && agree x p i k

theorem checked_read (x p : ByteArray) (i k : Nat) :
    byteEq x p i k = true ↔ ∃ h : i+k < x.size ∧ k < p.size, x[i+k]'h.1 = p[k]'h.2 := by
  unfold byteEq
  split
  · rename_i h
    rw [decide_eq_true_eq]
    exact ⟨fun e => ⟨h,e⟩,fun ⟨_,e⟩ => e⟩
  · rename_i h
    exact iff_of_false (by decide) (fun ⟨k,_⟩ => h k)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem agree_iff (x p : ByteArray) (i n : Nat) :
    agree x p i n = true ↔ ∀ k, k < n → byteEq x p i k = true := by
  induction n with
  | zero => simp [agree]
  | succ n ih =>
    rw [agree,Bool.and_eq_true,ih]
    constructor
    · intro e k h
      by_cases a : k = n
      · exact a ▸ e.1
      · exact e.2 k (by omega)
    · exact fun e => ⟨e _ (by omega),fun k h => e k (by omega)⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem hit_agrees {x p : ByteArray} {i : Nat} (h : Hit x p i) :
    agree x p i p.size = true := by
  apply (agree_iff ..).mpr
  intro k lt
  have b := h.1
  apply (checked_read ..).mpr
  refine ⟨⟨by omega,lt⟩,?_⟩
  have s : k < (x.extract i (i+p.size)).size := by rw [h.2]; exact lt
  exact (ByteArray.getElem_extract s).symm.trans (getElem_congr_coll h.2)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem agreed_hit {x p : ByteArray} {i : Nat} (fit : i+p.size ≤ x.size)
    (e : agree x p i p.size = true) : Hit x p i := by
  refine ⟨fit,ByteArray.ext_getElem (by rw [ByteArray.size_extract]; omega) ?_⟩
  intro k lt lt'
  obtain ⟨_,eq⟩ := (checked_read ..).mp ((agree_iff ..).mp e k lt')
  exact (ByteArray.getElem_extract lt).trans eq

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def window (x p : ByteArray) (i : Nat) :=
  fits x p i && agree x p i p.size

theorem window_eq (x p : ByteArray) (i : Nat) : window x p i = probe x p i := by
  apply Bool.eq_iff_iff.mpr
  rw [probe_iff,window,Bool.and_eq_true,fits_iff]
  exact ⟨fun ⟨a,b⟩ => agreed_hit a b,fun h => ⟨h.1,hit_agrees h⟩⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem mismatch {x p : ByteArray} {i : Nat} (b : i+p.size ≤ x.size)
    (e : window x p i = false) :
    ∃ k, ∃ h : i+k < x.size ∧ k < p.size, x[i+k]'h.1 ≠ p[k]'h.2 := by
  apply Classical.byContradiction
  intro no
  have z : window x p i = true := by
    rw [window,Bool.and_eq_true,fits_iff,agree_iff]
    refine ⟨b,?_⟩
    intro k lt
    apply (checked_read ..).mpr
    have u : i+k < x.size ∧ k < p.size := ⟨by omega,lt⟩
    exact ⟨u,Classical.byContradiction (fun ne => no ⟨k,u,ne⟩)⟩
  rw [z] at e
  contradiction

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def walk (x p : ByteArray) : Nat → Option Nat × Nat
  | 0 => (none,0)
  | n+1 => if window x p n then (some n,1) else
      let z := walk x p n
      (z.1,z.2+1)

theorem walk_scan (x p : ByteArray) (n : Nat) :
    (walk x p n).1 = scanBack x p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,window_eq,scanBack]
    split
    · rfl
    · exact ih

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem cost (x p : ByteArray) (n : Nat) :
    (walk x p n).2 + (scanBack x p n).getD 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,window_eq,scanBack]
    split
    · exact Nat.add_comm _ _
    · change (walk x p n).2 + 1 + (scanBack x p n).getD 0 = n+1
      omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem walk_hit {x p : ByteArray} {i : Nat} (h : rfind x p = some i) :
    walk x p (candidates x p) = (some i,x.size - (i+p.size) + 1) := by
  have e := cost x p (candidates x p)
  unfold rfind at h
  rw [h] at e
  apply Prod.ext ((walk_scan ..).trans h)
  have b := (scan_sound h).2.1
  change (walk x p (candidates x p)).2 + i = candidates x p at e
  change (walk x p (candidates x p)).2 = x.size - (i+p.size) + 1
  have a : candidates x p = x.size - p.size + 1 := by
    rw [candidates,ite_eq_left (show p.size ≤ x.size by omega)]
  rw [a] at e ⊢
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem walk_bound (x p : ByteArray) (n : Nat) :
    (walk x p n).2 ≤ n ∧
    ((walk x p n).2 = n ↔ ∀ i, i < n → Hit x p i → i = 0) := by
  have e := cost x p n
  refine ⟨by omega,?_⟩
  cases h : scanBack x p n with
  | none =>
    rw [h] at e
    exact iff_of_true (by simpa using e) (fun i l k => False.elim ((exhausted ..).mp h i l k))
  | some j =>
    rw [h] at e
    change (walk x p n).2 + j = n at e
    constructor
    · intro a i l k
      have := scan_greatest h i l k
      omega
    · intro a
      have := a j (scan_sound h).1 (scan_sound h).2
      omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def runSearch (x p : ByteArray) : Nat → Nat → Option (Option Nat)
  | 0, _ => some none
  | _+1, 0 => none
  | n+1, k+1 => if window x p n then some (some n) else runSearch x p n k

theorem run_cost (x p : ByteArray) (n k : Nat) :
    runSearch x p n k =
      if (walk x p n).2 ≤ k then some (scanBack x p n) else none := by
  induction n generalizing k with
  | zero => simp [runSearch,walk,scanBack]
  | succ n ih =>
    cases k with
    | zero =>
      rw [runSearch,walk]
      split <;> simp
    | succ k =>
      rw [runSearch,walk,scanBack,window_eq]
      split
      · simp
      · simpa only [Nat.add_le_add_iff_right] using ih k

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem fuel_size {x p : ByteArray} (h : 0 < p.size) :
    runSearch x p (candidates x p) x.size = some (rfind x p) := by
  rw [run_cost,ite_eq_left (Nat.le_trans (walk_bound ..).1 (candidate_limit _ _ h))]
  rfl

theorem fuel_empty (x : ByteArray) :
    runSearch x ByteArray.empty (candidates x ByteArray.empty) 1 = some (some x.size) := by
  rw [run_cost,walk_hit (empty_needle x),← rfind,empty_needle]
  simp

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem fuel_hit (x p : ByteArray) (i k : Nat) :
    runSearch x p (candidates x p) k = some (some i) ↔
      rfind x p = some i ∧ x.size - (i+p.size) < k := by
  rw [run_cost,← rfind]
  constructor
  · split
    · rename_i b
      intro h
      have e := Option.some.inj h
      rw [walk_hit e] at b
      exact ⟨e,b⟩
    · simp
  · rintro ⟨h,b⟩
    rw [walk_hit h,ite_eq_left (by exact b),h]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem fuel_miss (x p : ByteArray) (k : Nat) :
    runSearch x p (candidates x p) k = some none ↔
      (∀ a t : ByteArray, x ≠ a ++ (p ++ t)) ∧ candidates x p ≤ k := by
  rw [run_cost,← rfind,← rfind_none]
  have e := cost x p (candidates x p)
  rw [← rfind] at e
  cases h : rfind x p with
  | none =>
    rw [h] at e
    have a : (walk x p (candidates x p)).2 = candidates x p := by simpa using e
    rw [a]
    split <;> simp_all
  | some i => split <;> simp

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def steps (x p : ByteArray) := (walk x p (candidates x p)).2

def machine (fuel cap : Nat) (x p r : ByteArray) : Option ByteArray :=
  match runSearch x p (candidates x p) fuel with
  | none => none
  | some none => if x.size ≤ cap then some x else none
  | some (some i) => bounded cap x r i (i+p.size)

theorem machine_iff (fuel cap : Nat) (x p r y : ByteArray) :
    machine fuel cap x p r = some y ↔
      steps x p ≤ fuel ∧ patchBytes x p r = some y ∧ y.size ≤ cap := by
  rw [machine,run_cost,← rfind,patchBytes,steps]
  by_cases ok : (walk x p (candidates x p)).2 ≤ fuel
  · rw [ite_eq_left ok]
    cases h : rfind x p with
    | none =>
      simp only [ok,true_and,Option.some.injEq]
      split
      · rename_i b
        rw [Option.some.injEq]
        exact ⟨fun e => ⟨e,e ▸ b⟩,And.left⟩
      · rename_i b
        exact iff_of_false (by simp) (fun ⟨e,k⟩ => b (e.symm ▸ k))
    | some i => simpa only [ok,true_and] using bounded_iff cap x r i (i+p.size) y
  · simp [ok]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem more_room {k c l d : Nat} {x p r y : ByteArray} (h : machine k c x p r = some y)
    (a : k ≤ l) (b : c ≤ d) : machine l d x p r = some y := by
  obtain ⟨f,e,s⟩ := (machine_iff ..).mp h
  exact (machine_iff ..).mpr ⟨Nat.le_trans f a,e,Nat.le_trans s b⟩

theorem consistent {k c l d : Nat} {x p r y z : ByteArray}
    (h : machine k c x p r = some y) (g : machine l d x p r = some z) : y = z :=
  Option.some.inj (((machine_iff ..).mp h).2.1.symm.trans ((machine_iff ..).mp g).2.1)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem machine_text (k c : Nat) (x p r : Text) (y : ByteArray) :
    machine k c x.utf8Encode p.utf8Encode r.utf8Encode = some y ↔
      steps x.utf8Encode p.utf8Encode ≤ k ∧ (edit x p r).utf8Encode.size ≤ c ∧
      y = (edit x p r).utf8Encode := by
  rw [machine_iff,unicode,Option.some.injEq]
  constructor
  · rintro ⟨a,rfl,b⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,rfl,b⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem exhausted_budget (k c : Nat) (x p r : Text) :
    machine k c x.utf8Encode p.utf8Encode r.utf8Encode = none ↔
      k < steps x.utf8Encode p.utf8Encode ∨ c < (edit x p r).utf8Encode.size := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have a := (machine_text k c x p r _).mpr ⟨by omega,by omega,rfl⟩
    rw [a] at h
    contradiction
  · intro h
    cases e : machine k c x.utf8Encode p.utf8Encode r.utf8Encode with
    | none => rfl
    | some y =>
      obtain ⟨a,b,_⟩ := (machine_text ..).mp e
      omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

def executeEdit (x p r : ByteArray) :=
  machine (candidates x p) (x.size+r.size) x p r

theorem run_edit (x p r : Text) :
    executeEdit x.utf8Encode p.utf8Encode r.utf8Encode = some (edit x p r).utf8Encode := by
  refine (machine_text ..).mpr ⟨(walk_bound ..).1,?_,rfl⟩
  rw [edit_length]
  split <;> omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem time_edit (t : Phases) (r : Nat) (x : Text) :
    executeEdit x.utf8Encode slot.utf8Encode (timing t r).utf8Encode =
      some (finishText t r x).utf8Encode := by
  rw [run_edit,edit,ite_eq_right slot_ne]
  rfl

theorem time_change (t : Phases) (r : Nat) (x : Text) :
    executeEdit x.utf8Encode slot.utf8Encode (timing t r).utf8Encode =
      some x.utf8Encode ↔ Absent slot x := by
  rw [time_edit,Option.some.injEq,← finish_iff t r x]
  rw [← String.toByteArray_ofList,← String.toByteArray_ofList,String.toByteArray_inj]
  exact ⟨fun e => by simpa using congrArg String.toList e,congrArg String.ofList⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

theorem footer_position (a : Text) :
    rfind (a ++ (slot ++ ['\n'])).utf8Encode slot.utf8Encode = some a.utf8Encode.size := by
  rw [rfind_locate _ _ slot_ne,stats_locate]
  rfl

theorem footer_cost (a : Text) :
    steps (a ++ (slot ++ ['\n'])).utf8Encode slot.utf8Encode = 2 := by
  rw [steps,walk_hit (footer_position a)]
  simp only [List.utf8Encode_append,ByteArray.size_append]
  have lf : ['\n'].utf8Encode.size = 1 := by decide +kernel
  rw [lf]
  change _ - _ + 1 = 2
  omega

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem verbose_budget {f : Bool} {v : Reply} (h : verbose f v = true) (k c : Nat) :
    machine k c (beforeTiming f v).utf8Encode slot.utf8Encode
        (timing (metrics v).2.1 (metrics v).2.2).utf8Encode = some (render f v).utf8Encode ↔
      2 ≤ k ∧ (render f v).utf8Encode.size ≤ c := by
  rw [machine_text,edit,ite_eq_right slot_ne]
  have e : steps (beforeTiming f v).utf8Encode slot.utf8Encode = 2 := by
    rw [beforeTiming,h]
    exact footer_cost _
  rw [e]
  simp only [render,finishText,and_true]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def output (guard f : Bool) (v : Reply) : Option ByteArray :=
  let x := utf (beforeTiming f v)
  if guard && !verbose f v then some x else
    executeEdit x (utf slot) (utf (timing (metrics v).2.1 (metrics v).2.2))

theorem reference (f : Bool) (v : Reply) :
    output false f v = some (bytes f v) := by
  simp only [output,Bool.false_and,Bool.false_eq_true,↓reduceIte,time_edit,
    bytes,utf,String.toByteArray_ofList,render]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem repaired (f : Bool) (v : Reply) :
    output true f v = some (utf (guarded f v)) := by
  cases h : verbose f v <;>
    simp [output,h,guarded,utf,String.toByteArray_ofList,time_edit]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem equal_outputs (f : Bool) (v : Reply) :
    output false f v = output true f v ↔
      verbose f v = true ∨ Absent slot (payload v) := by
  rw [reference,repaired,Option.some.injEq,bytes,utf_inj,compatible]

theorem inspect_payload (f : Bool) (v : Reply) :
    output false f v ≠ output true f v ↔
      verbose f v = false ∧ ∃ i, Hit (payload v).utf8Encode slot.utf8Encode i := by
  rw [Ne,equal_outputs,← utf_none _ _ slot_ne]
  constructor
  · intro h
    refine ⟨Bool.eq_false_iff.mpr (fun e => h (.inl e)),?_⟩
    cases e : rfind (payload v).utf8Encode slot.utf8Encode with
    | none => exact False.elim (h (.inr e))
    | some i => exact ⟨i,((rfind_some ..).mp e).1⟩
  · rintro ⟨f',i,k⟩ (a|b)
    · rw [a] at f'
      contradiction
    · exact (rfind_none ..).mp b _ _ (decompose k)

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem yes_byte_test (x : Document) (s : String) (h : x.pre.d = .yes s) :
    output false false (.normal x) = some (utf (yesLead ++ (quoted s ++ ['\n']))) ↔
      rfind s.toByteArray slot.utf8Encode = none := by
  rw [reference,bytes,Option.some.injEq,utf_inj,yes_faithful x s h,
    ← utf_none _ _ slot_ne,← String.toByteArray_ofList,String.ofList_toList]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem no_byte_test (x : Document) (s : String) (h : x.pre.d = .no s) :
    output false false (.normal x) = some (utf (noLead ++ (lit s ++ ['\n']))) ↔
      rfind s.toByteArray slot.utf8Encode = none := by
  rw [reference,bytes,Option.some.injEq,utf_inj,no_faithful x s h,
    ← utf_none _ _ slot_ne,← String.toByteArray_ofList,String.ofList_toList]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem distinguish (d e : Decision) (m n : Metrics)
    (h : statusOf d ≠ .unknown) (k : statusOf e ≠ .unknown) :
    output true false (.normal (sample d m)) = output true false (.normal (sample e n)) ↔
      d = e := by
  rw [repaired,repaired,Option.some.injEq,utf_inj]
  constructor
  · exact guarded_injective d e m n h k
  · rintro rfl
    rw [guarded_compact d m h,guarded_compact d n h]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem split_collision (m : Metrics) :
    ∃ d e : Decision, d ≠ e ∧
      output false false (.normal (sample d m)) = output false false (.normal (sample e m)) ∧
      output true false (.normal (sample d m)) ≠ output true false (.normal (sample e m)) ∧
      output false true (.normal (sample d m)) ≠ output false true (.normal (sample e m)) := by
  obtain ⟨a,b,diff,same,ne⟩ := yes_collision m
  have ne' : Decision.yes a ≠ Decision.yes b := fun h => diff (Decision.yes.inj h)
  refine ⟨.yes a,.yes b,ne',?_,?_,?_⟩
  · rw [reference,reference,Option.some.injEq,byte_eq]
    exact same
  · exact fun e => ne' ((distinguish (.yes a) (.yes b) m m (by intro h; contradiction) (by intro h; contradiction)).mp e)
  · rw [Ne,reference,reference,Option.some.injEq,byte_eq]
    exact ne

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem guarded_status (f : Bool) (v : Reply) :
    classify (guarded f v) = some (status v) := by
  cases h : verbose f v with
  | true =>
    rw [← (compatible f v).mpr (.inl h),classify_render]
  | false =>
    rw [guarded_spec,h]
    simp only [Bool.false_eq_true,↓reduceIte,body,List.append_assoc,classify_lead]

theorem read_guard (f : Bool) (v : Reply) :
    verdictOf (utf (guarded f v)) = some (status v) := by
  rw [verdictOf,utf,String.toByteArray_ofList,
    (text_iff _ (guarded f v)).mpr rfl,Option.bind_some,guarded_status]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem delivered (g f : Bool) (v : Reply) :
    ∃ b, output g f v = some b ∧ b.IsValidUTF8 ∧ verdictOf b = some (status v) := by
  cases g with
  | false =>
    refine ⟨_,reference f v,?_,verdict_read f v⟩
    rw [bytes,utf,String.toByteArray_ofList]
    exact ByteArray.isValidUTF8_utf8Encode
  | true =>
    refine ⟨_,repaired f v,?_,read_guard f v⟩
    rw [utf,String.toByteArray_ofList]
    exact ByteArray.isValidUTF8_utf8Encode

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def transmit (g f : Bool) (ci : CI) : Outcome → Option Process
  | .invalid e => some (syntaxProcess e)
  | .result v => (output g f v).map (report ci (status v))

theorem transmitted (g f : Bool) (ci : CI) (o : Outcome) :
    ∃ x, transmit g f ci o = some x ∧ x.code = selected ci o ∧ x.err = (deliver ci o).err ∧
      observeText ci x = some (view o) := by
  cases o with
  | invalid e => exact ⟨_,rfl,rfl,rfl,view_inverse f ci (.invalid e)⟩
  | result v =>
    obtain ⟨b,e,_,s⟩ := delivered g f v
    refine ⟨report ci (status v) b,by rw [transmit,e,Option.map_some],rfl,rfl,?_⟩
    simp only [observeText,report,↓reduceIte,s,Option.bind_eq_bind,Option.bind_some,view]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def sameObservation (ci : CI) (a b : Process) :=
  a.code = b.code ∧ a.err = b.err ∧ observeText ci a = observeText ci b

theorem compare_transmit (f : Bool) (ci : CI) (o : Outcome) :
    ∃ x y, transmit false f ci o = some x ∧ transmit true f ci o = some y ∧
      sameObservation ci x y := by
  obtain ⟨x,h,a,b,c⟩ := transmitted false f ci o
  obtain ⟨y,k,d,e,z⟩ := transmitted true f ci o
  exact ⟨x,y,h,k,a.trans d.symm,b.trans e.symm,c.trans z.symm⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def Risk (f : Bool) : Outcome → Prop
  | .invalid _ => False
  | .result v => verbose f v = false ∧ ∃ i, Hit (payload v).utf8Encode slot.utf8Encode i

theorem changes (f : Bool) (ci : CI) (o : Outcome) :
    transmit false f ci o ≠ transmit true f ci o ↔ Risk f o := by
  cases o with
  | invalid e => simp [transmit,Risk]
  | result v =>
    rw [Risk,← inspect_payload]
    constructor
    · exact fun h e => h (by rw [transmit,transmit,e])
    · intro h eq
      rw [transmit,transmit,reference,repaired,Option.map_some,Option.map_some] at eq
      have obs := congrArg Process.out (Option.some.inj eq)
      apply h
      rw [reference,repaired]
      exact congrArg some obs

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def runBytes (g f : Bool) (ci : CI) (o : Outcome) :=
  if elapsed o < 2^128 then transmit g f ci o else none

theorem time_domain (g f : Bool) (ci : CI) (o : Outcome) :
    runBytes g f ci o = none ↔ 2^128 ≤ elapsed o := by
  obtain ⟨x,h,_⟩ := transmitted g f ci o
  simp [runBytes,h]

theorem run_impact (f : Bool) (ci : CI) (o : Outcome) :
    runBytes false f ci o ≠ runBytes true f ci o ↔ FitsTime o ∧ Risk f o := by
  simp only [runBytes,FitsTime]
  split <;> rename_i h <;> simp only [h,changes,true_and,false_and,ne_eq,eq_self_iff_true,not_true_eq_false]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem run_ref (f : Bool) (ci : CI) (o : Outcome) :
    runBytes false f ci o = runText f ci o := by
  cases o <;> simp [runBytes,runText,transmit,send,reference]

theorem run_json (f : Bool) (ci : CI) (o : Outcome) (y : Process) :
    runBytes false f ci o = some y ↔
      ∃ x, MatchCLI.run ci o = some x ∧ convert f ci x = some y := by
  rw [run_ref,convert_run,Option.bind_eq_some_iff]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
def Aligned (ci : CI) (a b : Option Process) :=
  (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ sameObservation ci x y

theorem prepared (o : Option Outcome) (f : Bool) (ci : CI) :
    Aligned ci (o.bind (runBytes false f ci)) (o.bind (runBytes true f ci)) := by
  cases o with
  | none => exact .inl ⟨rfl,rfl⟩
  | some v =>
    rw [Option.bind_some,Option.bind_some,runBytes,runBytes]
    split
    · exact .inr (compare_transmit f ci v)
    · exact .inl ⟨rfl,rfl⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem difference (o : Option Outcome) (f : Bool) (ci : CI) :
    o.bind (runBytes false f ci) ≠ o.bind (runBytes true f ci) ↔
      ∃ v, o = some v ∧ FitsTime v ∧ Risk f v := by
  cases o with
  | none => simp
  | some v => simp [run_impact]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem original_of_guard {ci : CI} {a b : Option Process} {y : Process}
    (h : Aligned ci a b) (e : b = some y) :
    ∃ x, a = some x ∧ sameObservation ci x y := by
  rcases h with ⟨_,z⟩ | ⟨x,w,u,v,k⟩
  · rw [z] at e
    contradiction
  · have eq := Option.some.inj (v.symm.trans e)
    subst w
    exact ⟨x,u,k⟩

theorem guarded_of_original {ci : CI} {a b : Option Process} {x : Process}
    (h : Aligned ci a b) (e : a = some x) :
    ∃ y, b = some y ∧ sameObservation ci x y := by
  rcases h with ⟨z,_⟩ | ⟨w,y,u,v,k⟩
  · rw [z] at e
    contradiction
  · have eq := Option.some.inj (u.symm.trans e)
    subst w
    exact ⟨y,v,k⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
theorem prepared_domain (o : Option Outcome) (g f : Bool) (ci : CI) :
    o.bind (runBytes g f ci) = none ↔ o.bind (MatchCLI.run ci) = none := by
  cases o with
  | none => exact Iff.rfl
  | some v => rw [Option.bind_some,Option.bind_some,time_domain,over_limit]

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
open RustNfaArena (Resources)
def executeBytes (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) :=
  (ParserSites.prepareAt engine rs dbg ns q m).bind (runBytes g f ci)

theorem original_eq (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Bool) :
    executeBytes engine rs dbg ns q m ci false f = executeText engine rs dbg ns q m ci f := by
  rw [executeBytes,executeText,show runBytes false f ci = runText f ci from funext (run_ref f ci)]

theorem execute_json (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) :
    (executeBytes engine rs dbg ns q m ci g f = none ↔
        ParserSites.execute engine rs dbg ns q m ci = none) ∧
    executeBytes engine rs dbg ns q m ci false f =
      (ParserSites.execute engine rs dbg ns q m ci).bind (convert f ci) := by
  rw [original_eq]
  exact ⟨prepared_domain _ g f ci,(execute_convert ..).1⟩

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
open RustNfaArena (Resources)
def BoundBytes (rows : List ParserSites.Key) (q : Request) (ci : CI) (f : Bool) (y : Process) :=
  (normalView ci y ↔ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList) ∧
  ∃ x, BoundText rows q ci f x ∧ sameObservation ci x y

theorem bound_bytes (rows : List ParserSites.Key) (pin : rows = ParserSites.keys)
    (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) (y : Process)
    (h : executeBytes engine rs dbg ns q m ci g f = some y) : BoundBytes rows q ci f y := by
  have a : ∃ x, executeBytes engine rs dbg ns q m ci false f = some x ∧ sameObservation ci x y := by
    cases g with
    | false => exact ⟨y,h,rfl,rfl,rfl⟩
    | true => exact original_of_guard (prepared _ f ci) h
  obtain ⟨x,k,s⟩ := a
  rw [original_eq] at k
  have b := bound_text rows pin _ _ _ _ _ _ _ _ _ k
  refine ⟨?_,x,b,s⟩
  rw [normalView,← s.2.2]
  exact b.1

end RegexRel.MatchBytes

namespace RegexRel.MatchBytes

open MatchJSON MatchText

open MatchCLI
open RustNfaArena (Resources)
open AnalysisFiles (extract pinned)
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (rows : List ParserSites.Key) (pin : rows = ParserSites.keys)
    (dbg : Bool) (rs : Resources) (q : Request) (clock : Nat → Nat) (room : Admissible rs q) :
    executeBytes (Outer.interpret text) = executeBytes tableEngine ∧
    (∀ m ci g f y, executeBytes tableEngine rs dbg clock q m ci g f = some y →
      BoundBytes rows q ci f y) ∧
    (∀ m ci f,
      let run := executeBytes tableEngine rs dbg clock q m ci
      run false f = executeText tableEngine rs dbg clock q m ci f ∧
      Aligned ci (run false f) (run true f) ∧
      (run false f ≠ run true f ↔ ∃ v,
        ParserSites.prepareAt tableEngine rs dbg clock q m = some v ∧ FitsTime v ∧ Risk f v)) ∧
    (match ParserSites.parse q.policy q.pattern with
    | .error w => ParserSites.Refusal (extract cs ns a t) dbg rs clock q w ∧
        EarlyText rs dbg clock q w
    | .ok z => ParserSites.Acceptance cs ns a t text dbg rs q clock z ∧
        SuccessfulText text rs q dbg clock z) := by
  refine ⟨congrArg executeBytes (listing_engine text image),?_,?_,?_⟩
  · intro m ci g f y h
    exact bound_bytes rows pin _ _ _ _ _ _ _ _ _ _ h
  · intro m ci f
    exact ⟨original_eq ..,prepared _ f ci,difference _ f ci⟩
  · exact (MatchText.contract cs ns a t text ok image rows pin dbg rs q clock room).2.2

end RegexRel.MatchBytes
