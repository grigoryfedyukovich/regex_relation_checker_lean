module

public import RegexRel.RustResidualMatch

@[expose] public section

namespace RegexRel.RustPreparedNfa

open RustNfaArena
open RustNfaStep (represented)
open RustNfaSubset (Canonical closureSubset closure_canonical)
open RustNfaClosure (Reach)

def wordCount (n : Nat) : Nat := (n + 63) / 64

theorem wordIndexBound {n i : Nat} (inside : i < n) : i / 64 < wordCount n := by
  unfold wordCount
  omega

abbrev Words (n : Nat) := Fin (wordCount n) → BitVec 64

/-- Padding in the last word never contributes an extra state, including
the zero-state representation and a full final word. -/
def Padded {n : Nat} (w : Words n) : Prop :=
  ∀ (block : Fin (wordCount n)) (i : Nat), i < 64 → n ≤ block.val * 64 + i →
    (w block).getLsbD i = false

abbrev Packed (n : Nat) := {w : Words n // Padded w}

def read {n : Nat} (w : Packed n) (i : Fin n) : Bool :=
  (w.val ⟨i.val / 64,wordIndexBound i.isLt⟩).getLsbD (i.val % 64)

def decode {n : Nat} (w : Packed n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => read w i = true)

theorem decode_mem {n : Nat} (w : Packed n) (i : Fin n) :
    i ∈ decode w ↔ read w i = true := by simp [decode]

def clear (n : Nat) : Packed n :=
  ⟨fun _ => 0,fun _ _ _ _ => BitVec.getLsbD_zero⟩

theorem decode_clear (n : Nat) : decode (clear n) = ∅ := by
  ext i
  simp [decode_mem,read,clear]

def makeWord (bits : Fin 64 → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

theorem readWord (bits : Fin 64 → Bool) (i : Nat) (h : i < 64) :
    (makeWord bits).getLsbD i = bits ⟨i,h⟩ := by
  rw [makeWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [h]

def encode {n : Nat} (ids : Finset (Fin n)) : Packed n :=
  ⟨fun block => makeWord (fun i =>
    if h : block.val * 64 + i.val < n then decide (⟨_,h⟩ ∈ ids) else false), by
    intro block i hi hpad
    rw [readWord _ i hi]
    exact dite_eq_right (Nat.not_lt_of_ge hpad)⟩

theorem read_encode {n : Nat} (ids : Finset (Fin n)) (i : Fin n) :
    read (encode ids) i = decide (i ∈ ids) := by
  unfold read encode
  rw [readWord _ _ (Nat.mod_lt _ (by decide))]
  have rebuild : i.val / 64 * 64 + i.val % 64 = i.val := by omega
  have inside : i.val / 64 * 64 + i.val % 64 < n := rebuild.symm ▸ i.isLt
  rw [dite_eq_left inside]
  exact congrArg (fun q : Fin n => decide (q ∈ ids)) (Fin.ext rebuild)

theorem decode_encode {n : Nat} (ids : Finset (Fin n)) : decode (encode ids) = ids := by
  ext i
  simp only [decode_mem,read_encode,decide_eq_true_eq]

theorem packed_ext {n : Nat} (a b : Packed n) (same : decode a = decode b) : a = b := by
  apply Subtype.ext
  funext word
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases inRange : word.val * 64 + i < n
  · let q : Fin n := ⟨word.val * 64 + i,inRange⟩
    have block : q.val / 64 = word.val := by dsimp [q]; omega
    have bit : q.val % 64 = i := by dsimp [q]; omega
    have eq : read a q = read b q := by
      apply Bool.eq_iff_iff.mpr
      rw [← decode_mem, ← decode_mem, same]
    have sameBlock : (⟨q.val / 64,wordIndexBound q.isLt⟩ : Fin (wordCount n)) = word :=
      Fin.ext block
    simpa only [read,sameBlock,bit] using eq
  · rw [a.property word i hi (Nat.le_of_not_gt inRange),
      b.property word i hi (Nat.le_of_not_gt inRange)]

def union {n : Nat} (a b : Packed n) : Packed n :=
  ⟨fun w => a.val w ||| b.val w, by
    intro word i hi valid
    simp only [BitVec.getLsbD_or,a.property word i hi valid,b.property word i hi valid,Bool.or_false]⟩

theorem decode_union {n : Nat} (a b : Packed n) : decode (union a b) = decode a ∪ decode b := by
  ext i
  simp only [decode_mem,read,union,BitVec.getLsbD_or,Bool.or_eq_true,Finset.mem_union]

def writeBit {n : Nat} (w : Packed n) (i : Fin n) : Packed n :=
  ⟨fun block => if block.val = i.val / 64 then w.val block ||| ((1 : BitVec 64) <<< (i.val % 64))
    else w.val block, by
      intro block bit small padding
      by_cases e : block.val = i.val / 64
      · simp only [ite_eq_left e,BitVec.getLsbD_or,w.property block bit small padding,
          Bool.false_or,BitVec.getLsbD_shiftLeft]
        have different : bit ≠ i.val % 64 := by
          intro same
          have inside := i.isLt
          omega
        by_cases lower : bit < i.val % 64
        · simp [lower]
        · have farther : bit - i.val % 64 ≠ 0 := by omega
          simp [farther]
      · simpa only [ite_eq_right e] using w.property block bit small padding⟩

private theorem mask_bit (c b : Nat) (hb : b < 64) :
    ((1 : BitVec 64) <<< c).getLsbD b = decide (b = c) := by
  simp only [BitVec.getLsbD_shiftLeft,hb,decide_true,Bool.true_and]
  by_cases less : b < c
  · have ne : b ≠ c := Nat.ne_of_lt less
    simp [less,ne]
  · have eq : b - c = 0 ↔ b = c := by omega
    simp [less,eq]

theorem decode_write {n : Nat} (w : Packed n) (i : Fin n) :
    decode (writeBit w i) = insert i (decode w) := by
  ext q
  simp only [decode_mem,read,writeBit,Finset.mem_insert]
  by_cases same : q.val / 64 = i.val / 64
  · simp only [ite_eq_left same,BitVec.getLsbD_or,mask_bit _ _ (Nat.mod_lt _ (by decide)),Bool.or_eq_true,decide_eq_true_eq]
    have exactId : q.val % 64 = i.val % 64 ↔ q = i := by
      constructor
      · intro bit
        apply Fin.ext
        omega
      · rintro rfl; rfl
    rw [exactId,or_comm]
  · have diff : q ≠ i := by rintro rfl; exact same rfl
    simp [same,diff]

def iter {n : Nat} (w : Packed n) : List (Fin n) :=
  (List.finRange n).filter (read w)

theorem iter_exact {n : Nat} (w : Packed n) : (iter w).toFinset = decode w := by
  ext i
  simp [iter,decode_mem]

theorem iter_ordered {n : Nat} (w : Packed n) : (iter w).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa using lt

def isEmpty {n : Nat} (a : Packed n) : Bool :=
  (List.finRange (wordCount n)).all (fun w => decide (a.val w = 0))

def subset {n : Nat} (a b : Packed n) : Bool :=
  (List.finRange (wordCount n)).all (fun w => decide ((a.val w &&& ~~~ b.val w) = 0))

def intersects {n : Nat} (a b : Packed n) : Bool :=
  (List.finRange (wordCount n)).any (fun w => decide ((a.val w &&& b.val w) ≠ 0))

private theorem read_word_as_state {n : Nat} (a : Packed n) (block : Fin (wordCount n))
    (i : Nat) (h : block.val * 64 + i < n) (hi : i < 64) :
    (a.val block).getLsbD i = read a ⟨block.val * 64 + i,h⟩ := by
  unfold read
  have index : (block.val * 64 + i) / 64 = block.val := by omega
  have bit : (block.val * 64 + i) % 64 = i := by omega
  rw [bit]
  congr 1
  exact congrArg a.val (Fin.ext index.symm)

theorem subset_exact {n : Nat} (a b : Packed n) :
    subset a b = true ↔ decode a ⊆ decode b := by
  simp only [subset,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  constructor
  · intro every q hq
    have atWord := (BitVec.eq_of_getLsbD_eq_iff.mp (every ⟨_,wordIndexBound q.isLt⟩))
      (q.val % 64) (Nat.mod_lt _ (by decide))
    simp only [decode_mem,read] at hq ⊢
    simp [Nat.mod_lt _ (by decide : 0 < 64),hq] at atWord
    exact atWord
  · intro cover block
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro bit small
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,small,decide_true,Bool.true_and]
    by_cases h : block.val * 64 + bit < n
    · rw [read_word_as_state a block bit h small,read_word_as_state b block bit h small]
      by_cases yes : read a ⟨block.val * 64 + bit,h⟩ = true
      · have hb := (decode_mem b _).mp (cover ((decode_mem a _).mpr yes))
        simp [yes,hb]
      · simp [Bool.eq_false_iff.mpr yes]
    · rw [a.property block bit small (Nat.le_of_not_gt h)]
      simp

theorem empty_exact {n : Nat} (a : Packed n) : isEmpty a = true ↔ decode a = ∅ := by
  simp only [isEmpty,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  constructor
  · intro h
    have same : a = clear n := Subtype.ext (funext h)
    rw [same,decode_clear]
  · intro h
    have same := packed_ext a (clear n) (h.trans (decode_clear n).symm)
    subst a
    exact fun _ => rfl

theorem intersects_exact {n : Nat} (a b : Packed n) :
    intersects a b = true ↔ (decode a ∩ decode b).Nonempty := by
  simp only [intersects,List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨word,nonzero⟩
    by_contra no
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases inside : word.val * 64 + i < n
    · rw [read_word_as_state a word i inside hi,read_word_as_state b word i inside hi]
      rw [show (0 : BitVec 64).getLsbD i = false by simp]
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨aa,bb⟩ := (Bool.and_eq_true _ _).mp hit
      exact no ⟨_,Finset.mem_inter.mpr ⟨(decode_mem a _).mpr aa,(decode_mem b _).mpr bb⟩⟩
    · rw [a.property word i hi (Nat.le_of_not_gt inside)]
      simp
  · rintro ⟨q,hq⟩
    obtain ⟨aa,bb⟩ := Finset.mem_inter.mp hq
    refine ⟨⟨q.val / 64,wordIndexBound q.isLt⟩,?_⟩
    intro eq
    have h := (BitVec.eq_of_getLsbD_eq_iff.mp eq) (q.val % 64) (Nat.mod_lt _ (by decide))
    simp only [BitVec.getLsbD_and] at h
    change (read a q && read b q) = (0 : BitVec 64).getLsbD (q.val % 64) at h
    simp [(decode_mem a q).mp aa,(decode_mem b q).mp bb] at h

def unionAll {n : Nat} (words : List (Packed n)) : Packed n :=
  words.foldr union (clear n)

theorem mem_unionAll {n : Nat} (words : List (Packed n)) (q : Fin n) :
    q ∈ decode (unionAll words) ↔ ∃ w ∈ words, q ∈ decode w := by
  induction words with
  | nil => simp [unionAll,decode_clear]
  | cons a rest ih =>
      change q ∈ decode (union a (unionAll rest)) ↔ _
      rw [decode_union,Finset.mem_union,ih]
      constructor
      · rintro (one | ⟨w,hw,hq⟩)
        · exact ⟨a,List.mem_cons_self,one⟩
        · exact ⟨w,List.mem_cons_of_mem _ hw,hq⟩
      · rintro ⟨w,hw,hq⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl hq
        · exact Or.inr ⟨w,hw,hq⟩

def fromIds (n : Nat) (ids : List Nat) : Packed n :=
  encode (Finset.univ.filter (fun i : Fin n => i.val ∈ ids))

theorem fromIds_exact (n : Nat) (ids : List Nat) (q : Fin n) :
    q ∈ decode (fromIds n ids) ↔ q.val ∈ ids := by simp [fromIds,decode_encode]

def epsRow (nfa : Nfa) (q : Fin nfa.states.length) : Packed nfa.states.length :=
  fromIds nfa.states.length ((closureSubset nfa nfa.states.length [q.val]).getD [])

theorem epsRow_correct {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (q r : Fin nfa.states.length) :
    r ∈ decode (epsRow nfa q) ↔ r ∈ (interpret nfa wf).toMathlib.εClosure {q} := by
  obtain ⟨ids,ran,canonical,bounded,distinct,exactIds⟩ :=
    closure_canonical rs nfa wf nfa.states.length (Nat.le_refl _) [q.val]
      (fun i hi => (List.mem_singleton.mp hi).symm ▸ q.isLt)
  simp only [epsRow,ran,Option.getD_some,fromIds_exact,exactIds]
  rw [RustNfaClosure.closure_semantics wf]
  have one : {p : Fin nfa.states.length | p.val ∈ [q.val]} = {q} := by
    ext p
    simp [Fin.ext_iff]
  rw [one]

def packedStart (nfa : Nfa) : Packed nfa.states.length :=
  fromIds nfa.states.length ((RustNfaStep.startSubset nfa nfa.states.length).getD [])

theorem packedStart_correct {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (q : Fin nfa.states.length) :
    q ∈ decode (packedStart nfa) ↔ q ∈ (interpret nfa wf).toMathlib.eval [] := by
  obtain ⟨ids,ran,_,sem⟩ := RustNfaStep.start_semantic wf _ (Nat.le_refl _)
  simp only [packedStart,ran,Option.getD_some,fromIds_exact]
  exact Set.ext_iff.mp sem q

def deltaOf (nfa : Nfa) (letter : Scalar) (q : Fin nfa.states.length) :
    Packed nfa.states.length :=
  let hits := (RustNfaStep.targets nfa nfa.states.length letter [q.val]).getD []
  unionAll (hits.filterMap (fun d =>
    if ok : d < nfa.states.length then some (epsRow nfa ⟨d,ok⟩) else none))

theorem deltaOf_correct {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa) (c : Scalar)
    (q r : Fin nfa.states.length) :
    r ∈ decode (deltaOf nfa c q) ↔
      r ∈ (interpret nfa wf).toMathlib.εClosure ((interpret nfa wf).toMathlib.step q (some c)) := by
  let graph := (interpret nfa wf).toMathlib
  obtain ⟨ids,computed,_,bounded,exactIds⟩ :=
    RustNfaStep.targets_contract wf _ (Nat.le_refl _) c [q.val]
      (fun i hi => (List.mem_singleton.mp hi).symm ▸ q.isLt)
  simp only [deltaOf,computed,Option.getD_some,mem_unionAll,List.mem_filterMap]
  change _ ↔ r ∈ graph.εClosure _
  rw [εNFA.mem_εClosure_iff_exists]
  have target (d : Fin nfa.states.length) :
      d.val ∈ ids ↔ d ∈ graph.step q (some c) := by
    rw [exactIds,RustNfaStep.direct_spec wf]
    constructor
    · rintro ⟨p,hp,hit⟩
      have e : p = q := Fin.ext (List.mem_singleton.mp hp)
      exact e ▸ hit
    · exact fun hit => ⟨q,List.mem_cons_self,hit⟩
  constructor
  · rintro ⟨p,⟨d,hd,hr⟩,hp⟩
    have bound := bounded d hd
    simp only [dite_eq_left bound,Option.some.injEq] at hr
    obtain rfl := hr
    have rr := (epsRow_correct wf ⟨d,bound⟩ r).mp hp
    rw [εNFA.mem_εClosure_iff_exists] at rr
    obtain ⟨entry,eq,chain⟩ := rr
    have e : entry = (⟨d,bound⟩ : Fin nfa.states.length) := eq
    exact ⟨entry,e.symm ▸ (target ⟨d,bound⟩).mp hd,chain⟩
  · rintro ⟨d, hd, path⟩
    have hit := (target d).mpr hd
    refine ⟨epsRow nfa d,⟨d.val,hit,?_⟩,(epsRow_correct wf d r).mpr ?_⟩
    · rw [dite_eq_left d.isLt]
    · rw [εNFA.mem_εClosure_iff_exists]
      exact ⟨d,rfl,path⟩

structure Prepared (n parts : Nat) where
  start : Packed n
  final : Fin n
  delta : Fin n → Fin parts → Packed n

def prepare {rs : Resources} (nfa : Nfa) (wf : NfaWF rs nfa) (letters : List Scalar) :
    Prepared nfa.states.length letters.length :=
  ⟨packedStart nfa,⟨nfa.accept,wf.acceptValid⟩,fun q p => deltaOf nfa letters[p] q⟩

def post {n parts : Nat} (table : Prepared n parts) (s : Packed n) (p : Fin parts) :
    Packed n := unionAll ((iter s).map (table.delta · p))

theorem post_rows {n parts : Nat} (table : Prepared n parts) (s : Packed n) (p : Fin parts)
    (r : Fin n) : r ∈ decode (post table s p) ↔
      ∃ q ∈ decode s, r ∈ decode (table.delta q p) := by
  simp only [post,mem_unionAll,List.mem_map]
  constructor
  · rintro ⟨row,⟨q,hq,rfl⟩,hr⟩
    exact ⟨q,(by rw [← iter_exact]; exact List.mem_toFinset.mpr hq),hr⟩
  · rintro ⟨q,hq,hr⟩
    rw [← iter_exact] at hq
    exact ⟨_,⟨q,List.mem_toFinset.mp hq,rfl⟩,hr⟩

theorem post_correct {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (letters : List Scalar) (s : Packed nfa.states.length) (p : Fin letters.length)
    (r : Fin nfa.states.length) :
    r ∈ decode (post (prepare nfa wf letters) s p) ↔
      r ∈ (interpret nfa wf).toMathlib.stepSet {q | q ∈ decode s} letters[p] := by
  rw [post_rows, εNFA.mem_stepSet_iff]
  exact ⟨fun ⟨q,hq,hr⟩ => ⟨q,hq,(deltaOf_correct wf _ q r).mp hr⟩,
    fun ⟨q,hq,hr⟩ => ⟨q,hq,(deltaOf_correct wf _ q r).mpr hr⟩⟩

def accepts {n p : Nat} (t : Prepared n p) (s : Packed n) : Bool := read s t.final

theorem accepts_reflects {n p : Nat} (t : Prepared n p) (s : Packed n) :
    accepts t s = true ↔ t.final ∈ decode s := (decode_mem s _).symm

def flatIndex {n parts : Nat} (q : Fin n) (p : Fin parts) : Nat := q.val * parts + p.val

theorem flatIndex_coordinates {n parts : Nat} (q : Fin n) (p : Fin parts) :
    flatIndex q p / parts = q.val ∧ flatIndex q p % parts = p.val := by
  have positive := Nat.zero_lt_of_lt p.isLt
  simp [flatIndex,Nat.mul_comm q.val parts,Nat.mul_add_div positive,
    Nat.div_eq_of_lt p.isLt,Nat.mod_eq_of_lt p.isLt]

theorem flatIndex_inside {n parts : Nat} (q : Fin n) (p : Fin parts) :
    flatIndex q p < n * parts := by
  have next := Nat.succ_le_of_lt q.isLt
  have block := Nat.mul_le_mul_right parts next
  rw [Nat.succ_mul] at block
  unfold flatIndex
  omega

theorem flatIndex_injective {n parts : Nat} {q r : Fin n} {p t : Fin parts}
    (e : flatIndex q p = flatIndex r t) : q = r ∧ p = t := by
  have l := flatIndex_coordinates q p
  have h := flatIndex_coordinates r t
  exact ⟨Fin.ext (l.1.symm.trans ((congrArg (· / parts) e).trans h.1)),
    Fin.ext (l.2.symm.trans ((congrArg (· % parts) e).trans h.2))⟩

noncomputable instance {n : Nat} : DecidableEq (Packed n) := Classical.decEq _

theorem cached_post {n p : Nat} (table : Prepared n p)
    (hash : Packed n × Fin p → UInt64)
    (cache : List (RustResidualCache.Entry (Packed n × Fin p) (Packed n)))
    (h : RustResidualCache.Valid hash (fun v => post table v.1 v.2) cache)
    (states : Packed n) (letter : Fin p) :
    let out := RustResidualCache.memo hash (fun v => post table v.1 v.2) (states,letter) cache
    out.1 = post table states letter ∧
      RustResidualCache.Valid hash (fun v => post table v.1 v.2) out.2 :=
  RustResidualCache.cache_transparency hash (fun v => post table v.1 v.2) (states,letter) cache h

def leftSlot (n m : Nat) : Fin n ↪ Fin (n+m) :=
  ⟨fun q => ⟨q.val,by omega⟩,fun a b h => Fin.ext (congrArg (fun q : Fin (n+m) => q.val) h)⟩

def rightSlot (n m : Nat) : Fin m ↪ Fin (n+m) :=
  ⟨fun q => ⟨n + q.val,by omega⟩,fun a b h => by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change n + a.val = n + b.val at eq
    omega⟩

theorem slots_disjoint {n m : Nat} (l : Fin n) (r : Fin m) :
    leftSlot n m l ≠ rightSlot n m r := by
  intro same
  have h := congrArg Fin.val same
  change l.val = n + r.val at h
  have small := l.isLt
  omega

def combine {n m : Nat} (a : Packed n) (b : Packed m) : Packed (n+m) :=
  encode ((decode a).map (leftSlot n m) ∪ (decode b).map (rightSlot n m))

theorem combine_mem {n m : Nat} (a : Packed n) (b : Packed m) (q : Fin (n+m)) :
    q ∈ decode (combine a b) ↔
      (∃ l ∈ decode a, leftSlot n m l = q) ∨ (∃ r ∈ decode b, rightSlot n m r = q) := by
  simp only [combine,decode_encode,Finset.mem_union,Finset.mem_map]

theorem combine_left {n m : Nat} (a : Packed n) (b : Packed m) (q : Fin n) :
    leftSlot n m q ∈ decode (combine a b) ↔ q ∈ decode a := by
  rw [combine_mem]
  constructor
  · rintro (⟨i,hi,eq⟩ | ⟨i,hi,eq⟩)
    · exact (leftSlot n m).injective eq ▸ hi
    · exact False.elim (slots_disjoint q i eq.symm)
  · exact fun h => Or.inl ⟨q,h,rfl⟩

theorem combine_right {n m : Nat} (a : Packed n) (b : Packed m) (q : Fin m) :
    rightSlot n m q ∈ decode (combine a b) ↔ q ∈ decode b := by
  rw [combine_mem]
  constructor
  · rintro (⟨i,hi,eq⟩ | ⟨i,hi,eq⟩)
    · exact False.elim (slots_disjoint i q eq)
    · exact (rightSlot n m).injective eq ▸ hi
  · exact fun h => Or.inr ⟨q,h,rfl⟩

def combinedDelta {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (q : Fin (n+m)) (letter : Fin p) : Packed (n+m) :=
  if h : q.val < n then combine (a.delta ⟨q.val,h⟩ letter) (clear m)
  else combine (clear n) (b.delta ⟨q.val - n,by have bound := q.isLt; omega⟩ letter)

theorem combined_left_delta {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (q : Fin n) (letter : Fin p) :
    combinedDelta a b (leftSlot n m q) letter = combine (a.delta q letter) (clear m) := by
  have lt : (leftSlot n m q).val < n := q.isLt
  rw [combinedDelta,dite_eq_left lt]
  rfl

theorem combined_right_delta {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (q : Fin m) (letter : Fin p) :
    combinedDelta a b (rightSlot n m q) letter = combine (clear n) (b.delta q letter) := by
  have lo : ¬ (rightSlot n m q).val < n := by change ¬ n + q.val < n; omega
  rw [combinedDelta,dite_eq_right lo]
  have index : (⟨(rightSlot n m q).val - n,by have bound := (rightSlot n m q).isLt; omega⟩ : Fin m) = q :=
    Fin.ext (by change n + q.val - n = q.val; omega)
  rw [index]

def combinedPost {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (s : Packed (n+m)) (c : Fin p) : Packed (n+m) :=
  unionAll ((iter s).map (combinedDelta a b · c))

theorem combined_post_rows {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (s : Packed (n+m)) (c : Fin p) (r : Fin (n+m)) :
    r ∈ decode (combinedPost a b s c) ↔
      ∃ q ∈ decode s, r ∈ decode (combinedDelta a b q c) := by
  simp only [combinedPost,mem_unionAll,List.mem_map]
  constructor
  · rintro ⟨row,⟨q,hq,rfl⟩,hr⟩
    exact ⟨q,(by rw [← iter_exact]; exact List.mem_toFinset.mpr hq),hr⟩
  · rintro ⟨q,hq,hr⟩
    rw [← iter_exact] at hq
    exact ⟨_,⟨q,List.mem_toFinset.mp hq,rfl⟩,hr⟩

theorem combined_post_correct {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (s : Packed n) (t : Packed m) (c : Fin p) :
    combinedPost a b (combine s t) c = combine (post a s c) (post b t c) := by
  apply packed_ext
  ext r
  rw [combined_post_rows,combine_mem]
  constructor
  · rintro ⟨q,element,hit⟩
    rcases (combine_mem s t q).mp element with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · rw [combined_left_delta] at hit
      rcases (combine_mem _ _ _).mp hit with ⟨v,hv,eq⟩ | ⟨v,hv,eq⟩
      · exact Or.inl ⟨v,(post_rows a s c v).mpr ⟨i,hi,hv⟩,eq⟩
      · simp [decode_clear] at hv
    · rw [combined_right_delta] at hit
      rcases (combine_mem _ _ _).mp hit with ⟨v,hv,eq⟩ | ⟨v,hv,eq⟩
      · simp [decode_clear] at hv
      · exact Or.inr ⟨v,(post_rows b t c v).mpr ⟨j,hj,hv⟩,eq⟩
  · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
    · obtain ⟨i,hi,path⟩ := (post_rows a s c v).mp hv
      refine ⟨leftSlot n m i,(combine_left s t i).mpr hi,?_⟩
      rw [combined_left_delta]
      exact (combine_left _ _ v).mpr path
    · obtain ⟨j,hj,path⟩ := (post_rows b t c v).mp hv
      refine ⟨rightSlot n m j,(combine_right s t j).mpr hj,?_⟩
      rw [combined_right_delta]
      exact (combine_right _ _ v).mpr path

def finalMask {n m p : Nat} (a : Prepared n p) (b : Prepared m p) : Packed (n+m) :=
  combine (encode {a.final}) (encode {b.final})

theorem combined_accepts {n m p : Nat} (a : Prepared n p) (b : Prepared m p)
    (s : Packed n) (t : Packed m) :
    intersects (combine s t) (finalMask a b) = true ↔ accepts a s = true ∨ accepts b t = true := by
  rw [intersects_exact,accepts_reflects,accepts_reflects]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hit,final⟩ := Finset.mem_inter.mp hq
    rcases (combine_mem s t q).mp hit with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · have f := (combine_left _ _ i).mp final
      rw [decode_encode,Finset.mem_singleton] at f
      exact Or.inl (f ▸ hi)
    · have f := (combine_right _ _ j).mp final
      rw [decode_encode,Finset.mem_singleton] at f
      exact Or.inr (f ▸ hj)
  · rintro (left | right)
    · refine ⟨leftSlot n m a.final,Finset.mem_inter.mpr ⟨(combine_left s t a.final).mpr left,?_⟩⟩
      apply (combine_left _ _ a.final).mpr
      rw [decode_encode]
      exact Finset.mem_singleton_self _
    · refine ⟨rightSlot n m b.final,Finset.mem_inter.mpr ⟨(combine_right s t b.final).mpr right,?_⟩⟩
      apply (combine_right _ _ b.final).mpr
      rw [decode_encode]
      exact Finset.mem_singleton_self _

/-- Shared interface for prepared inclusion posts and disjoint HKC state
spaces, with bit-level set reflection. -/
theorem bitset_and_prepared_correct {resources : Resources} {nfa : Nfa}
    (wf : NfaWF resources nfa) (letters : List Scalar)
    (s t : Packed nfa.states.length) (p : Fin letters.length) (q : Fin nfa.states.length) :
    (subset s t = true ↔ decode s ⊆ decode t) ∧
    decode (union s t) = decode s ∪ decode t ∧
    (q ∈ decode (post (prepare nfa wf letters) s p) ↔
      q ∈ (interpret nfa wf).toMathlib.stepSet {z | z ∈ decode s} letters[p]) ∧
    (accepts (prepare nfa wf letters) s = true ↔
      (⟨nfa.accept,wf.acceptValid⟩ : Fin nfa.states.length) ∈ decode s) :=
  ⟨subset_exact s t,decode_union s t,post_correct wf letters s p q,accepts_reflects _ _⟩

end RegexRel.RustPreparedNfa
