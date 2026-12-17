module

public import RegexRel.RegexReportProtocol
public import RegexRel.Brzozowski
public import RegexRel.Antimirov
public import Mathlib.Data.List.Dedup

@[expose] public section

namespace RegexRel.RustResidualAlgebra

open CegarFreshness PublicAst RustAstAdapter

inductive Reg where
  | null
  | eps
  | atom (ranges : List Interval)
  | concat (parts : List Reg)
  | alt (branches : List Reg)
  | star (body : Reg)
  deriving Repr

namespace Reg

mutual
  def same : Reg → Reg → Bool
    | .null, .null | .eps, .eps => true
    | .atom a, .atom b => decide (a = b)
    | .concat a, .concat b | .alt a, .alt b => sameList a b
    | .star a, .star b => same a b
    | _, _ => false
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf

  def sameList : List Reg → List Reg → Bool
    | [], [] => true
    | a :: as, b :: bs => same a b && sameList as bs
    | _, _ => false
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf <;> omega
end

theorem same_iff (a b : Reg) : same a b = true ↔ a = b := by
  revert b
  refine Reg.rec
    (motive_1 := fun a => ∀ b, same a b = true ↔ a = b)
    (motive_2 := fun as => ∀ bs, sameList as bs = true ↔ as = bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro b
    cases b <;> simp [same]
  · intro b
    cases b <;> simp [same]
  · intro r b
    cases b <;> simp [same]
  · intro rs ih b
    cases b <;> simp [same, ih]
  · intro rs ih b
    cases b <;> simp [same, ih]
  · intro r ih b
    cases b <;> simp [same, ih]
  · intro b
    cases b <;> simp [sameList]
  · intro r rs ih it b
    cases b <;> simp [sameList, ih, it]

instance : DecidableEq Reg := fun a b =>
  if h : same a b = true then isTrue ((same_iff a b).mp h)
  else isFalse (h ∘ (same_iff a b).mpr)

/-- Constructor rank, vector length, and then the contents in source order. -/
def orderKey : Reg → List Nat
  | .null => [0]
  | .eps => [1]
  | .atom ranges => 2 :: ranges.length :: ranges.flatMap (fun i => [i.lo, i.hi])
  | .concat parts => 3 :: parts.length :: parts.flatMap orderKey
  | .alt branches => 4 :: branches.length :: branches.flatMap orderKey
  | .star body => 5 :: orderKey body

def ordered (a b : Reg) : Bool := decide (¬ List.Lex (· < ·) b.orderKey a.orderKey)

theorem ordered_trans (a b c : Reg) (ab : ordered a b) (bc : ordered b c) :
    ordered a c := by
  simp only [ordered, decide_eq_true_eq] at ab bc ⊢
  exact @List.le_trans Nat _ _ _ _ _ _ _ ab bc

theorem ordered_total (a b : Reg) : ordered a b || ordered b a := by
  simp only [ordered, Bool.or_eq_true, decide_eq_true_eq]
  exact List.le_total a.orderKey b.orderKey

def toBinary : Reg → Regex (List Interval)
  | .null => .zero
  | .eps => .eps
  | .atom ranges => .atom ranges
  | .concat parts => Regex.concatList (parts.map toBinary)
  | .alt branches => Regex.altList (branches.map toBinary)
  | .star body => .star (toBinary body)

def label (ranges : List Interval) (c : Scalar) : Bool :=
  ranges.any (fun i => i.contains c)

def denote : Reg → Language Scalar
  | .null => 0
  | .eps => 1
  | .atom ranges => {w | ∃ c, label ranges c = true ∧ w = [c]}
  | .concat parts => concatLanguages (parts.map denote)
  | .alt branches => unionLanguages (branches.map denote)
  | .star body => KStar.kstar (denote body)

theorem toBinary_correct (r : Reg) : r.toBinary.denote label = r.denote := by
  induction r using Reg.rec
      (motive_2 := fun rs => rs.map (fun r => r.toBinary.denote label) = rs.map denote) with
  | null | eps | atom _ => simp only [toBinary, denote, Regex.denote_zero, Regex.denote_eps, Regex.denote_atom] <;> rfl
  | nil => rfl
  | concat rs ih =>
      simpa only [toBinary, denote, denote_concatList, List.map_map, Function.comp_def]
        using congrArg concatLanguages ih
  | alt rs ih =>
      simpa only [toBinary, denote, denote_altList, List.map_map, Function.comp_def]
        using congrArg unionLanguages ih
  | star r ih => simp only [toBinary, denote, Regex.denote_star, ih]
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

def mkAtom (ranges : List Interval) : Reg :=
  if ranges.isEmpty then .null else .atom ranges

def mkStar : Reg → Reg
  | .null | .eps => .eps
  | .star body => .star body
  | body => .star body

def flattenConcat : List Reg → Option (List Reg)
  | [] => some []
  | .null :: _ => none
  | .eps :: tail => flattenConcat tail
  | .concat inner :: tail => (flattenConcat tail).map (inner ++ ·)
  | head :: tail => (flattenConcat tail).map (head :: ·)

def flattenAlt : List Reg → List Reg
  | [] => []
  | .null :: tail => flattenAlt tail
  | .alt inner :: tail => inner ++ flattenAlt tail
  | head :: tail => head :: flattenAlt tail

def mkConcat (parts : List Reg) : Reg :=
  match flattenConcat parts with
  | none => .null
  | some [] => .eps
  | some [r] => r
  | some (r :: s :: tail) => .concat (r :: s :: tail)

def canonicalAlt (branches : List Reg) : List Reg :=
  (flattenAlt branches).dedup.mergeSort ordered

def mkAlt (branches : List Reg) : Reg :=
  match canonicalAlt branches with
  | [] => .null
  | [r] => r
  | r :: s :: tail => .alt (r :: s :: tail)

theorem canonicalAlt_mem (r : Reg) (rs : List Reg) :
    r ∈ canonicalAlt rs ↔ r ∈ flattenAlt rs := by
  simp [canonicalAlt, List.mem_mergeSort, List.mem_dedup]

theorem canonicalAlt_sorted (rs : List Reg) : (canonicalAlt rs).Pairwise (fun a b => ordered a b = true) :=
  List.pairwise_mergeSort ordered_trans ordered_total _

theorem canonicalAlt_nodup (rs : List Reg) : (canonicalAlt rs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

private theorem concat_append (a b : List (Language Scalar)) :
    concatLanguages (a ++ b) = concatLanguages a * concatLanguages b := by
  induction a with
  | nil => simp [concatLanguages]
  | cons a as ih => simp [concatLanguages, ih, mul_assoc]

private theorem concat_replicate (n : Nat) (L : Language Scalar) :
    concatLanguages (List.replicate n L) = L ^ n := by
  induction n with
  | zero => simp [concatLanguages]
  | succ n ih => simp [List.replicate_succ, concatLanguages, ih, pow_succ']

private theorem mem_union (w : List Scalar) (rs : List Reg) :
    w ∈ unionLanguages (rs.map denote) ↔ ∃ r ∈ rs, w ∈ r.denote := by
  induction rs with
  | nil => simp [unionLanguages]
  | cons r rs ih => simp [unionLanguages, Language.mem_add, ih]

theorem mkAtom_correct (ranges : List Interval) :
    (mkAtom ranges).denote = (.atom ranges : Reg).denote := by
  cases ranges with
  | nil =>
    ext w
    simp only [mkAtom, List.isEmpty_nil, ite_true, denote]
    change w ∈ (0 : Language Scalar) ↔ ∃ c, label [] c = true ∧ w = [c]
    simp only [label, List.any_nil, Bool.false_eq_true, false_and, exists_false, Language.notMem_zero]
  | cons => rfl

theorem mkStar_correct (r : Reg) : (mkStar r).denote = KStar.kstar r.denote := by
  cases r <;> simp [mkStar, denote, kstar_zero, kstar_one, kstar_idem]

private theorem flattenConcat_correct (rs : List Reg) :
    (match flattenConcat rs with
      | none => 0
      | some parts => concatLanguages (parts.map denote)) = concatLanguages (rs.map denote) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases tail : flattenConcat rs <;> cases r <;>
      simp [flattenConcat, tail, denote, concatLanguages, concat_append, ← ih]
    exact (mul_zero _).symm

theorem mkConcat_correct (rs : List Reg) :
    (mkConcat rs).denote = concatLanguages (rs.map denote) := by
  rw [← flattenConcat_correct rs]
  cases h : flattenConcat rs with
  | none => simp [mkConcat, h, denote]
  | some parts =>
    cases parts with
    | nil => simp [mkConcat, h, denote, concatLanguages]
    | cons r rest =>
      cases rest <;> simp [mkConcat, h, denote, concatLanguages]

private theorem union_append (a b : List (Language Scalar)) :
    unionLanguages (a ++ b) = unionLanguages a + unionLanguages b := by
  induction a with
  | nil => simp [unionLanguages]
  | cons a as ih => simp [unionLanguages, ih, add_assoc]

private theorem flattenAlt_correct (rs : List Reg) :
    unionLanguages ((flattenAlt rs).map denote) = unionLanguages (rs.map denote) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [flattenAlt, denote, unionLanguages, union_append, ih]

theorem mkAlt_correct (rs : List Reg) :
    (mkAlt rs).denote = unionLanguages (rs.map denote) := by
  have sameUnion : unionLanguages ((canonicalAlt rs).map denote) =
      unionLanguages (rs.map denote) := by
    calc
      _ = unionLanguages ((flattenAlt rs).map denote) := by
        ext w
        simp only [mem_union, canonicalAlt_mem]
      _ = _ := flattenAlt_correct rs
  rw [← sameUnion]
  cases h : canonicalAlt rs with
  | nil => simp [mkAlt, h, denote, unionLanguages]
  | cons r rest =>
    cases rest <;> simp [mkAlt, h, denote, unionLanguages]

def expandRepeat (body : Reg) (lo : Nat) (hi : Option Nat) : Reg :=
  mkConcat (List.replicate lo body ++
    match hi with
    | none => [mkStar body]
    | some n => List.replicate (n - lo) (mkAlt [.eps, body]))

theorem expandRepeat_correct (body : Reg) (lo : Nat) (hi : Option Nat) :
    (expandRepeat body lo hi).denote =
      (body.denote ^ lo) * (match hi with
      | none => KStar.kstar body.denote
      | some n => (1 + body.denote) ^ (n - lo)) := by
  unfold expandRepeat
  rw [mkConcat_correct, List.map_append, concat_append,
    List.map_replicate, concat_replicate]
  cases hi <;>
    simp [concatLanguages, unionLanguages, mkStar_correct, mkAlt_correct, denote, concat_replicate]

def fromExpr : Expr → Reg
  | .empty _ | .anchorStart _ | .anchorEnd _ => .eps
  | .literal ch _ => mkAtom [⟨ch.val, ch.val⟩]
  | .charSet set _ => mkAtom set.val
  | .concat parts _ => mkConcat (parts.map fromExpr)
  | .alt branches _ => mkAlt (branches.map fromExpr)
  | .repeat body lo hi _ => expandRepeat (fromExpr body) lo hi

private theorem literal_correct (ch : Scalar) (s : Span) :
    (fromExpr (.literal ch s)).denote = (Expr.literal ch s).denote := by
  rw [fromExpr, mkAtom_correct]
  ext w
  simp only [denote, Expr.denote, label, List.any_cons, List.any_nil, Bool.or_false]
  change (∃ c, Interval.contains _ c = true ∧ w = [c]) ↔ w = [ch]
  have exactChar (c : Scalar) : (⟨ch.val, ch.val⟩ : Interval).contains c = true ↔
      c = ch := by
    simp only [Interval.contains, decide_eq_true_eq]
    constructor
    · intro h
      exact Subtype.ext (Nat.le_antisymm h.2 h.1)
    · rintro rfl
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  simp [exactChar]

theorem fromExpr_correct (r : Expr) : (fromExpr r).denote = r.denote := by
  induction r using Expr.rec
      (motive_2 := fun rs => rs.map (fun r => (fromExpr r).denote) = rs.map Expr.denote) with
  | empty _ | anchorStart _ | anchorEnd _ => simp only [fromExpr, denote, Expr.denote]
  | nil => rfl
  | literal ch s => exact literal_correct ch s
  | charSet set s =>
      simp only [fromExpr, mkAtom_correct, denote, Expr.denote, label]
      rfl
  | concat rs s ih =>
      simpa only [fromExpr, mkConcat_correct, Expr.denote, List.map_map, Function.comp_def]
        using congrArg concatLanguages ih
  | alt rs s ih =>
      simpa only [fromExpr, mkAlt_correct, Expr.denote, List.map_map, Function.comp_def]
        using congrArg unionLanguages ih
  | «repeat» body lo hi s ih =>
      cases hi <;> simp only [fromExpr, expandRepeat_correct, Expr.denote, ih]
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

/-- Immediate child positions allowed by each normalized constructor. -/
def ConcatItem : Reg → Prop
  | .null | .eps | .concat _ => False
  | _ => True

def AltItem : Reg → Prop
  | .null | .alt _ => False
  | _ => True

def StarItem : Reg → Prop
  | .null | .eps | .star _ => False
  | _ => True

inductive Normal : Reg → Prop
  | null : Normal .null
  | eps : Normal .eps
  | atom {ranges} : ranges ≠ [] → Normal (.atom ranges)
  | concat {parts} : 2 ≤ parts.length →
      (∀ r ∈ parts, Normal r) → (∀ r ∈ parts, ConcatItem r) → Normal (.concat parts)
  | alt {parts} : 2 ≤ parts.length → parts.Nodup →
      parts.Pairwise (fun a b => ordered a b = true) →
      (∀ r ∈ parts, Normal r) → (∀ r ∈ parts, AltItem r) → Normal (.alt parts)
  | star {r} : Normal r → StarItem r → Normal (.star r)

theorem mkAtom_normal (ranges : List Interval) : Normal (mkAtom ranges) := by
  cases ranges with
  | nil => exact .null
  | cons => exact .atom (List.cons_ne_nil _ _)

theorem mkStar_normal {r : Reg} (h : Normal r) : Normal (mkStar r) := by
  cases r with
  | null | eps => exact .eps
  | star => exact h
  | atom | concat | alt => exact .star h trivial

private theorem flattenConcat_normal (rs : List Reg) (h : ∀ r ∈ rs, Normal r) :
    ∀ ps, flattenConcat rs = some ps → ∀ r ∈ ps, Normal r ∧ ConcatItem r := by
  induction rs with
  | nil => simp [flattenConcat]
  | cons r rs ih =>
    have head := h r List.mem_cons_self
    have tail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    intro ps eq
    cases rest : flattenConcat rs with
    | none => cases r <;> simp [flattenConcat, rest] at eq
    | some ts =>
      have ht := tail ts rest
      cases r with
      | null => simp [flattenConcat] at eq
      | eps =>
          simp only [flattenConcat, rest, Option.some.injEq] at eq
          exact eq ▸ ht
      | concat rs =>
          simp only [flattenConcat, rest, Option.map_some, Option.some.injEq] at eq
          cases head with
          | concat _ hh hi =>
            subst ps
            intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact ⟨hh r hr, hi r hr⟩
            · exact ht r hr
      | atom | alt | star =>
          simp only [flattenConcat, rest, Option.map_some, Option.some.injEq] at eq
          subst ps
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨head, trivial⟩
          · exact ht r hr

theorem mkConcat_normal (rs : List Reg) (h : ∀ r ∈ rs, Normal r) :
    Normal (mkConcat rs) := by
  cases eq : flattenConcat rs with
  | none => simpa [mkConcat, eq] using Normal.null
  | some ps =>
    have hn := flattenConcat_normal rs h ps eq
    cases ps with
    | nil => simpa [mkConcat, eq] using Normal.eps
    | cons r tail =>
      cases tail with
      | nil => simpa [mkConcat, eq] using (hn r List.mem_cons_self).1
      | cons s tail =>
          simpa [mkConcat, eq] using Normal.concat (show 2 ≤ (r :: s :: tail).length by simp)
            (fun r hr => (hn r hr).1) (fun r hr => (hn r hr).2)

private theorem flattenAlt_normal (rs : List Reg) (h : ∀ r ∈ rs, Normal r) :
    ∀ r ∈ flattenAlt rs, Normal r ∧ AltItem r := by
  induction rs with
  | nil => simp [flattenAlt]
  | cons r rs ih =>
    have head := h r List.mem_cons_self
    have tail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    cases r with
    | null => simpa only [flattenAlt] using tail
    | alt qs =>
        cases head with
        | alt _ _ _ hh hi =>
            intro r hr
            simp only [flattenAlt, List.mem_append] at hr
            exact hr.elim (fun hr => ⟨hh r hr, hi r hr⟩) (tail r)
    | eps | atom | concat | star =>
        intro s hs
        simp only [flattenAlt, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact ⟨head, trivial⟩
        · exact tail s hs

theorem mkAlt_normal (rs : List Reg) (h : ∀ r ∈ rs, Normal r) :
    Normal (mkAlt rs) := by
  have hn : ∀ r ∈ canonicalAlt rs, Normal r ∧ AltItem r :=
    fun r hr => flattenAlt_normal rs h r ((canonicalAlt_mem r rs).mp hr)
  have nd := canonicalAlt_nodup rs
  have so := canonicalAlt_sorted rs
  cases eq : canonicalAlt rs with
  | nil => simpa [mkAlt, eq] using Normal.null
  | cons r tail =>
      simp only [eq] at hn nd so
      cases tail with
      | nil => simpa [mkAlt, eq] using (hn r List.mem_cons_self).1
      | cons s tail =>
          simpa [mkAlt, eq] using Normal.alt (show 2 ≤ (r :: s :: tail).length by simp) nd so
            (fun r hr => (hn r hr).1) (fun r hr => (hn r hr).2)

theorem expandRepeat_normal (body : Reg) (h : Normal body) (lo : Nat) (hi : Option Nat) :
    Normal (expandRepeat body lo hi) := by
  unfold expandRepeat
  apply mkConcat_normal
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · exact (List.eq_of_mem_replicate hr).symm ▸ h
  · cases hi with
    | none =>
        simp only [List.mem_singleton] at hr
        exact hr.symm ▸ mkStar_normal h
    | some n =>
        have optional : Normal (mkAlt [.eps, body]) := by
          apply mkAlt_normal
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact Normal.eps
          · exact (List.mem_singleton.mp ht).symm ▸ h
        exact (List.eq_of_mem_replicate hr).symm ▸ optional

theorem fromExpr_normal (r : Expr) : Normal (fromExpr r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => ∀ r ∈ rs.map fromExpr, Normal r) with
  | empty _ | anchorStart _ | anchorEnd _ => simp only [fromExpr]; exact .eps
  | literal c s | charSet c s => rw [fromExpr]; exact mkAtom_normal _
  | concat rs s ih => rw [fromExpr]; exact mkConcat_normal _ ih
  | alt rs s ih => rw [fromExpr]; exact mkAlt_normal _ ih
  | «repeat» body lo hi s ih => rw [fromExpr]; exact expandRepeat_normal _ ih lo hi
  | nil => rename_i s hs; cases hs
  | cons r rs ihr ihs =>
      rename_i s hs
      simp only [List.map_cons] at hs
      exact (List.mem_cons.mp hs).elim (fun eq => eq.symm ▸ ihr) (ihs s)

theorem admitted_repeat_slots {lo hi : Nat} (admitted : lo ≤ hi) :
    (List.replicate lo Reg.eps ++ List.replicate (hi - lo) Reg.eps).length = hi := by
  simp only [List.length_append, List.length_replicate]
  omega

end Reg

open Reg

/-- Source lowering uniformly preserves the word language, including the
public API's admitted finite and unbounded repetitions. Its output obeys
the residual constructor invariants and agrees with the binary core. -/
theorem from_expr_and_smart_constructors_correct (r : Expr) :
    Normal (fromExpr r) ∧ (fromExpr r).denote = r.denote ∧
      (fromExpr r).toBinary.denote label = r.denote :=
  ⟨fromExpr_normal r, fromExpr_correct r, (toBinary_correct _).trans (fromExpr_correct _)⟩

end RegexRel.RustResidualAlgebra
