module

public import RegexRel.ENFA
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# A verified finite Thompson compiler

The compiler builds Boolean epsilon/letter edges over finite disjoint state
carriers.  Its correctness theorem covers the symbolic core in `Core.lean`.
This does not identify the disjoint carriers with Rust's mutable numeric state
allocation, or verify Rust's counted-repetition optimization.
-/

universe u v

namespace RegexRel

structure Fragment (α : Type u) where
  State : Type
  fintypeState : Fintype State
  decEqState : DecidableEq State
  entry : State
  exit : State
  edge : State → Option α → State → Bool

attribute [instance] Fragment.fintypeState Fragment.decEqState

namespace Fragment

variable {α : Type u}

def Path (F : Fragment α) := EPath (fun p a q => F.edge p a q = true)

def toENFA (F : Fragment α) : FinENFA α F.State where
  start := {F.entry}
  edge := F.edge
  accept q := decide (q = F.exit)

theorem accepts_iff_path (F : Fragment α) (word : List α) :
    F.toENFA.Accepts word ↔ F.Path F.entry word F.exit := by
  simp [FinENFA.Accepts, toENFA, FinENFA.Path, Path]

def Invariant (F : Fragment α) (I : F.State → Language α) : Prop :=
  ∀ p a q, F.edge p a q = true → ∀ word ∈ I q, a.toList ++ word ∈ I p

/-- The continuation invariant establishes soundness for all graph paths;
completeness constructs paths for all words in the intended language. -/
structure Correct (F : Fragment α) (L : Language α) : Prop where
  invariant : ∀ K : Language α, ∃ I : F.State → Language α,
    I F.entry = L * K ∧ I F.exit = K ∧ F.Invariant I
  complete : ∀ word ∈ L, F.Path F.entry word F.exit

theorem Correct.sound {F : Fragment α} {L : Language α} (h : F.Correct L)
    {word : List α} (hp : F.Path F.entry word F.exit) : word ∈ L := by
  obtain ⟨I, hi, he, hI⟩ := h.invariant 1
  have hempty : [] ∈ I F.exit := by rw [he]; exact Language.nil_mem_one
  have hw := EPath.sound I hI hp hempty
  simpa only [hi, mul_one, List.append_nil] using hw

theorem Correct.accepts_iff {F : Fragment α} {L : Language α} (h : F.Correct L)
    (word : List α) : F.toENFA.Accepts word ↔ word ∈ L := by
  rw [accepts_iff_path]
  exact ⟨h.sound, h.complete word⟩

def ofZero : Fragment α where
  State := Bool
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := false
  exit := true
  edge _ _ _ := false

def ofEps : Fragment α where
  State := Bool
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := false
  exit := true
  edge p a q := match p, a, q with
    | false, none, true => true
    | _, _, _ => false

def atomLanguage (P : α → Bool) : Language α :=
  {word | ∃ a, P a = true ∧ word = [a]}

def ofAtom (P : α → Bool) : Fragment α where
  State := Bool
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := false
  exit := true
  edge p a q := match p, a, q with
    | false, some a, true => P a
    | _, _, _ => false

theorem ofZero_correct : (ofZero : Fragment α).Correct 0 := by
  constructor
  · intro K
    refine ⟨fun (q : Bool) => if q then K else 0, by simp [ofZero], rfl, ?_⟩
    intro p a q he
    cases he
  · intro word hw
    exact False.elim (Language.notMem_zero word hw)

theorem ofEps_correct : (ofEps : Fragment α).Correct 1 := by
  constructor
  · intro K
    refine ⟨fun _ => K, by simp, rfl, ?_⟩
    intro p a q he word hw
    cases p <;> cases a <;> cases q <;> simp [ofEps] at he
    exact hw
  · intro word hw
    have hword := (Language.mem_one word).mp hw
    subst word
    exact EPath.single none rfl

theorem ofAtom_correct (P : α → Bool) : (ofAtom P).Correct (atomLanguage P) := by
  constructor
  · intro K
    refine ⟨fun (q : Bool) => if q then K else atomLanguage P * K, rfl, rfl, ?_⟩
    intro p a q he word hw
    cases p <;> cases a <;> cases q <;> simp [ofAtom] at he
    rename_i a
    exact Language.mem_mul.mpr ⟨[a], ⟨a, he, rfl⟩, word, hw, rfl⟩
  · rintro word ⟨a, ha, rfl⟩
    exact EPath.single (some a) ha

def concat (F G : Fragment α) : Fragment α where
  State := F.State ⊕ G.State
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := .inl F.entry
  exit := .inr G.exit
  edge p a q := match p, a, q with
    | .inl p, a, .inl q => F.edge p a q
    | .inr p, a, .inr q => G.edge p a q
    | .inl p, none, .inr q => decide (p = F.exit) && decide (q = G.entry)
    | _, _, _ => false

theorem concat_left_path (F G : Fragment α) {p q : F.State} {word : List α}
    (h : F.Path p word q) : (F.concat G).Path (.inl p) word (.inl q) := by
  apply EPath.map (edge := fun p a q => F.edge p a q = true) Sum.inl ?_ h
  intro p a q he
  cases a <;> exact he

theorem concat_right_path (F G : Fragment α) {p q : G.State} {word : List α}
    (h : G.Path p word q) : (F.concat G).Path (.inr p) word (.inr q) := by
  apply EPath.map (edge := fun p a q => G.edge p a q = true) Sum.inr ?_ h
  intro p a q he
  cases a <;> exact he

theorem concat_correct {F G : Fragment α} {L M : Language α}
    (hF : F.Correct L) (hG : G.Correct M) : (F.concat G).Correct (L * M) := by
  constructor
  · intro K
    obtain ⟨I, hi, he, hI⟩ := hF.invariant (M * K)
    obtain ⟨J, hj, hf, hJ⟩ := hG.invariant K
    refine ⟨Sum.elim I J, ?_, hf, ?_⟩
    · simpa only [concat, Sum.elim_inl, mul_assoc] using hi
    · intro p a q hedge word hw
      rcases p with p | p <;> rcases q with q | q
      · apply hI p a q ?_ word hw
        cases a <;> exact hedge
      · cases a with
        | some a => cases hedge
        | none =>
            have h : p = F.exit ∧ q = G.entry := by simpa [concat] using hedge
            obtain ⟨rfl, rfl⟩ := h
            change word ∈ I F.exit
            change word ∈ J G.entry at hw
            rwa [he, ← hj]
      · cases a <;> cases hedge
      · apply hJ p a q ?_ word hw
        cases a <;> exact hedge
  · intro word hw
    obtain ⟨left, hl, right, hr, rfl⟩ := Language.mem_mul.mp hw
    have hp := concat_left_path F G (hF.complete left hl)
    have hq := concat_right_path F G (hG.complete right hr)
    exact hp.append (EPath.step none (by simp [concat]) hq)

def alt (F G : Fragment α) : Fragment α where
  State := Bool ⊕ (F.State ⊕ G.State)
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := .inl false
  exit := .inl true
  edge p a q := match p, a, q with
    | .inl false, none, .inr (.inl q) => decide (q = F.entry)
    | .inl false, none, .inr (.inr q) => decide (q = G.entry)
    | .inr (.inl p), none, .inl true => decide (p = F.exit)
    | .inr (.inr p), none, .inl true => decide (p = G.exit)
    | .inr (.inl p), a, .inr (.inl q) => F.edge p a q
    | .inr (.inr p), a, .inr (.inr q) => G.edge p a q
    | _, _, _ => false

theorem alt_left_path (F G : Fragment α) {p q : F.State} {word : List α}
    (h : F.Path p word q) :
    (F.alt G).Path (.inr (.inl p)) word (.inr (.inl q)) := by
  apply EPath.map (edge := fun p a q => F.edge p a q = true)
    (fun p => Sum.inr (Sum.inl p)) ?_ h
  intro p a q he
  cases a <;> exact he

theorem alt_right_path (F G : Fragment α) {p q : G.State} {word : List α}
    (h : G.Path p word q) :
    (F.alt G).Path (.inr (.inr p)) word (.inr (.inr q)) := by
  apply EPath.map (edge := fun p a q => G.edge p a q = true)
    (fun p => Sum.inr (Sum.inr p)) ?_ h
  intro p a q he
  cases a <;> exact he

theorem alt_correct {F G : Fragment α} {L M : Language α}
    (hF : F.Correct L) (hG : G.Correct M) : (F.alt G).Correct (L + M) := by
  constructor
  · intro K
    obtain ⟨I, hi, he, hI⟩ := hF.invariant K
    obtain ⟨J, hj, hf, hJ⟩ := hG.invariant K
    refine ⟨Sum.elim (fun b => if b then K else (L + M) * K) (Sum.elim I J),
      rfl, rfl, ?_⟩
    intro p a q hedge word hw
    rcases p with p | (p | p) <;> rcases q with q | (q | q)
    · cases p <;> cases q <;> cases a <;> cases hedge
    · cases p <;> cases a <;> simp [alt] at hedge
      subst q
      change word ∈ I F.entry at hw
      change word ∈ (L + M) * K
      rw [add_mul, Language.mem_add]
      exact Or.inl (hi ▸ hw)
    · cases p <;> cases a <;> simp [alt] at hedge
      subst q
      change word ∈ J G.entry at hw
      change word ∈ (L + M) * K
      rw [add_mul, Language.mem_add]
      exact Or.inr (hj ▸ hw)
    · cases q <;> cases a <;> simp [alt] at hedge
      subst p
      change word ∈ I F.exit
      rwa [he]
    · apply hI p a q ?_ word hw
      cases a <;> exact hedge
    · cases a <;> cases hedge
    · cases q <;> cases a <;> simp [alt] at hedge
      subst p
      change word ∈ J G.exit
      rwa [hf]
    · cases a <;> cases hedge
    · apply hJ p a q ?_ word hw
      cases a <;> exact hedge
  · intro word hw
    rcases (Language.mem_add L M word).mp hw with hw | hw
    · have hp := alt_left_path F G (hF.complete word hw)
      have hq : (F.alt G).Path (.inr (.inl F.exit)) [] (.inl true) :=
        EPath.single none (by simp [alt])
      simpa only [Path, alt, Option.toList_none, List.nil_append, List.append_nil] using
        EPath.step none (by simp [alt]) (hp.append hq)
    · have hp := alt_right_path F G (hG.complete word hw)
      have hq : (F.alt G).Path (.inr (.inr G.exit)) [] (.inl true) :=
        EPath.single none (by simp [alt])
      simpa only [Path, alt, Option.toList_none, List.nil_append, List.append_nil] using
        EPath.step none (by simp [alt]) (hp.append hq)

def star (F : Fragment α) : Fragment α where
  State := Bool ⊕ F.State
  fintypeState := inferInstance
  decEqState := inferInstance
  entry := .inl false
  exit := .inl true
  edge p a q := match p, a, q with
    | .inl false, none, .inl true => true
    | .inl false, none, .inr q => decide (q = F.entry)
    | .inr p, none, .inl true => decide (p = F.exit)
    | .inr p, none, .inr q =>
        F.edge p none q || (decide (p = F.exit) && decide (q = F.entry))
    | .inr p, some a, .inr q => F.edge p (some a) q
    | _, _, _ => false

theorem star_path (F : Fragment α) {p q : F.State} {word : List α}
    (h : F.Path p word q) : F.star.Path (.inr p) word (.inr q) := by
  apply EPath.map (edge := fun p a q => F.edge p a q = true) Sum.inr ?_ h
  intro p a q he
  cases a <;> simp [star, he]

private theorem kont_le_star (L K : Language α) : K ≤ KStar.kstar L * K := by
  simpa only [one_mul] using
    mul_le_mul' (one_le_kstar : (1 : Language α) ≤ KStar.kstar L)
      (le_refl K)

private theorem loop_le_star (L K : Language α) :
    L * (KStar.kstar L * K) ≤ KStar.kstar L * K := by
  rw [← mul_assoc]
  exact mul_le_mul' mul_kstar_le_kstar (le_refl K)

theorem star_correct {F : Fragment α} {L : Language α}
    (hF : F.Correct L) : F.star.Correct (KStar.kstar L) := by
  constructor
  · intro K
    obtain ⟨I, hi, he, hI⟩ := hF.invariant (KStar.kstar L * K)
    refine ⟨Sum.elim (fun b => if b then K else KStar.kstar L * K) I,
      rfl, rfl, ?_⟩
    intro p a q hedge word hw
    rcases p with p | p <;> rcases q with q | q
    · cases p <;> cases q <;> cases a <;> simp [star] at hedge
      exact kont_le_star L K hw
    · cases p <;> cases a <;> simp [star] at hedge
      subst q
      change word ∈ I F.entry at hw
      rw [hi] at hw
      exact loop_le_star L K hw
    · cases q <;> cases a <;> simp [star] at hedge
      subst p
      change word ∈ I F.exit
      rw [he]
      exact kont_le_star L K hw
    · cases a with
      | some a => exact hI p (some a) q hedge word hw
      | none =>
          have h : F.edge p none q = true ∨ (p = F.exit ∧ q = F.entry) := by
            simpa [star] using hedge
          rcases h with h | ⟨rfl, rfl⟩
          · exact hI p none q h word hw
          · change word ∈ I F.entry at hw
            change word ∈ I F.exit
            rw [he]
            rw [hi] at hw
            exact loop_le_star L K hw
  · intro word hw
    obtain ⟨parts, rfl, hparts⟩ := Language.mem_kstar.mp hw
    have loop : ∀ parts : List (List α), (∀ word ∈ parts, word ∈ L) →
        ∀ p : F.star.State,
          F.star.edge p none (.inl true) = true →
          F.star.edge p none (.inr F.entry) = true →
          F.star.Path p parts.flatten (.inl true) := by
      intro parts
      induction parts with
      | nil =>
          intro hparts p hexit hentry
          exact EPath.single none hexit
      | cons word parts ih =>
          intro hparts p hexit hentry
          have hword := hF.complete word (hparts word (by simp))
          have htail := ih (fun w hw => hparts w (by simp [hw])) (.inr F.exit)
            (by simp [star]) (by simp [star])
          exact EPath.step none hentry ((star_path F hword).append htail)
    exact loop parts hparts (.inl false) (by simp [star]) (by simp [star])

end Fragment

namespace Thompson

variable {C : Type v} {α : Type u}

/-- Actual structural Thompson compilation to a finite Boolean graph. -/
def compile (test : C → α → Bool) : Regex C → Fragment α
  | .zero => Fragment.ofZero
  | .eps => Fragment.ofEps
  | .atom c => Fragment.ofAtom (test c)
  | .alt r s => (compile test r).alt (compile test s)
  | .concat r s => (compile test r).concat (compile test s)
  | .star r => (compile test r).star

/-- Universal soundness/completeness invariant for every compiled expression. -/
theorem compile_correct (test : C → α → Bool) (r : Regex C) :
    (compile test r).Correct (Regex.denote test r) := by
  induction r with
  | zero => exact Fragment.ofZero_correct
  | eps => exact Fragment.ofEps_correct
  | atom c => exact Fragment.ofAtom_correct (test c)
  | alt r s ihr ihs => exact Fragment.alt_correct ihr ihs
  | concat r s ihr ihs => exact Fragment.concat_correct ihr ihs
  | star r ihr => exact Fragment.star_correct ihr

theorem accepts_iff (test : C → α → Bool) (r : Regex C) (word : List α) :
    (compile test r).toENFA.Accepts word ↔ word ∈ Regex.denote test r :=
  (compile_correct test r).accepts_iff word

/-- The compiler connects to mathlib's epsilon automata, not only to a bespoke
path relation. -/
theorem mathlib_language (test : C → α → Bool) (r : Regex C) :
    (compile test r).toENFA.toMathlib.accepts = Regex.denote test r := by
  apply Language.ext
  intro word
  exact ((compile test r).toENFA.accepts_iff_mathlib word).symm.trans
    (accepts_iff test r word)

theorem eliminated_language (test : C → α → Bool) (r : Regex C) :
    (compile test r).toENFA.toMathlib.toNFA.accepts = Regex.denote test r := by
  rw [εNFA.toNFA_correct]
  exact mathlib_language test r

end Thompson
end RegexRel
