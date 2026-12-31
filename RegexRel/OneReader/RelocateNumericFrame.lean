import RegexRel.OneReader.RelocateLeafFrame
import RegexRel.OneReader.RelocateBorrow
import RegexRel.OneReader.BraceEntry

/-! Decimal's copied owner is in slot 40. Braced quantifiers use slot 180
and have more named locals. Both private frames keep the configuration in
slot 181, paired to the actual caller borrow. -/
namespace RegexRel.OneReader.Relocate
open ClosedStack ValueMemory
open ClosedRegistry.ParseFit (push_sub)
open ClassParser (ownerValue configSlot)
open ParserGroup (Owner)
set_option maxRecDepth 28000
set_option maxHeartbeats 7000000

def NumericLocal (count r : Nat) : Prop := r < count ∨ r = 200

def numericMap (count oldRoot k c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat) : Map where
  cell r q p := (NumericLocal count r ∧ q = r ∧ p = []) ∨
    (r = oldRoot ∧ q = c+k ∧ p = at_) ∨ (r = configSlot ∧ q = d+k ∧ p = way)

variable {count oldRoot k c d : Nat} {at_ way : List Nat}

theorem numericMap_local {r : Nat} (named : NumericLocal count r) :
    numericMap count oldRoot k c at_ d way r r [] := Or.inl ⟨named,rfl,rfl⟩

theorem numericMap_owner : numericMap count oldRoot k c at_ d way oldRoot (c+k) at_ :=
  Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

theorem numericMap_config : numericMap count oldRoot k c at_ d way configSlot (d+k) way :=
  Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)

theorem numeric_local_lt (room : 200 < k) (size : count ≤ oldRoot) (old : oldRoot < configSlot)
    {r : Nat} (named : NumericLocal count r) : r < k := by
  unfold NumericLocal ClassParser.configSlot at *
  omega

theorem numericMap_fit (room : 200 < k) (size : count ≤ oldRoot) (old : oldRoot < configSlot)
    (apart : c ≠ d) : (numericMap count oldRoot k c at_ d way).Fit := by
  constructor
  · intro a q q' p p' left right
    rcases left with ⟨loc,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases right with ⟨other,rfl,rfl⟩ | ⟨same,rfl,rfl⟩ | ⟨same,rfl,rfl⟩ <;>
      first | exact ⟨rfl,rfl⟩ | exfalso; simp only [NumericLocal,ClassParser.configSlot] at *; omega
  · intro r u q p b left right
    rcases left with ⟨loc,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases right with ⟨other,exact_,_⟩ | ⟨rfl,exact_,_⟩ | ⟨rfl,exact_,_⟩ <;>
      first | exact exact_ | rfl | exfalso; simp only [NumericLocal,ClassParser.configSlot] at *; omega

theorem numericMap_caller (room : 200 < k) (size : count ≤ oldRoot) (old : oldRoot < configSlot)
    {r q : Nat} {p : List Nat} (pair : numericMap count oldRoot k c at_ d way r (q+k) p) :
    q = c ∨ q = d := by
  rcases pair with ⟨named,eq,_⟩ | ⟨_,eq,_⟩ | ⟨_,eq,_⟩
  · have := numeric_local_lt room size old named
    omega
  · exact Or.inl (Nat.add_right_cancel eq)
  · exact Or.inr (Nat.add_right_cancel eq)

theorem numeric_enter {S s : Store} {cfg : Val} {input : String} {pos : Nat}
    (room : 200 < k) (size : count ≤ oldRoot) (old : oldRoot < configSlot) (flat : solid cfg = true)
    (borrow : Borrow cfg S c d way) (held : sub (S c) at_ = some (Owner input pos (.ref d way)))
    (oldOwner : s oldRoot = ownerValue input pos) (oldCfg : s configSlot = cfg)
    (locals : ∀ r, NumericLocal count r → s r = leafOperand [.ref oldRoot []] r) :
    Rel (numericMap count oldRoot k c at_ d way) s (enter k [.ref c at_] S) := by
  rintro r q p (⟨named,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
  · refine ⟨_,rfl,?_⟩
    have small := numeric_local_lt room size old named
    have value : enter k [.ref c at_] S q = push k (leafOperand [.ref c at_] q) := by
      simp only [enter,small,↓reduceIte,leafOperand]
      split <;> rfl
    rw [value,locals q named]
    rcases q with _ | _ | q
    · exact .released
    · simpa [leafOperand,push,changeRoots,up] using
        (Same.ref [] (numericMap_owner (count := count) (oldRoot := oldRoot) (k := k)))
    · simp [leafOperand,push,changeRoots]
      exact .released
  · refine ⟨Owner input pos (.ref (d+k) way),?_,?_⟩
    · rw [enter_tail,push_sub,held,Option.map_some,owner_eq,push_owner pos rfl (charList_solid input)]
      rfl
    · rw [oldOwner]
      exact paired_owner numericMap_config input pos
  · refine ⟨cfg,?_,?_⟩
    · rw [enter_tail,push_sub,borrow.2,Option.map_some]
      simp [push,solid_roots _ flat]
    · rw [oldCfg]
      exact same_solid _ flat

theorem number_code_fixed {ρ : Map} (stay : ∀ r, NumericLocal 40 r → ρ r r []) :
    ∀ c ∈ Decimal.numberCode, Code.Fixed ρ c := by
  have named : ∀ r, r < 40 → ρ r r [] := fun r ok => stay r (Or.inl ok)
  simp only [Decimal.numberCode,Code.Fixed,List.forall_mem_cons,List.forall_mem_nil]
  simp [Loc.Fixed,Arg.Fixed,Rhs.Fixed,End.Fixed,stepFixed,castFixed,named]

theorem brace_code_fixed {ρ : Map} (stay : ∀ r, NumericLocal 131 r → ρ r r []) :
    ∀ c ∈ Brace.braceCode, Code.Fixed ρ c := by
  have named : ∀ r, r < 131 → ρ r r [] := fun r ok => stay r (Or.inl ok)
  simp only [Brace.braceCode,Code.Fixed,List.forall_mem_cons,List.forall_mem_nil]
  simp [Loc.Fixed,Arg.Fixed,Rhs.Fixed,End.Fixed,stepFixed,castFixed,named,stay 200 (Or.inr rfl)]

end RegexRel.OneReader.Relocate
