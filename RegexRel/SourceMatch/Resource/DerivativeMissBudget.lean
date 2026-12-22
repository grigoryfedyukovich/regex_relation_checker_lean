module

public import RegexRel.SourceMatch.Resource.DerivativePathBudget
public import RegexRel.SourceMatch.Resource.DerivativeMissTrace

/-! Price the resolver paths and constructor cuts at surveyed misses. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.DerivativeMissBudget

open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski)
open RustPublicParsedMatch (sourceWord)
open MatchRelE2 (attempted idealKeys)
open MatchRelD2Steps (MemoKey)
open DerivativeMissTrace (misses)
open DerivativeOperands (Path Rates Sites controlBytes localBytes)
open DerivativePathBudget (dedup heapBytes stackBytes peak peak_bound peak_member callHeap callStack path_covered)
open ResidualLayout (inputBytes)
open Deep (words)

def priceOperands (calls : List DerivativeMissTrace.Miss) :=
  peak calls fun (key,c) => callHeap c (words key) key

def priceControls (r : Rates) (calls : List DerivativeMissTrace.Miss) :=
  peak calls fun (key,_) => callStack r (words key) key + r.constructorFrames + r.iteratorFrames

def operandBytes (hash : MemoKey → UInt64) (cap : Nat) (start : Reg) (input : String) :=
  priceOperands (misses hash cap start input)

def controlPeak (r : Rates) (hash : MemoKey → UInt64) (cap : Nat) (start : Reg) (input : String) :=
  priceControls r (misses hash cap start input)

theorem charged_path (r : Rates) {hash : MemoKey → UInt64} {cap : Nat} {start root current : Reg}
    {input : String} {c : Scalar} {slots depth adapters : Nat}
    (miss : (root,c) ∈ misses hash cap start input) (path : Path root current slots depth adapters) :
    inputBytes slots ≤ operandBytes hash cap start input ∧
    (∀ cut, Sites c current cut → inputBytes slots + localBytes cut ≤ operandBytes hash cap start input) ∧
    controlBytes r depth adapters + r.constructorFrames + r.iteratorFrames ≤
      controlPeak r hash cap start input := by
  obtain ⟨inputPaid,localPaid,stackPaid⟩ := path_covered r c path
  have heap := peak_member (price := fun (key,c) => callHeap c (words key) key) miss
  have stack := peak_member
      (price := fun (key,_) => callStack r (words key) key + r.constructorFrames + r.iteratorFrames) miss
  exact ⟨inputPaid.trans heap,fun cut site => (localPaid cut site).trans heap,
    (Nat.add_le_add_right (Nat.add_le_add_right stackPaid _) _).trans stack⟩

private theorem dedup_member [DecidableEq T] {xs : List T} {x : T} :
    x ∈ dedup xs ↔ x ∈ xs := by
  exact List.mem_eraseDups

theorem operands_le_prior (hash : MemoKey → UInt64) (cap : Nat) (start : Reg) (input : String) :
    operandBytes hash cap start input ≤ heapBytes start input := by
  apply peak_bound
  rintro ⟨key,c⟩ miss
  obtain ⟨keyIn,scalarIn⟩ := DerivativeMissTrace.domain miss
  have first : key ∈ dedup (idealKeys brzozowski start (sourceWord input)) :=
    dedup_member.mpr keyIn
  have second : c ∈ dedup (attempted brzozowski start (sourceWord input)) :=
    dedup_member.mpr scalarIn
  exact (peak_member (price := fun key => callHeap c (words key) key) first).trans
    (peak_member (price := fun c => peak (dedup (idealKeys brzozowski start (sourceWord input)))
      fun key => callHeap c (words key) key) second)

theorem controls_le_prior (r : Rates) (hash : MemoKey → UInt64) (cap : Nat) (start : Reg) (input : String) :
    controlPeak r hash cap start input ≤ stackBytes r start input := by
  apply peak_bound
  rintro ⟨key,c⟩ miss
  obtain ⟨keyIn,scalarIn⟩ := DerivativeMissTrace.domain miss
  have reached : key ∈ dedup (idealKeys brzozowski start (sourceWord input)) :=
    dedup_member.mpr keyIn
  have nonempty : (attempted brzozowski start (sourceWord input)).isEmpty = false := by
    cases eq : attempted brzozowski start (sourceWord input) with
    | nil => simp [eq] at scalarIn
    | cons => rfl
  simp only [stackBytes,nonempty,Bool.false_eq_true,ite_false]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (peak_member (price := fun key => callStack r (words key) key) reached) _) _

end RegexRel.SourceMatch.Resource.DerivativeMissBudget
