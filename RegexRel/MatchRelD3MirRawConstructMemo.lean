module

public import RegexRel.MatchRelD3MirRawConstructRefine
public import RegexRel.MatchRelD3MirPartialConstruct
public import RegexRel.MatchRelD2MirRegLeavesRefinement

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

open RustAntimirovSearch (Plan NormalReg norm_concat_children norm_alt_children norm_star_body)
open RustResidualAlgebra (Reg)
open MatchRelD3MirPartial (Control RecursiveCalls collect Valid meaning pinnedControl
  normalizedSuffix computeMissWithConcat)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD2MirRegLeaves (capturedNullable captured_nullable_exact)

def computeRaw {Memo : Type} (control : Control) (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) : Plan × Memo :=
  match h : key.val with
  | .null | .eps => (empty,memo)
  | .atom ranges =>
    (if Reg.label ranges scalar = control.atomMatchesWhen
      then singleton capturedRaw ⟨.eps,.eps⟩ else empty,memo)
  | .concat [] => (empty,memo)
  | .concat (head :: rest) =>
    let children := norm_concat_children (head :: rest) (h ▸ key.property)
    let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
    let first := calls.call memo ⟨head,children head List.mem_cons_self⟩ scalar
    let branch := thenAll capturedRaw first.1 tail
    if capturedNullable head then
      let next := calls.call first.2 tail scalar
      (union capturedRaw branch next.1,next.2)
    else (branch,first.2)
  | .alt parts =>
    let result := collect calls scalar parts (norm_alt_children _ (h ▸ key.property)) memo
    (many capturedRaw result.1,result.2)
  | .star inner =>
    let normal : (Reg.star inner).Normal := h ▸ key.property
    let result := calls.call memo ⟨inner,norm_star_body _ normal⟩ scalar
    (thenAll capturedRaw result.1 ⟨.star inner,normal⟩,result.2)

theorem decoded_raw_miss {Memo : Type} (control : Control) (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) :
    let decoded := computeRaw control calls memo key scalar
    let reference := computeMissWithConcat control calls memo key scalar
    decoded.1.terms = reference.1.terms ∧ decoded.2 = reference.2 := by
  obtain ⟨r,normal⟩ := key
  cases r with
  | null | eps => exact ⟨rfl,rfl⟩
  | atom ranges =>
    by_cases agrees : Reg.label ranges scalar = control.atomMatchesWhen
    · simpa only [computeRaw,computeMissWithConcat,Control.computeMiss,agrees,ite_true] using
        And.intro (captured_singleton_terms ⟨.eps,.eps⟩) (rfl : memo = memo)
    · simp only [computeRaw,computeMissWithConcat,Control.computeMiss,agrees,ite_false,empty,and_self]
  | alt parts =>
    simp only [computeRaw,computeMissWithConcat,Control.computeMiss,captured_many_terms,and_self]
  | star inner =>
    simp only [computeRaw,computeMissWithConcat,Control.computeMiss,captured_then_all_terms,and_self]
  | concat parts =>
    cases parts with
    | nil => exact ⟨rfl,rfl⟩
    | cons head rest =>
      simp only [computeRaw,computeMissWithConcat,captured_nullable_exact]
      by_cases nullable : RustResidualFrontier.nullable head = true
      · simp only [nullable,ite_true,captured_union_terms,captured_then_all_terms,Plan.terms,and_self]
      · simp only [nullable,Bool.false_eq_true,ite_false,captured_then_all_terms,and_self]

theorem raw_miss_exact {Memo : Type} (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) (valid : calls.Valid memo) :
    let out := computeRaw pinnedControl calls memo key scalar
    out.1.terms = meaning (key,scalar) ∧ calls.Valid out.2 := by
  have same := decoded_raw_miss pinnedControl calls memo key scalar
  have exactReference := MatchRelD3MirPartial.miss_exact calls memo key scalar valid
  rw [MatchRelD3MirPartial.miss_with_concat_exact] at same
  exact ⟨same.1.trans exactReference.1,same.2.symm ▸ exactReference.2⟩

def runRaw (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) : Plan × FormMemo :=
  match RustResidualCache.lookup hash (key,scalar) memo with
  | some plan => (plan,memo)
  | none =>
    let result := computeRaw pinnedControl calls memo key scalar
    (result.1,⟨hash (key,scalar),(key,scalar),result.1⟩ :: result.2)

theorem run_raw_exact (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (agrees : ∀ memo, calls.Valid memo ↔ Valid hash memo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) (good : calls.Valid memo) :
    let out := runRaw hash calls memo key scalar
    out.1.terms = meaning (key,scalar) ∧ Valid hash out.2 := by
  cases hit : RustResidualCache.lookup hash (key,scalar) memo with
  | some plan =>
    obtain ⟨row,member,_,equalKey,equalValue⟩ :=
      MatchRelD1Hash.hit_witness hash (key,scalar) memo plan hit
    have correct := ((agrees memo).mp good row member).2
    rw [equalKey,equalValue] at correct
    simpa only [runRaw,hit] using And.intro correct ((agrees memo).mp good)
  | none =>
    have result := raw_miss_exact calls memo key scalar good
    refine ⟨by simpa only [runRaw,hit] using result.1,?_⟩
    simp only [runRaw,hit]
    intro row member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl,result.1⟩
    · exact (agrees _).mp result.2 row rest

open MatchRelD3MirPartial (KeyResolver belowCalls)

def rawResolver (hash : TermKey → UInt64) (key : NormalReg) : KeyResolver hash key :=
  let children := belowCalls hash key (fun child _ => rawResolver hash child)
  { call := fun memo scalar => runRaw hash children memo key scalar
    exact := fun memo scalar valid => run_raw_exact hash children (fun _ => Iff.rfl) memo key scalar valid }
termination_by sizeOf key.val

def rawRecursiveCalls (hash : TermKey → UInt64) : RecursiveCalls FormMemo where
  Valid := Valid hash
  call := fun memo key scalar => (rawResolver hash key).call memo scalar
  exact := fun memo key scalar valid => (rawResolver hash key).exact memo scalar valid

end RegexRel.MatchRelD3MirRawConstruct
