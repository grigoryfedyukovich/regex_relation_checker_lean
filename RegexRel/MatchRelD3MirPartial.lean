module

public import RegexRel.MatchRelD3MirFormRefinement
public import RegexRel.MatchRelD1Hash

@[expose] public section
namespace RegexRel.MatchRelD3MirPartial

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustLinearForm (rawPartial peels rawPartial_pack)
open RustDerivativeCarrier (Clean pack clean_cons mkConcat_clean thenReg)
open RustAntimirovSearch (Plan NormalReg termSet termSet_append termSet_then termSet_flatMap
  norm_concat_children norm_alt_children norm_star_body)
open MatchRelD3MemoWalk (TermKey FormMemo)

def meaning (key : TermKey) : Finset Reg := termSet (rawPartial key.2 key.1.val)

def Valid (hash : TermKey → UInt64) (memo : FormMemo) : Prop :=
  ∀ row ∈ memo, row.bucket = hash row.key ∧ row.value.terms = meaning row.key

structure RecursiveCalls (Memo : Type) where
  Valid : Memo → Prop
  call : Memo → NormalReg → Scalar → Plan × Memo
  exact : ∀ memo key scalar, Valid memo →
    (call memo key scalar).1.terms = meaning (key, scalar) ∧ Valid (call memo key scalar).2

structure Control where
  cacheHit : Bool
  atomMatchesWhen : Bool
  deriving DecidableEq

def pinnedControl : Control := ⟨true, true⟩

def collect {Memo : Type} (calls : RecursiveCalls Memo) (scalar : Scalar) :
    (keys : List Reg) → (∀ key ∈ keys, key.Normal) → Memo → List Plan × Memo
  | [], _, memo => ([], memo)
  | head :: rest, good, memo =>
    let first := calls.call memo ⟨head, good head List.mem_cons_self⟩ scalar
    let next := collect calls scalar rest (fun r mem => good r (List.mem_cons_of_mem _ mem)) first.2
    (first.1 :: next.1, next.2)

/-- The source frame explicitly builds each raw-form operation and does
    not flatten it. The owned values are interpreted by their plan trees. -/
def Control.computeMiss {Memo : Type} (control : Control) (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) : Plan × Memo :=
  match h : key.val with
  | .null | .eps => (.empty, memo)
  | .atom ranges =>
    (if Reg.label ranges scalar = control.atomMatchesWhen then .leaf ⟨.eps, .eps⟩ else .empty, memo)
  | .concat [] => (.empty, memo)
  | .concat (head :: rest) =>
    let children := norm_concat_children (head :: rest) (h ▸ key.property)
    let tail : NormalReg := ⟨Reg.mkConcat rest,
      Reg.mkConcat_normal rest (fun r present => children r (List.mem_cons_of_mem _ present))⟩
    let first := calls.call memo ⟨head, children head List.mem_cons_self⟩ scalar
    let branch := Plan.thenAll first.1 tail
    if nullable head then
      let next := calls.call first.2 tail scalar
      (.union branch next.1, next.2)
    else (branch, first.2)
  | .alt parts =>
    let result := collect calls scalar parts (norm_alt_children _ (h ▸ key.property)) memo
    (.many result.1, result.2)
  | .star inner =>
    let normal : (Reg.star inner).Normal := h ▸ key.property
    let result := calls.call memo ⟨inner, norm_star_body _ normal⟩ scalar
    (.thenAll result.1 ⟨.star inner, normal⟩, result.2)

def Control.run (control : Control) (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) : Plan × FormMemo :=
  let memoKey : TermKey := (key, scalar)
  let evaluated := fun _ : Unit =>
    let result := control.computeMiss calls memo key scalar
    (result.1, ⟨hash memoKey, memoKey, result.1⟩ :: result.2)
  match RustResidualCache.lookup hash memoKey memo with
  | some plan => if control.cacheHit then (plan, memo) else evaluated ()
  | none => evaluated ()

theorem split_partial (scalar : Scalar) (head : Reg) (rest : List Reg)
    (normal : (Reg.concat (head :: rest)).Normal) :
    rawPartial scalar (.concat (head :: rest)) =
      (rawPartial scalar head).map (thenReg · (Reg.mkConcat rest)) ++
        if nullable head then rawPartial scalar (Reg.mkConcat rest) else [] := by
  have clean : Clean (head :: rest) := by
    cases normal with
    | concat _ all allowed => exact fun key member => ⟨all key member, allowed key member⟩
  have size : 2 ≤ (head :: rest).length := by cases normal with | concat size _ _ => exact size
  have cleanTail := (clean_cons clean).2
  cases rest with
  | nil => simp at size
  | cons next rest =>
    have whole := rawPartial_pack scalar (head :: next :: rest) clean
    change rawPartial scalar (.concat (head :: next :: rest)) = _ at whole
    rw [whole, peels, mkConcat_clean (next :: rest) cleanTail, rawPartial_pack scalar (next :: rest) cleanTail]

theorem collect_exact {Memo : Type} (calls : RecursiveCalls Memo) (scalar : Scalar) (keys : List Reg)
    (normal : ∀ key ∈ keys, key.Normal) (memo : Memo) (valid : calls.Valid memo) :
    (collect calls scalar keys normal memo).1.map Plan.terms =
      keys.map (fun r => termSet (rawPartial scalar r)) ∧
      calls.Valid (collect calls scalar keys normal memo).2 := by
  induction keys generalizing memo with
  | nil => exact ⟨rfl, valid⟩
  | cons head rest ih =>
    have first := calls.exact memo ⟨head, normal head List.mem_cons_self⟩ scalar valid
    have next := ih (fun r member => normal r (List.mem_cons_of_mem _ member)) _ first.2
    exact ⟨congrArg₂ List.cons first.1 next.1, next.2⟩

theorem miss_exact {Memo : Type} (calls : RecursiveCalls Memo) (memo : Memo)
    (key : NormalReg) (scalar : Scalar) (valid : calls.Valid memo) :
    let result := pinnedControl.computeMiss calls memo key scalar
    result.1.terms = meaning (key, scalar) ∧ calls.Valid result.2 := by
  obtain ⟨r, normal⟩ := key
  cases r with
  | null | eps =>
    exact ⟨by simp [Control.computeMiss, Plan.terms, meaning, rawPartial, termSet], valid⟩
  | atom ranges =>
    cases hit : Reg.label ranges scalar <;> exact
      ⟨by simp [Control.computeMiss, pinnedControl, Plan.terms, meaning, rawPartial, termSet, hit], valid⟩
  | alt parts =>
    have result := collect_exact calls scalar parts (norm_alt_children _ normal) memo valid
    refine ⟨?_, result.2⟩
    simp only [Control.computeMiss, Plan.terms, meaning, rawPartial, termSet_flatMap,
      Function.comp_def, result.1]
  | star inner =>
    have first := calls.exact memo ⟨inner, norm_star_body _ normal⟩ scalar valid
    exact ⟨by simpa only [Control.computeMiss, Plan.terms, meaning, rawPartial, termSet_then] using
      congrArg (fun set => RustPartialDag.attachTail set (.star inner)) first.1, first.2⟩
  | concat parts =>
    cases parts with
    | nil => exact ⟨by simp [Control.computeMiss, Plan.terms, meaning, rawPartial,
        RustLinearForm.concatPartial, termSet], valid⟩
    | cons head rest =>
      let children := norm_concat_children _ normal
      let first := calls.call memo ⟨head, children head List.mem_cons_self⟩ scalar
      let tail : NormalReg := ⟨Reg.mkConcat rest,
        Reg.mkConcat_normal rest (fun r present => children r (List.mem_cons_of_mem _ present))⟩
      have headExact := calls.exact memo ⟨head, children head List.mem_cons_self⟩ scalar valid
      by_cases advance : nullable head
      · have tailExact := calls.exact first.2 tail scalar headExact.2
        refine ⟨?_, ?_⟩
        · change (pinnedControl.computeMiss calls memo ⟨.concat (head :: rest), normal⟩ scalar).1.terms =
            termSet (rawPartial scalar (.concat (head :: rest)))
          simp [Control.computeMiss, advance, Plan.terms, split_partial scalar head rest normal,
            termSet_append, termSet_then, show first.1.terms = termSet (rawPartial scalar head) from headExact.1,
            show (calls.call first.2 tail scalar).1.terms =
              termSet (rawPartial scalar (Reg.mkConcat rest)) from tailExact.1, first, tail]
        · simpa [Control.computeMiss, advance, first, tail, children] using tailExact.2
      · refine ⟨?_, ?_⟩
        · change (pinnedControl.computeMiss calls memo ⟨.concat (head :: rest), normal⟩ scalar).1.terms =
            termSet (rawPartial scalar (.concat (head :: rest)))
          simp [Control.computeMiss, advance, Plan.terms, split_partial scalar head rest normal, termSet_then,
            show (calls.call memo ⟨head, children head List.mem_cons_self⟩ scalar).1.terms =
              termSet (rawPartial scalar head) from headExact.1]
        · simpa [Control.computeMiss, advance] using headExact.2

theorem memo_exact (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (representation : ∀ memo, calls.Valid memo ↔ Valid hash memo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) (good : calls.Valid memo) :
    let out := pinnedControl.run hash calls memo key scalar
    out.1.terms = meaning (key, scalar) ∧ Valid hash out.2 := by
  cases hit : RustResidualCache.lookup hash (key, scalar) memo with
  | some plan =>
    obtain ⟨row, member, _, equalKey, equalValue⟩ :=
      MatchRelD1Hash.hit_witness hash (key, scalar) memo plan hit
    have correct := ((representation memo).mp good row member).2
    rw [equalKey, equalValue] at correct
    simpa [Control.run, pinnedControl, hit] using And.intro correct ((representation memo).mp good)
  | none =>
    have miss := miss_exact calls memo key scalar good
    refine ⟨by simpa [Control.run, hit] using miss.1, ?_⟩
    simp only [Control.run, hit]
    intro row member
    rcases List.mem_cons.mp member with rfl | existing
    · exact ⟨rfl, miss.1⟩
    · exact (representation _).mp miss.2 row existing

end RegexRel.MatchRelD3MirPartial
