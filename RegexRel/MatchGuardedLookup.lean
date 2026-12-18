module

public import RegexRel.MatchPartitionCut
public import RegexRel.RustNfaStep

@[expose] public section
namespace RegexRel.MatchGuardedLookup

open RustIntervals MatchPartitionCut RustAstAdapter

/-- Ordered captures of the field names, operators and literals in the pinned lookup. -/
def captured : List String := ["start", "<=", ">", "0", "&&", "1", "end", ">="]

/-- A failed subscript or unsupported control shape remains observable as none. -/
def eval (ops : List String) (xs : List Interval) (v : Nat) : Option Bool :=
  match ops with
  | ["start", "<=", ">", "0", "&&", "1", "end", cmp] =>
    let k := insertion xs v
    if k > 0 then do
      let last ← xs[k - 1]?
      if cmp = ">=" then some (decide (last.hi ≥ v))
      else if cmp = ">" then some (decide (last.hi > v)) else none
    else some false
  | _ => none

theorem eval_checked (label : CheckedSet) (v : Nat) :
    eval captured label.val v = some (containsRaw label.val v) := by
  obtain ⟨xs, hw, hs⟩ := label
  change eval captured xs v = some (containsRaw xs v)
  rw [← containsByIndex_eq]
  simp only [eval, captured, exact_cut xs v hw hs]
  by_cases h : 0 < partitionPoint xs v
  · have b : partitionPoint xs v - 1 < xs.length := by
      have := partitionPoint_le xs v
      omega
    simp [h, containsByIndex, Nat.ne_of_gt h, List.getElem?_eq_getElem b, ge_iff_le]
  · simp [containsByIndex, show partitionPoint xs v = 0 by omega]

theorem exact_membership (label : CheckedSet) (c : Scalar) :
    eval captured label.val c.val = some true ↔
      ∃ i ∈ label.val, i.lo ≤ c.val ∧ c.val ≤ i.hi := by
  rw [eval_checked, Option.some.injEq]
  exact containsRaw_iff _ _ label.property.1 label.property.2

theorem transition_test (edge : RustNfaArena.Transition) (c : Scalar) :
    eval captured edge.label.val c.val = some (RustNfaStep.labelMatches c edge) :=
  eval_checked edge.label c.val

theorem strict_endpoint_mutation :
    eval captured [⟨97,97⟩] 97 = some true ∧
    eval ["start","<=",">","0","&&","1","end",">"] [⟨97,97⟩] 97 = some false := by
  decide +kernel

end RegexRel.MatchGuardedLookup
