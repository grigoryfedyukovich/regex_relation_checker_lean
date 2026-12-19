module

public import RegexRel.MatchRelD3MirPartialRecursiveMemo

@[expose] public section
namespace RegexRel.MatchRelD3MirRecursiveControls

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg NormalForm Plan)

def firstAtom : NormalReg := ⟨.atom [⟨97, 97⟩], .atom (by simp)⟩
def suffixAtom : NormalReg := ⟨.atom [⟨98, 98⟩], .atom (by simp)⟩

def nullableHead : NormalReg :=
  ⟨.star firstAtom.val, .star firstAtom.property (by trivial)⟩

def sourceKey : NormalReg :=
  ⟨.concat [nullableHead.val, suffixAtom.val], .concat (by decide)
    (by
      intro key member
      rcases List.mem_cons.mp member with rfl | member
      · exact nullableHead.property
      · exact (List.mem_singleton.mp member).symm ▸ suffixAtom.property)
    (by
      intro key member
      rcases List.mem_cons.mp member with rfl | member
      · trivial
      · have same := List.mem_singleton.mp member
        subst key
        trivial)⟩

/-- The captured form calls the full recursive partial interpreter. Its
    raw suffix leaf and visit order survive in the returned memo. A form
    revisit does not write any additional row. -/
theorem partial_nullable_suffix :
    let hash : MatchRelD3MemoWalk.TermKey → UInt64 := fun _ => 0
    let scalar := RustDebugChar.ofChar 'b'
    let form : NormalForm := ⟨[sourceKey.val],
      fun _term h => (List.mem_singleton.mp h).symm ▸ sourceKey.property⟩
    let ops := MatchRelD3MirPartial.recursiveRawMemo hash
    let outcome := ops.resolve [] form scalar
    let revisit := ops.resolve outcome.2 form scalar
    let isEpsilonLeaf := fun value : Option Plan =>
      match value with
      | some (.leaf term) => decide (term.val = .eps)
      | _ => false
    outcome.2.map (fun row => row.key.1.val) =
        [sourceKey.val, suffixAtom.val, nullableHead.val, firstAtom.val] ∧
      isEpsilonLeaf (RustResidualCache.lookup hash (suffixAtom, scalar) outcome.2) = true ∧
      revisit.2.map (fun row => row.key.1.val) = outcome.2.map (fun row => row.key.1.val) := by
  decide +kernel

end RegexRel.MatchRelD3MirRecursiveControls
