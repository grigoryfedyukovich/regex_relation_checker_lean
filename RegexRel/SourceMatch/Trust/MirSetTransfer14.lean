module

public import RegexRel.SourceMatch.Trust.MirAlphabet14
public import RegexRel.SourceMatch.Trust.CharsetAdmission12

/-! Typed set region results commute with the admitted semantic graph
used by the release certificate, including its exact Except/Option
nesting. These are projections on live input lists, not correctness
conditions on a caller-supplied output. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSetTransfer14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (Ref read)
open MatchRelA3Charset

theorem union_transfer (p : CharsetAdmission12.Program) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys)
    (width : xs.length+ys.length < 2^64) :
    (MirUnion14.body left right l r).map (fun out => .ok (out.value.map project)) =
      p.union.val.run (xs.map project) (ys.map project) := by
  obtain ⟨receipt,ran,_,projected⟩ := MirUnion14.body_exact left right l r xs ys hl hr width
  rw [ran,p.union_exact,pinned_union_exact _ _ (by simpa using width)]
  simp only [Option.map_some,projected]

theorem intersect_transfer (p : CharsetAdmission12.Program) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64) :
    (MirIntersect14.body left right l r).map (fun out => .ok (out.value.map project)) =
      p.intersect.val.run (xs.map project) (ys.map project) := by
  obtain ⟨receipt,ran,_,projected⟩ := MirIntersect14.body_exact left right l r xs ys hl hr widthL widthR
  rw [ran,p.intersect_exact,pinned_intersect_exact _ _ (by simpa using widthL) (by simpa using widthR)]
  simp only [Option.map_some,projected]

theorem subtract_transfer (p : CharsetAdmission12.Program) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys) :
    (MirSubtract14.body left right l r).map (fun out => .ok (out.value.map project)) =
      some (p.subtract.val.run (xs.map project) (ys.map project)) := by
  obtain ⟨receipt,ran,_,projected⟩ := MirSubtract14.body_exact left right l r xs ys hl hr
  rw [ran,p.subtract_exact,pinned_subtract_exact]
  simp only [Option.map_some,projected]

theorem complement_transfer (p : CharsetAdmission12.Program) (input : Vector) (r : Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : read input r = some xs) :
    (MirAlphabet14.complement input r mode).map (fun out => .ok (out.value.map project)) =
      some (p.subtract.val.run (RustCharsetPrimitives.alphabetIntervals mode) (xs.map project)) := by
  obtain ⟨receipt,ran,_,_,projected⟩ := MirAlphabet14.complement_exact input r mode xs live
  rw [ran,p.complement_exact]
  simp only [Option.map_some,projected]

theorem clipped_transfer (p : CharsetAdmission12.Program) (input : Vector) (r : Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : read input r = some xs)
    (width : xs.length < 2^64) :
    (MirAlphabet14.clipped input r mode).map (fun out => .ok (out.value.map project)) =
      p.intersect.val.run (xs.map project) (RustCharsetPrimitives.alphabetIntervals mode) := by
  obtain ⟨receipt,ran,_,_,projected⟩ := MirAlphabet14.clipped_exact input r mode xs live width
  rw [ran,p.clipped_exact mode _ (by simpa using width)]
  simp only [Option.map_some,projected]

end RegexRel.SourceMatch.Trust.MirSetTransfer14
