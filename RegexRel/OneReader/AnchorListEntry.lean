import RegexRel.OneReader.AnchorList
import RegexRel.OneReader.AnchorSpine

namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested isAnchor AnchorError)
open RustSourceCandidates (subexprs)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem run_list (img : Array String) (recurse : Val → Option Val)
    (xs : List Expr) (sp : Span) (kind : Bool) (k : Nat)
    (recs : ∀ x ∈ xs, recurse (encoded x) = some (readResult (nested x))) :
    runBody img recurse (k+5*xs.length+11) (if kind then .concat xs sp else .alt xs sp) =
      some (readResult (listResult xs)) := by
  let w := world img recurse
  have idxValid : (if kind then 4 else 3) < nestedCode.length := by cases kind <;> decide +revert
  let t := frame (encoded (if kind then .concat xs sp else .alt xs sp))
  let a0 := after w 0 t
  let a1 := after w (if kind then 4 else 3) a0
  let a2 := after w 7 a1
  let a3 := after w 8 a2
  have h0 : advance w nestedCode[0] t = some (if kind then 4 else 3,a0) := by
    cases kind <;> simp only [t,a0,after,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  have h1 : advance w nestedCode[if kind then 4 else 3] a0 = some (7,a1) := by
    cases kind <;> simp only [a1,a0,after,t,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  have h7 : advance w nestedCode[7] a1 = some (8,a2) := by
    cases kind <;> simp only [a2,a1,a0,after,t,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  have h8 : advance w nestedCode[8] a2 = some (9,a3) := by
    cases kind <;> simp only [a3,a2,a1,a0,after,t,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  have owner : a3 40 = vectorOwner (if kind then "Concat" else "Alt") xs sp := by
    cases kind <;> simp only [a3,a2,a1,a0,after,t,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  have held : a3 9 = cursor 0 := by
    cases kind <;> simp only [a3,a2,a1,a0,after,t,Bool.false_eq_true,↓reduceIte,encoded] <;> rfl
  change (run w nestedCode (k+5*xs.length+11) 0 t).map (· 0) = _
  rw [run_next (c := nestedCode[0]) rfl (by intro h; cases h) h0]
  have at_ : nestedCode[if kind then 4 else 3]? = some nestedCode[if kind then 4 else 3] := by cases kind <;> rfl
  have live : nestedCode[if kind then 4 else 3].last ≠ .ret := by cases kind <;> intro h <;> cases h
  rw [run_next at_ live h1,run_next (c := nestedCode[7]) rfl (by intro h; cases h) h7,
    run_next (c := nestedCode[8]) rfl (by intro h; cases h) h8]
  simpa only [List.drop_zero] using
    list_loop recs xs.length k 0 a3 owner held (by omega)

end RegexRel.OneReader.AnchorReader
