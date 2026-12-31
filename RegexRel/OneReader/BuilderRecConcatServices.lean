import RegexRel.OneReader.BuilderRecServices
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem concatTail_split {img child entry exit owner x xs result final}
    (h : concatTail img child entry exit owner (x::xs) = some (result,final)) :
    ∃ begin last after linked,
      child owner x = some (fragVal begin last,after) ∧
      runEpsilon img after exit begin = some linked ∧
      concatTail img child entry last linked xs = some (result,final) := by
  unfold concatTail at h
  cases hc : child owner x with
  | none => simp [hc] at h
  | some p =>
    rw [hc] at h
    simp only [Bind.bind,Option.bind] at h
    split at h
    next p begin last after =>
      cases he : runEpsilon img after exit begin with
      | none => simp [he] at h
      | some linked => exact ⟨begin,last,after,linked,rfl,he,by simpa [he] using h⟩
    next => contradiction

theorem concatSpec_split {img child owner x xs result final}
    (h : concatSpec img child owner (x::xs) = some (result,final)) :
    ∃ entry exit one,
      child owner x = some (fragVal entry exit,one) ∧
      concatTail img child entry exit one xs = some (result,final) := by
  simp only [concatSpec] at h
  cases hc : child owner x with
  | none => simp [hc] at h
  | some p =>
    rw [hc] at h
    simp only [Bind.bind,Option.bind] at h
    split at h
    next p entry exit one => exact ⟨entry,exit,one,rfl,h⟩
    next => contradiction

end RegexRel.OneReader.BuilderRec
