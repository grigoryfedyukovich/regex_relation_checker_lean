module

public import RegexRel.SourceMatch.Trust.MirNormalization14

/-! Typed execution of the separate CharSet::push_merged callee
(bb0--bb9), used by union. Its actual interval argument feeds the
comparison and either the live last element's update or the append.
The parent output vector cannot be written while last_mut is live. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPushMerged14

open MirVectorLoans14
open MirNormalization14

def body (out : Vector) (item : WordInterval) : Option Vector := do
  let lease ← lastOpen out
  match lease.result with
  | none =>
    let restored ← closeLast lease
    append restored item
  | some r =>
    let last ← readLast lease r
    let endPlus := saturatingOne last.hi
    if item.lo.val ≤ endPlus.val then
      let merged : WordInterval := ⟨last.lo,upper last.hi item.hi⟩
      let next ← writeLast lease r merged
      closeLast next
    else
      let restored ← closeLast lease
      append restored item

theorem body_exact (out : Vector) (item : WordInterval) (xs : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some xs) :
    body out item = some (updatedAcc out xs item) := by
  unfold body
  rw [last_exact out xs free contents]
  cases xs with
  | nil =>
    change (closeLast (openedLast out [])).bind (fun c => append c item) = _
    rw [close_exact out [] contents]
    change append (closed out []) item = _
    rw [append_exact (closed out []) [] item (by exact free) rfl]
    rfl
  | cons last rest =>
    change (readLast (openedLast out (last::rest)) (childOf out)).bind (fun last =>
      if item.lo.val ≤ (saturatingOne last.hi).val then
        (writeLast (openedLast out (last::rest)) (childOf out) ⟨last.lo,upper last.hi item.hi⟩).bind closeLast
      else (closeLast (openedLast out (last::rest))).bind (fun c => append c item)) = _
    rw [last_read_exact out last rest contents]
    by_cases h : item.lo.val ≤ (saturatingOne last.hi).val
    · simp only [Option.bind_some,h,↓reduceIte]
      rw [write_close_exact out last rest ⟨last.lo,upper last.hi item.hi⟩ contents]
      simp [updatedAcc,adjacent,h,combined]
    · simp only [Option.bind_some,h,↓reduceIte]
      rw [close_exact out (last::rest) contents]
      change append (closed out (last::rest)) item = _
      rw [append_exact (closed out (last::rest)) (last::rest) item (by exact free) rfl]
      simp [updatedAcc,adjacent,h]

theorem contents_exact (out : Vector) (item : WordInterval) (xs : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some xs) :
    ∃ next, body out item = some next ∧ next.contents = some (pushValue xs item) ∧
      next.loans = [] ∧ next.owner = out.owner := by
  refine ⟨updatedAcc out xs item,body_exact out item xs free contents,?_⟩
  have h := updated_contents out xs item
  exact ⟨h.1,h.2.1.trans free,h.2.2⟩

end RegexRel.SourceMatch.Trust.MirPushMerged14
