import RegexRel.OneReader.ClosedImage

namespace RegexRel.OneReader.SyncReport
open LinkedBodies ClosedImage

def rendered (cap : Capture) : Array String :=
  let blocks := cap.text.zipIdx.map fun ((stmts, term), pc) =>
    ["    bb" ++ toString pc ++ ": {"] ++ (stmts ++ [term]).map ("        " ++ ·) ++ ["    }"]
  ((blocks.intersperse [""]).flatten ++ ["}"]).toArray

def bodyLines (cap : Capture) : Array String :=
  (rendered cap).extract 0 ((rendered cap).size - 1)

/-- This is the closed reader loop applied to the already checked body
span, with the signature and layout admission handled separately. -/
def reopen (lines : Array String) : Option (Array (List String × String) × Array String) :=
  forIn lines (#[], #[]) fun line (chunks,current) =>
    if line == "    }" then do
      let term ← current.back?
      return .yield (chunks.push (current.pop.toList,term),#[])
    else if line.startsWith "        " then
      some (.yield (chunks,current.push (line.drop 8).toString))
    else some (.yield (chunks,current))

/-- Relate the fixed executable capture used by the historical report
proofs to the capture re-read from the checked control image. -/
theorem read_checked {cap : Capture} {a : Location} {img : Array String}
    (gate : cap.check img = true)
    (first : a.first = cap.first) (entry : a.entry = cap.entry) (count : a.blocks = cap.text.length)
    (positions : 0 < a.first ∧ a.first < a.entry ∧ a.entry < a.stop)
    (stop : a.entry - 1 + (rendered cap).size = a.stop)
    (decoded : reopen (bodyLines cap) = some (cap.text.toArray,#[])) :
    readCapture a img = some cap := by
  have shape : img[cap.first - 1]? = some cap.signature ∧
      img.extract (cap.entry - 1) (cap.entry - 1 + (rendered cap).size) = rendered cap := by
    have h := gate
    simp only [Capture.check,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨_,sig⟩,_⟩,body⟩ := h
    refine ⟨sig,?_⟩
    apply Array.toList_inj.mp
    simpa [rendered] using body
  obtain ⟨sig,span⟩ := shape
  rw [← first] at sig
  rw [← entry,stop] at span
  have size := congrArg Array.size span
  rw [Array.size_extract] at size
  have bound : a.stop ≤ img.size := by omega
  have body : img.extract (a.entry - 1) (a.stop - 1) = bodyLines cap := by
    rw [bodyLines,← span]
    simp only [Array.extract_extract,Nat.add_zero,Array.size_extract]
    have ge : min a.stop img.size = a.stop := Nat.min_eq_left bound
    rw [ge]
    congr 1
    omega
  unfold readCapture
  rw [body,sig]
  simp only [positions.1,positions.2.1,positions.2.2,bound,decide_true,Bool.and_true,
    guard,↓reduceIte,Bind.bind,Option.bind_some,Option.pure_def]
  change (reopen (bodyLines cap)).bind (fun output => _) = some cap
  rw [decoded]
  cases cap
  simp_all [Option.bind_some]

theorem drop_prefix_eval (pre source : String) :
    drop? pre source =
      if pre.toList.isPrefixOf source.toList then some (String.ofList (source.toList.drop pre.length))
      else none := by
  have test : source.startsWith pre = pre.toList.isPrefixOf source.toList := by
    exact Bool.eq_iff_iff.mpr (String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm)
  have rest : (source.drop pre.length).copy = String.ofList (source.toList.drop pre.length) := by
    rw [← String.toList_copy_drop,String.ofList_toList]
  simp only [drop?,test,rest]

theorem cut_suffix_eval (suf source : String) :
    cut? suf source =
      if suf.toList.isSuffixOf source.toList then
        some (String.ofList (source.toList.take (source.length-suf.length)))
      else none := by
  have test : source.endsWith suf = suf.toList.isSuffixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    rw [String.endsWith_eq_endsWith_toSlice,String.Slice.endsWith_string_iff]
    simp
  have rest : (source.dropEnd suf.length).copy = String.ofList (source.toList.take (source.length-suf.length)) := by
    rw [← @String.length_toList source,← String.toList_copy_dropEnd,String.ofList_toList]
  simp only [cut?,test,rest]

end RegexRel.OneReader.SyncReport
