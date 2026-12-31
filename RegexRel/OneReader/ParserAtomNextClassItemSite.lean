import RegexRel.OneReader.ParserAtomNextClassTokenSite

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (token canExtendRange readItem)
open RustParserRecursive (nextChar)
open RegexSourceLanguage (Policy ClassToken Diagnostic Escape acceptsChar ClassItem)
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem atomSpecMissingSite (p : Policy) (input : String) (pos start : Nat) (seen : Bool)
    (entry : Entry) (read : peek input pos = some entry) (missing : token input pos = none) :
    (atomSpec p.alphabet input pos start seen).1 = err (Brace.rawError (ParserSites.trailing input pos)) ∧
      atomNext input pos seen = pos+1 := by
  obtain ⟨slash,last⟩ := (ParserSites.missing_token input pos entry read).mp missing
  have endRead := (end_of_input input (pos+1)).mpr (by omega)
  have endByte := (bump_refuses_end input input.toList.length (by omega)).2
  constructor
  · simp [atomSpec,read,slash,escapeAt,endRead,liftEscapeAtom,ParserSites.trailing,
      Brace.rawError,MatchCLI.place,sourceSpan,endByte]
    rfl
  · simp [atomNext,read,slash,escapeNext,bump,endRead]

theorem rangeSiteLook (input : String) (pos : Nat) (select : canExtendRange input pos = true) :
    ∃ dash entry, peek input pos = some dash ∧ dash.character = '-' ∧
      peek input (pos+1) = some entry ∧ (true && entry.character == ']') = false := by
  obtain ⟨hy,c,ch,nonclose⟩ := (ParserSites.range_look input pos).mp select
  obtain ⟨dash,read,h⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨entry,next,chr⟩ := Option.map_eq_some_iff.mp ch
  exact ⟨dash,entry,read,h,next,by simpa [chr] using nonclose⟩

/-- Monotonic source-byte positions; this is used to compare the range's
compiled span join and the old parser's whole range diagnostic. -/
theorem byteOffsetMono (input : String) {i j : Nat} (order : i ≤ j) :
    currentOffset input i ≤ currentOffset input j :=
  (span_valid input i j order).1

end RegexRel.OneReader.ClassParser
