module

public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelB1

open MatchConfig (Checked Job request)
open RustPublicParsedMatch (sourceWord)

/-- Decoding the configured subject preserves its entire scalar sequence and
    reconstructs the original string, including multibyte characters. -/
theorem subject_roundtrip (job : Job) (config : Checked) :
    String.ofList ((sourceWord (request job config).subject).map RustDebugChar.toChar) =
      job.subject := by
  simp [request, sourceWord, List.map_map, Function.comp_def]

theorem subject_index (job : Job) (config : Checked) (i : Nat) :
    (sourceWord (request job config).subject)[i]? =
      job.subject.toList[i]?.map RustDebugChar.ofChar := by
  simp [request, sourceWord]

end RegexRel.MatchRelB1
