module

public import RegexRel.MatchRelA4PrettyFormatterMachine

@[expose] public section
namespace RegexRel.MatchRelA4PrettyFormatter

open MatchJSON (Text lit)

-- serde_json normalized crate MIR SHA-256 dc9ac53be37d614c67dfe4c9543401b196dcbf7feeda7fec014b38d7aa990ee0
-- serde_core raw crate MIR SHA-256 f089af28bb62023b3ae9a8f19be144e7559b620a573e458bc9eb56fe02c4c9cc
-- serde_core selected serialize_entry SHA-256 4cea6ca84052449ad9614e5742615279337ac59cafddd9bae7fcc7b3871bc81f

def pinnedPlan : Plan where
  indentUnit := lit "  "
  array := ⟨lit "[", lit "]", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  object := ⟨lit "{", lit "}", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  colon := lit ": "

def wrongIndent : Plan where
  indentUnit := lit " \t"
  array := ⟨lit "[", lit "]", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  object := ⟨lit "{", lit "}", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  colon := lit ": "

def wrongColon : Plan where
  indentUnit := lit "  "
  array := ⟨lit "[", lit "]", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  object := ⟨lit "{", lit "}", lit "\n", lit ",\n", lit "\n", false, true, true⟩
  colon := lit "= "

theorem compiled_initial_empty_array :
    begin pinnedPlan .array ⟨0, false⟩ = some (⟨1, false⟩, ['[']) ∧
    closeChunks pinnedPlan .array ⟨1, false⟩ = some (⟨0, false⟩, [[']']]) :=
  ⟨rfl, rfl⟩

end RegexRel.MatchRelA4PrettyFormatter
