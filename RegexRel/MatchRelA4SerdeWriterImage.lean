module

public import RegexRel.MatchRelA4SerdeWriterMachine

@[expose] public section
namespace RegexRel.MatchRelA4SerdeWriter

-- serde_json 1.0.151 crate MIR SHA-256 ac2070ce86df82312f5f7f949b60724873dcc7567057d489f6de11bfd452fe6d
-- format_escaped_str_contents SHA-256 6de45d5ab4dbbd4b61d1d905c41e2b5f496d1c8497f76503845ed9d0f81a88ac
def pinnedWriter : ScanPlan := ⟨true, true⟩
def wrongSuffixWriter : ScanPlan := ⟨true, false⟩
def wrongPrefixWriter : ScanPlan := ⟨false, true⟩

def mirEscapeTable : List Nat := [
  117, 117, 117, 117, 117, 117, 117, 117, 98, 116, 110, 117, 102, 114, 117, 117,
  117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117,
  0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def mirHexTable : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]


theorem mir_escape_operands_exact :
    mirEscapeTable = MatchRelA4SerdeEscapes.escapeTable ∧
      mirHexTable = MatchRelA4SerdeEscapes.hexTable := by
  exact ⟨rfl, rfl⟩

end RegexRel.MatchRelA4SerdeWriter
