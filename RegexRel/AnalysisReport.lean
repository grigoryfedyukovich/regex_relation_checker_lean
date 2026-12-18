module

public import RegexRel.AnalysisValidate
public import RegexRel.RustUtf8Order

@[expose] public section
namespace RegexRel.AnalysisReport

open SliceGrammar RustUtf8Order

def relationGrammar : Codec (Bool) :=
  frame "pub mod relation {\n    pub const IN_BOTH: &str = \"in_both\";\n    pub const LEFT_ONLY: &str = \"left_only\";\n    pub const RIGHT_ONLY: &str = \"right_only\";\n    pub const IN_LANGUAGE: &str = \""
    (branch 'i' 'l' "n_language\"" "eft_only\"") ";\n}\n"

def relationText := printCode relationGrammar (true)

def witnessGrammar : Codec (Bool) :=
  frame "impl Witness {\n    pub fn new(value: String, relation: impl Into<String>) -> Self {\n        let codepoints = value."
    (branch 'c' 'l' "hars().count()" "en()") ";\n        Self {\n            value,\n            relation: relation.into(),\n            codepoints,\n        }\n    }\n}\n"

def witnessText := printCode witnessGrammar (true)

def verdictGrammar : Codec (Bool × Bool × Bool × Bool) :=
  pair (frame "impl Verdict {\n    pub fn as_str(self) -> &'static str {\n        match self {\n            Self::Yes => \""
    (branch 'Y' 'N' "ES\"" "O\"") "")
  (pair (frame ",\n            Self::No => \""
    (branch 'N' 'Y' "O\"" "ES\"") "")
  (pair (frame ",\n            Self::Unknown => \"UN"
    (branch 'K' 'S' "NOWN\"" "UPPORTED\"") "")
  (frame ",\n            Self::Unsupported => \"UN"
    (branch 'S' 'K' "UPPORTED\"" "NOWN\"") ",\n        }\n    }\n}\n")))

def verdictText := printCode verdictGrammar (true,true,true,true)

abbrev Names := Bool × Bool × Bool × Bool
abbrev Program := Bool × Bool × Names
def original : Program := (true,true,true,true,true,true)

inductive Kind where
  | yes | no | unknown | unsupported
  deriving DecidableEq

structure Data where
  value : String
  relation : String
  count : Nat

def tag (p : Program) : String := if p.1 then "in_language" else "left_only"

def witness (p : Program) (s : String) : Data :=
  ⟨s,tag p,if p.2.1 then s.toList.length else (bytes s).length⟩

def rename (w : Data) (relation : String) := { w with relation }

def token (p : Program) : Kind → String
  | .yes => if p.2.2.1 then "YES" else "NO"
  | .no => if p.2.2.2.1 then "NO" else "YES"
  | .unknown => if p.2.2.2.2.1 then "UNKNOWN" else "UNSUPPORTED"
  | .unsupported => if p.2.2.2.2.2 then "UNSUPPORTED" else "UNKNOWN"

def wire (p : Program) (v : Kind) := bytes (token p v)

def readToken (b : List Nat) : Option Kind :=
  if b = [89,69,83] then some .yes
  else if b = [78,79] then some .no
  else if b = [85,78,75,78,79,87,78] then some .unknown
  else if b = [85,78,83,85,80,80,79,82,84,69,68] then some .unsupported
  else none

theorem parse_original :
    decode relationGrammar relationText = some original.1 ∧
    decode witnessGrammar witnessText = some original.2.1 ∧
    decode verdictGrammar verdictText = some original.2.2 :=
  ⟨roundtrip _ _,roundtrip _ _,roundtrip _ _⟩

theorem exact_witness (s : String) :
    witness original s = ⟨s,"in_language",s.length⟩ := by
  simp [witness, original, tag, String.length_toList]

theorem idempotent (s : String) :
    rename (witness original s) (tag original) = witness original s := rfl

theorem wire_roundtrip (v : Kind) : readToken (wire original v) = some v := by
  unfold wire
  rw [bytes_eq_encodeChars]
  cases v <;> decide +kernel

theorem wire_injective : Function.Injective (wire original) := by
  intro a b eq
  have same := congrArg readToken eq
  simpa only [wire_roundtrip, Option.some.injEq] using same

theorem byte_count_mutation :
    (witness original "雪a").count = 2 ∧
    (witness (true,false,true,true,true,true) "雪a").count = 4 := by
  simp only [witness, original, bytes_eq_encodeChars, ↓reduceIte, Bool.false_eq_true]
  decide +kernel

end RegexRel.AnalysisReport
