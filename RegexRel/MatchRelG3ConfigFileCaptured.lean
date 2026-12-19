module

public import RegexRel.MatchRelG3ConfigStartup

@[expose] public section
namespace RegexRel.MatchRelG3ConfigFile

structure Keys where
  alphabet : String
  states : String
  timeout : String
  repetition : String
  dot : String
  exit : String

def capturedKeys : Keys :=
  ⟨"alphabet", "max_product_states", "timeout_ms", "max_repeat", "dot_matches_newline", "ci_exit_code"⟩

def asciiName : String := "ascii"
def unicodeName : String := "unicode"

def readPrefix : String := "failed to read configuration "
def parsePrefix : String := "invalid configuration "

theorem captured_key_fields :
    capturedKeys.alphabet = "alphabet" ∧ capturedKeys.states = "max_product_states" ∧
    capturedKeys.timeout = "timeout_ms" ∧ capturedKeys.repetition = "max_repeat" ∧
    capturedKeys.dot = "dot_matches_newline" ∧ capturedKeys.exit = "ci_exit_code" := by
  decide

end RegexRel.MatchRelG3ConfigFile
