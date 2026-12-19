module

public import RegexRel.MatchRelG3ConfigFile

@[expose] public section
namespace RegexRel.MatchRelG3ConfigFile

open MatchRelG3Config (captured)
open MatchJSON (lit)

def diagnostic (io : I → String) (toml : ParseFailure S → String) (cfg : RegexConfig.Error → String)
    (err : Failure I S) : MatchCLI.Process :=
  ⟨captured.inputExit, ByteArray.empty,
    MatchCLI.utf (lit captured.inputPrefix ++ lit (err.display io toml cfg) ++ lit captured.newline)⟩

theorem read_and_parse_diagnostics (io : I → String) (toml : ParseFailure S → String)
    (cfg : RegexConfig.Error → String) (path : String) (read : I) (parse : ParseFailure S) :
    diagnostic io toml cfg (.read path read) = ⟨2, ByteArray.empty,
      MatchCLI.utf (lit "configuration error: " ++
        lit ("failed to read configuration " ++ path ++ ": " ++ io read) ++ ['\n'])⟩ ∧
    diagnostic io toml cfg (.parse path parse) = ⟨2, ByteArray.empty,
      MatchCLI.utf (lit "configuration error: " ++
        lit ("invalid configuration " ++ path ++ ": " ++ toml parse) ++ ['\n'])⟩ :=
  ⟨rfl, rfl⟩

theorem typed_order_controls (w : Nat) :
    deserialize w [("unknown", .integer 0), ("max_repeat", .text "wrong")] =
      .error (.unknownKey "unknown") ∧
    deserialize w [("max_repeat", .text "wrong"), ("unknown", .integer 0)] =
      .error (.wrongType "max_repeat") ∧
    deserialize w [("timeout_ms", .integer 0), ("timeout_ms", .text "wrong")] =
      .error (.duplicateKey "timeout_ms") ∧
    deserialize w [("alphabet", .text "unicode"), ("ci_exit_code", .integer (-1))] =
      .ok { RegexConfig.defaults with alphabet := .unicode, ciExitCode := -1 } :=
  ⟨rfl, rfl, rfl, rfl⟩

end RegexRel.MatchRelG3ConfigFile
