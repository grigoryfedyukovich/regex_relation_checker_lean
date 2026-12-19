module

public import RegexRel.MatchConfig
public import RegexRel.RustResidualMatch
public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig (Config ValidConfig)
open MatchConfig (Sized)

theorem positive_cap_exact (config : Config) (wordMax : Nat)
    (valid : ValidConfig config) (sized : Sized wordMax config)
    (platform : wordMax < USize.size) :
    0 < config.maxProductStates ∧
      (USize.ofNat config.maxProductStates).toNat = config.maxProductStates :=
  ⟨valid.2.1, USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt sized.1 platform)⟩

theorem cap_worker_transport {K : Type} [DecidableEq K]
    (config : Config) (wordMax : Nat)
    (sized : Sized wordMax config) (platform : wordMax < USize.size)
    (graph : RustNfaArena.Nfa) (slots : Nat) (clock : Nat → Nat)
    (model : RustResidualMatch.Model K) (initial : K) (word : List Scalar) :
    let cap := (USize.ofNat config.maxProductStates).toNat
    RustNfaMatch.run graph slots cap config.timeoutMs clock word =
      RustNfaMatch.run graph slots config.maxProductStates config.timeoutMs clock word ∧
    RustResidualMatch.run model ⟨cap, config.timeoutMs, clock⟩ initial word =
      RustResidualMatch.run model ⟨config.maxProductStates, config.timeoutMs, clock⟩ initial word := by
  rw [USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt sized.1 platform)]
  exact ⟨rfl, rfl⟩

end RegexRel.MatchRelB1
