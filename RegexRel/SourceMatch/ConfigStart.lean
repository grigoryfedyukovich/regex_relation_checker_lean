module

public import RegexRel.SourceMatch.ConfigLoad

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3CliEndpoint (Input Format wordMax)
open MatchRelG3ConfigFile (Services Failure)
open MatchRelG3Config (executableDisplay executableRejection)
open MatchRelG3RawNfa (NativeConfig)
open MatchCLI (Process)

namespace Config

/-- Regain the native x86_64 record after projecting through natural/integer
values. The proof of losslessness uses both the visitor and typed CLI bounds. -/
def native (v : RegexConfig.Config) : NativeConfig :=
  ⟨v.alphabet, UInt64.ofNat v.maxProductStates, UInt64.ofNat v.timeoutMs,
    UInt64.ofNat v.maxRepeat, v.dotMatchesNewline, Int32.ofInt v.ciExitCode⟩

theorem native_values (cfg : NativeConfig) : native cfg.values = cfg := by
  simp [native, NativeConfig.values]

theorem values_native (v : RegexConfig.Config) (fits : MatchConfig.Sized wordMax v) :
    (native v).values = v := by
  obtain ⟨states, repetition, timeout, low, high⟩ := fits
  unfold wordMax at states repetition
  have a : v.maxProductStates < 2^64 := by omega
  have b : v.maxRepeat < 2^64 := by omega
  simp only [NativeConfig.values, native, UInt64.toNat_ofNat', Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt timeout, Int32.toInt_ofInt_of_le low high]

theorem effective_sized (input : Input) (fs : Services I S) {v}
    (ok : input.resolve fs = .ok v) :
    RegexConfig.ValidConfig v ∧ MatchConfig.Sized wordMax v :=
  MatchConfig.certified _ _ _ _ (MatchRelG3CliEndpoint.platform 0 0)
    (input.job_typed fs 0 0) ((input.resolves_effective fs 0 0).symm.trans
      (congrArg (Except.mapError Failure.toTyped) ok))

/-- The rendering suffix of CLI startup is fallible even after validation.
Only the successful branch reaches a match call. -/
def rejected (fmt : Format I S) (err : Failure I S) : Process :=
  executableRejection (fun _ => err.display fmt.io fmt.toml (fun _ => "")) err.toTyped

def startup (input : Input) (fs : Services I S) (fmt : Format I S) :
    Except Process (NativeConfig × ByteArray) :=
  match resolved input fs with
  | .error err => .error (rejected fmt err)
  | .ok v => (executableDisplay input.options.printConfig v).map fun header => (native v, header)

theorem startup_exact (input : Input) (fs : Services I S) (fmt : Format I S)
    (stateSlots edgeSlots : Nat) :
    startup input fs fmt = (input.startup fs fmt stateSlots edgeSlots).map
      (fun pair => (native pair.1.val, pair.2)) := by
  unfold Input.startup
  split
  · rename_i failure observed
    unfold startup
    rw [resolved_eq, observed]
    rfl
  · rename_i value observed
    simp only [startup, resolved_eq, observed]
    cases executableDisplay input.options.printConfig value <;> rfl

theorem startup_ok (input : Input) (fs : Services I S) (fmt : Format I S)
    {cfg : NativeConfig} {header : ByteArray} :
    startup input fs fmt = .ok (cfg, header) ↔
      input.resolve fs = .ok cfg.values ∧
        executableDisplay input.options.printConfig cfg.values = .ok header := by
  unfold startup
  rw [resolved_eq]
  constructor
  · cases h : input.resolve fs with
    | error => intro he; contradiction
    | ok v =>
      simp only
      cases d : executableDisplay input.options.printConfig v with
      | error => intro he; contradiction
      | ok bytes =>
        intro started
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj started)
        rw [values_native v (effective_sized input fs h).2]
        exact ⟨rfl, d⟩
  · rintro ⟨ok, displayed⟩
    simp only [ok, displayed, Except.map, native_values]

theorem startup_iff (input : Input) (fs : Services I S) (fmt : Format I S)
    {cfg : NativeConfig} {header : ByteArray} :
    startup input fs fmt = .ok (cfg, header) ↔
      (∃ raw, (load fs input.options.explicit).result = .ok raw ∧
        cfg.values = writes input.options.flags raw ∧ RegexConfig.ValidConfig cfg.values) ∧
      executableDisplay input.options.printConfig cfg.values = .ok header := by
  rw [startup_ok, ← resolved_eq, resolved_iff]

theorem startup_error_iff (input : Input) (fs : Services I S) (fmt : Format I S)
    {exit : Process} :
    startup input fs fmt = .error exit ↔
      (∃ e, resolved input fs = .error e ∧ exit = rejected fmt e) ∨
      (∃ v, resolved input fs = .ok v ∧ executableDisplay input.options.printConfig v = .error exit) := by
  unfold startup
  cases resolved input fs with
  | error e => simp [eq_comm]
  | ok v =>
    simp only
    cases h : executableDisplay input.options.printConfig v <;> simp [Except.map, h]

theorem successful_limits (input : Input) (fs : Services I S) (fmt : Format I S)
    {cfg : NativeConfig} {header : ByteArray} (ok : startup input fs fmt = .ok (cfg, header)) :
    1 ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt ≤ 255 ∧ 0 < cfg.cap.toNat ∧
      0 < cfg.repeatLimit.toNat ∧ 0 < cfg.deadline.toNat := by
  obtain ⟨⟨lo, hi⟩, rest⟩ := (effective_sized input fs ((startup_ok ..).mp ok).1).1
  exact ⟨lo, hi, rest⟩

end Config

/-- The raw invocation, file selection, CLI overrides, validated Match 1.0
request, and printed header all use the same values, including the bounds
on the three native resource fields. No successful-run assumption about
the parser, arena, NFA, or clock is used here. -/
theorem effective_request_refines (input : Input) (fs : Services I S) (fmt : Format I S)
    (stateSlots edgeSlots : Nat) {cfg : NativeConfig} {header : ByteArray}
    (ok : Config.startup input fs fmt = .ok (cfg, header)) :
    ∃ raw checked, MatchRelG3ConfigFile.loadConfig fs wordMax input.options.explicit = .ok raw ∧
      cfg.values = RegexConfig.applyOverrides raw input.options.flags.overrides ∧
      MatchConfig.Sized wordMax cfg.values ∧
      input.startup fs fmt stateSlots edgeSlots = .ok (checked, header) ∧
      checked.val = cfg.values ∧
      MatchConfig.request (input.job fs stateSlots edgeSlots) checked =
        cfg.request input.pattern input.subject := by
  obtain ⟨resolved, displayed⟩ := (Config.startup_ok input fs fmt).mp ok
  obtain ⟨valid, sized⟩ := Config.effective_sized input fs resolved
  obtain ⟨⟨raw, loaded, exactValues, _⟩, _⟩ := (Config.startup_iff input fs fmt).mp ok
  rw [Config.load_eq] at loaded
  refine ⟨raw, ⟨cfg.values, valid⟩, loaded, exactValues, sized, ?_, rfl, rfl⟩
  rw [input.startup_exact, MatchConfig.startup_ok]
  refine ⟨(MatchConfig.check_ok ..).mpr ?_, ?_⟩
  · exact (input.resolves_effective fs stateSlots edgeSlots).symm.trans
      (congrArg (Except.mapError Failure.toTyped) resolved)
  · rw [MatchRelG3Config.executable_display_eq] at displayed
    exact displayed

end RegexRel.SourceMatch
