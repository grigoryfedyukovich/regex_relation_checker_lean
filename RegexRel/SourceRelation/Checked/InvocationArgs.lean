module

public import RegexRel.SourceRelation.Checked.Command42

/-! Bind the ordinary command spelling to its parsed request and validated
configuration. Operand strings remain opaque until command analysis. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Record

open Command42
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (defaultRule)

structure Invocation where
  cfg : NativeConfig
  rule : MatchCLI.Rule
  json : Bool
  stats : Bool
  request : Request

def Invocation.argv (i : Invocation) : List String :=
  spell (settings i.cfg (ordinary i.rule i.json i.stats)) i.request

def relationSupported (cfg : NativeConfig) : Request → Bool
  | .relation _ => decide (cfg.alphabet = .ascii)
  | .matchText .. => true

private theorem relationSupported_iff (cfg : NativeConfig) (x : Request) :
    relationSupported cfg x = true ↔ (∀ q, x = .relation q → cfg.alphabet = .ascii) := by
  cases x with
  | relation q => simp [relationSupported]
  | matchText p t => simp [relationSupported]

def withinBounds (i : Invocation) : Bool :=
  i.request.texts.all (fun t => decide (t.utf8ByteSize ≤ 2^20)) &&
    decide (i.cfg.cap.toNat ≤ 2^20 ∧ i.cfg.deadline.toNat ≤ 2^32) &&
    relationSupported i.cfg i.request

private theorem withinBounds_iff (i : Invocation) :
    withinBounds i = true ↔
      (∀ t ∈ i.request.texts, t.utf8ByteSize ≤ 2^20) ∧
      (i.cfg.cap.toNat ≤ 2^20 ∧ i.cfg.deadline.toNat ≤ 2^32) ∧
      (∀ q, i.request = .relation q → i.cfg.alphabet = .ascii) := by
  simp [withinBounds, List.all_eq_true, relationSupported_iff, and_assoc]

/-- Recover the invocation through command argument parsing and startup. The
spelling check binds every token, including the program name and flag order. -/
def decode (argv : List String) : Option Invocation := do
  let f ← readArgs ({} : Host).expansion argv
  let .ok (cfg, _) ← startup .defaults f.options | none
  let i : Invocation :=
    ⟨cfg, f.options.rule.getD defaultRule, f.options.json, f.options.stats, f.request⟩
  if argv = i.argv ∧ withinBounds i = true then some i else none

private theorem readArgs_native {svc : Expansion.Services} {argv : List String} {f : Fields}
    (parsed : readArgs svc argv = some f) : Argv.Native argv := by
  apply (Entry.native_iff argv).mp
  cases h : Entry.native argv
  · simp [readArgs, h, guard] at parsed
  · rfl

theorem decode_sound {argv : List String} {i : Invocation} (ok : decode argv = some i) :
    argv = spell (settings i.cfg (ordinary i.rule i.json i.stats)) i.request ∧
    CommandScope i.cfg (ordinary i.rule i.json i.stats) i.request ∧
    (∀ q, i.request = .relation q → i.cfg.alphabet = .ascii) := by
  unfold decode at ok
  obtain ⟨f, parsed, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨start, started, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases start with
  | error => contradiction
  | ok pair =>
    obtain ⟨cfg, header⟩ := pair
    dsimp only at ok
    split at ok
    · rename_i accepted
      have eq := Option.some.inj ok
      subst i
      obtain ⟨spelled, bounds⟩ := accepted
      obtain ⟨texts, ⟨cap, deadline⟩, ascii⟩ := (withinBounds_iff _).mp bounds
      obtain ⟨_, _, _, valid, _⟩ := startup_ok_iff.mp started
      obtain ⟨exit, capPos, repeatPos, deadlinePos⟩ := valid
      refine ⟨spelled, ⟨⟨texts, ⟨capPos, cap⟩, ⟨deadlinePos, deadline⟩⟩,
        ?_, repeatPos, exit, by simp [ordinary]⟩, ascii⟩
      have native := readArgs_native parsed
      rw [spelled] at native
      exact native
    · contradiction

theorem decode_complete (i : Invocation)
    (scope : CommandScope i.cfg (ordinary i.rule i.json i.stats) i.request)
    (ascii : ∀ q, i.request = .relation q → i.cfg.alphabet = .ascii) :
    decode (spell (settings i.cfg (ordinary i.rule i.json i.stats)) i.request) = some i := by
  have valid := config_valid_of_scope scope.canonical scope.repeatPositive scope.exitRange
  have started := startup_defaults_canonical i.cfg i.rule i.json i.stats valid
  have bounds : withinBounds i = true :=
    (withinBounds_iff i).mpr ⟨scope.canonical.bytes, ⟨scope.canonical.cap.2,
      scope.canonical.deadline.2⟩, ascii⟩
  cases i with
  | mk cfg rule json stats request =>
    rw [decode, readArgs_spell _ scope.native]
    simp only [Option.bind_eq_bind, Option.bind_some, fields]
    change (startup .defaults (canonicalOptions cfg rule json stats)).bind _ = _
    rw [started]
    simp [Invocation.argv, settings, ordinary, canonicalOptions, bounds]

end RegexRel.SourceRelation.Checked.Record
