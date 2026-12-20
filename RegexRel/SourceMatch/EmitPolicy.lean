module

public import RegexRel.SourceMatch.Config
public import RegexRel.MatchRelG3CliControlRender

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchCLI (Rule Status)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)

/-- Discriminants used by policy_fails bb0, bb3 and promoted[0,1]. -/
def verdictTag : Status → Nat
  | .yes => 0
  | .no => 1
  | .unknown => 2
  | .unsupported => 3

def policyFails (policy : Rule) (v : Status) : Bool :=
  match policy with
  | .never => false
  | .no => verdictTag v == verdictTag .no
  | .unknown =>
    match verdictTag v with
    | 2 | 3 => true
    | _ => false
  | .nonYes => verdictTag v != verdictTag .yes

theorem policy_refines (r : Rule) (v : Status) : policyFails r v = MatchCLI.fails r v := by
  cases r <;> cases v <;> rfl

/-- run bb127–bb130, with a native i32-to-u8 cast. -/
def status (cfg : NativeConfig) (policy : Option Rule) (v : Status) : UInt8 :=
  if policyFails (policy.getD defaultRule) v then cfg.ciExit.toUInt32.toUInt8 else 0

theorem native_cast {x : Int32} (lo : 1 ≤ x.toInt) (hi : x.toInt ≤ 255) :
    x.toUInt32.toUInt8 = UInt8.ofNat x.toInt.toNat ∧
      x.toUInt32.toUInt8.toNat = x.toInt.toNat := by
  have h : 0 ≤ x := Int32.le_iff_toInt_le.mpr (show 0 ≤ x.toInt by omega)
  rw [← UInt8.toNat_inj, UInt32.toNat_toUInt8, Int32.toNat_toUInt32_of_le h, UInt8.toNat_ofNat']
  change x.toInt.toNat % 2^8 = x.toInt.toNat % 2^8 ∧ x.toInt.toNat % 2^8 = x.toInt.toNat
  exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩

theorem status_checked (c : MatchConfig.Checked) (policy : Option Rule) (v : Status) :
    status (Config.native c.val) policy v =
      MatchCLI.exitCode (MatchConfig.policy c (policy.getD defaultRule)) v := by
  have bounds := c.property.1
  have eq : (Config.native c.val).ciExit.toInt = c.val.ciExitCode :=
    Int32.toInt_ofInt_of_le (by omega) (by omega)
  have cast := (native_cast (x := (Config.native c.val).ciExit) (by omega) (by omega)).1
  rw [eq] at cast
  rw [status, policy_refines, cast]
  rfl

theorem status_value {input : Input} {fs : Services I S} {fmt : Format I S}
    {cfg : NativeConfig} {head : ByteArray} (ok : Config.startup input fs fmt = .ok (cfg, head))
    (v : Status) :
    (status cfg input.options.rule v).toNat =
      if MatchCLI.fails (input.options.rule.getD defaultRule) v then cfg.ciExit.toInt.toNat else 0 := by
  obtain ⟨lo, hi, _⟩ := Config.successful_limits input fs fmt ok
  rw [status, policy_refines]
  split
  · exact (native_cast lo hi).2
  · rfl

theorem nonzero_iff {input : Input} {fs : Services I S} {fmt : Format I S}
    {cfg : NativeConfig} {head : ByteArray} (ok : Config.startup input fs fmt = .ok (cfg, head))
    (v : Status) :
    status cfg input.options.rule v ≠ 0 ↔
      (input.options.rule = some .no ∧ v = .no) ∨
      (input.options.rule = some .unknown ∧ (v = .unknown ∨ v = .unsupported)) ∨
      (input.options.rule = some .nonYes ∧ v ≠ .yes) := by
  have lo := (Config.successful_limits input fs fmt ok).1
  rw [Ne, ← UInt8.toNat_inj, status_value ok]
  have h : 0 < cfg.ciExit := Int32.lt_iff_toInt_lt.mpr (show 0 < cfg.ciExit.toInt by omega)
  cases input.options.rule with
  | none => simp [defaultRule, MatchCLI.fails]
  | some r => cases r <;> cases v <;> simp [MatchCLI.fails, h]

end RegexRel.SourceMatch.Emit
