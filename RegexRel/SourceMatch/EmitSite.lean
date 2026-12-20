module

public import RegexRel.SourceMatch.EmitFailure
public import RegexRel.SourceMatch.ProcessPin

/-! The I/O contract is indexed by the four Match print locations.
Reading these slots fixes the call kind, operand register, continuation
label and the presence of the formatting LF. The translation from
fmt::Arguments and Rust system calls to the service interface remains
a frontend and library assumption. -/

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open PublicPin (Body Block Bound cli16620 cli16388)
open ProcessPin (Files load cli20787)
open MatchRelG3CliControl (OutputChannel)

def Site.owner : Site → Body
  | .diagnostic => cli16388
  | _ => cli16620

structure Registers where
  pc : Nat
  template : String
  dst : String
  arg : String
  ret : String

def Site.registers : Site → Registers
  | .header => ⟨21,"36","30","31","22"⟩
  | .json => ⟨107,"172","166","167","108"⟩
  | .text => ⟨125,"206","200","201","126"⟩
  | .diagnostic => ⟨20,"35","29","30","21"⟩

def writer : OutputChannel → String
  | .stdout => "_print"
  | .stderr => "_eprint"

def printInstruction (r : Registers) (channel : OutputChannel) : String :=
  "_" ++ r.dst ++ " = std::io::" ++ writer channel ++ "(move _" ++
  r.arg ++ ") -> [return: bb" ++ r.ret ++ ", unwind unreachable];"

def templateInstruction (r : Registers) (newline : Bool) : String :=
  "_" ++ r.template ++ " = const " ++
    if newline then r###"b"\xc0\x01\n\x00";"### else r###"b"\xc0\x00";"###

def Site.newline : Site → Bool
  | .text => false
  | _ => true

def Site.call (site : Site) : Option String :=
  (site.owner.blocks[site.registers.pc]?).map Block.terminator

def Site.template (site : Site) : Option String :=
  (site.owner.blocks[site.registers.pc - 1]?).bind fun block => block.statements[1]?

theorem print_slot (site : Site) :
    site.call = some (printInstruction site.registers site.channel) ∧
    site.template = some (templateInstruction site.registers site.newline) := by
  cases site <;> constructor <;> rfl

theorem pinned_write {f : Files} {p} (pin : load f = some p) (site : Site) :
    (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound site.owner (Artifact.rows text)) ∧
    site.call = some (printInstruction site.registers site.channel) ∧
    site.template = some (templateInstruction site.registers site.newline) := by
  refine ⟨?_, print_slot site⟩
  cases site with
  | diagnostic => exact ProcessPin.main_bound pin
  | _ => exact ProcessPin.run_bound pin

theorem changed_channel (site : Site) (channel : OutputChannel)
    (wrong : channel ≠ site.channel) :
    site.call ≠ some (printInstruction site.registers channel) := by
  rw [(print_slot site).1]
  cases site <;> cases channel <;> first | exact False.elim (wrong rfl) | decide

theorem changed_lf (site : Site) :
    site.template ≠ some (templateInstruction site.registers (!site.newline)) := by
  rw [(print_slot site).2]
  cases site <;> decide

/-- Calls after the two return branches in main. The diagnostic arm
obtains an ExitCode only after the _eprint returned. -/
theorem pinned_exit {f : Files} {p} (pin : load f = some p) :
    (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli16388 (Artifact.rows text)) ∧
    cli16388.blocks[18]?.map Block.terminator = some
      "_0 = <ExitCode as From<u8>>::from(copy _26) -> [return: bb23, unwind unreachable];" ∧
    cli16388.blocks[21]?.map Block.terminator = some
      "_0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];" :=
  ⟨ProcessPin.main_bound pin,rfl,rfl⟩

theorem pinned_policy {f : Files} {p} (pin : load f = some p) :
    (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli16620 (Artifact.rows text)) ∧
    (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli20787 (Artifact.rows text)) ∧
    cli16620.blocks[127]?.map Block.terminator = some
      "_208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];" ∧
    cli16620.blocks[128]?.map Block.terminator = some
      "switchInt(move _208) -> [0: bb130, otherwise: bb129];" ∧
    (cli16620.blocks[129]?.bind fun block => block.statements[1]?) = some
      "_211 = move _212 as u8 (IntToInt);" ∧
    cli20787.blocks[3]?.map Block.terminator = some
      "switchInt(move _6) -> [2: bb7, 3: bb7, otherwise: bb6];" :=
  ⟨ProcessPin.run_bound pin,ProcessPin.policy_bound pin,rfl,rfl,rfl,rfl⟩

end RegexRel.SourceMatch.Emit
