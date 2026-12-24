module

public import RegexRel.SourceRelation.Checked.Command42
public import RegexRel.SourceMatch.Fix04.Emission

/-! Load the source and both relocated images once. A record contains no
function, lookup oracle or supplied certificate. The two images come from
the checked raw emissions. The third emission is supplementary evidence. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Record

open SourceMatch
open PublicPin.Digest (Value sha256)
open Fix04.Emission (identity)

def inlineDigest : Value :=
  #[0x31b46de2,0xa610a60a,0xd6717eb6,0x0930bea2,0x01856aaa,0x15e540b7,0xe45a6bdb,0x6bc6aef1]

abbrev Digests := List (String × Value)

def manifest : Digests :=
  [("pin.mir",(identity .library).2),("cli.mir",(identity .command).2),
   ("inline.mir",inlineDigest)] ++
  Fix04.PublicPin.files.map (fun a => (a.name,a.digest)) ++
  (Fix04.BuiltinPin.files.map (fun a => (a.name,a.digest))).filter
    (fun a => !(Fix04.PublicPin.files.any (fun b => b.name == a.1)))

structure Files where
  pin : Canonical.Capture
  cert : Command42.Certificate pin
  library : ByteArray
  command : ByteArray
  supplementary : ByteArray
  libLayout : String
  cliLayout : String
  lib : Fix04.Emission.Certificate .library library libLayout
  cli : Fix04.Emission.Certificate .command command cliLayout
  libLink : pin.mir = lib.image
  cliLink : pin.files.builtin.publicFiles.cli = cli.image.toUTF8
  inlineSize : supplementary.size = 7933096
  inlineHash : sha256 supplementary = inlineDigest

/-- Input image fields are overwritten with the outputs of relocation. -/
def load (sources : ProcessPin.Files) (library command supplementary : ByteArray)
    (libLayout cliLayout : String) : Option Files := do
  let lib ← Fix04.Emission.load .library library libLayout
  let cli ← Fix04.Emission.load .command command cliLayout
  let f := { sources with builtin.publicFiles.nfa.mir := lib.image.toUTF8, builtin.publicFiles.cli := cli.image.toUTF8 }
  match loaded : Fix04.ProcessPin.load f with
  | none => none
  | some lookup =>
    if checked : SourceRelation.Pin.check lib.image = true then
      let pin : Canonical.Capture := ⟨f,lib.image,lookup,loaded,rfl,checked⟩
      let cert ← Command42.certify pin
      if len : supplementary.size = 7933096 then
        if digest : sha256 supplementary = inlineDigest then
          return ⟨pin,cert,library,command,supplementary,libLayout,cliLayout,lib,cli,rfl,rfl,len,digest⟩
        else none
      else none
    else none

def Bound (f : Files) : Prop :=
  sha256 f.library = (identity .library).2 ∧ sha256 f.command = (identity .command).2 ∧
  sha256 f.supplementary = inlineDigest ∧
  f.pin.mir = f.lib.image ∧ f.cert.relation.command.trace.cli.toUTF8 = f.cli.image.toUTF8 ∧
  (∀ a ∈ Fix04.PublicPin.files, sha256 (a.read f.pin.files.builtin.publicFiles) = a.digest) ∧
  (∀ a ∈ Fix04.BuiltinPin.files, sha256 (a.read f.pin.files.builtin) = a.digest)

theorem files_bound (f : Files) : Bound f := by
  have verified := (Fix04.BuiltinPin.load_iff.mp (Fix04.ProcessPin.load_iff.mp f.pin.loaded).2).1
  simp only [Fix04.BuiltinPin.verify, Bool.and_eq_true, List.all_eq_true] at verified
  refine ⟨f.lib.digest,f.cli.digest,f.inlineHash,f.libLink,
    (Command42.capture f.cert).2.2.1.symm.trans f.cliLink,?_,?_⟩
  · exact fun _ mem => (Fix04.PublicPin.file_bound
      (Fix04.ProcessPin.public_bound f.pin.loaded) mem).2
  · exact fun a mem => (BuiltinPin.File.check_iff.mp (verified.2 a mem)).2.2

end RegexRel.SourceRelation.Checked.Record
