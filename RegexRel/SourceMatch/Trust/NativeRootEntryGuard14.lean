module

public import RegexRel.SourceMatch.Trust.NativeRootEntry14
public import RegexRel.SourceMatch.Trust.NestingScan

/-! The public wrapper's checked nesting scan gates the paid inner
entry. A diagnostic from the scan occurs before any cursor or seed cut. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRootEntryGuard14

open NativeRootEntry14 (Prepared)
open MirPaid14 (Exec Meter)
open MatchRelA4Unsupported (FrontendError)
open RegexSourceLanguage (Policy)

structure Image (raw : ByteArray) (manifest : String) where
  root : NativeRootEntry14.Image raw manifest
  scan : NestingScan.Program (NativeParserSite14.lines root.concat.parser.atom)

def bindRoot (root : NativeRootEntry14.Image raw manifest) : Option (Image raw manifest) := do
  let scan ← NestingScan.decode (NativeParserSite14.lines root.concat.parser.atom)
  return ⟨root,scan⟩

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) :=
  (NativeRootEntry14.load raw manifest).bind bindRoot

def Image.run (im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy)
    (input : String) : Except FrontendError (Exec Prepared) :=
  match im.scan.run input with
  | .error e => .error e
  | .ok () => .ok (im.root.run m cap base p input)

theorem scan_stop (im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy)
    (input : String) {e : FrontendError} (failed : Nesting.scan input = .error e) :
    im.run m cap base p input = .error e := by
  simp [Image.run,im.scan.run_eq,failed]

theorem scan_pass (im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy)
    (input : String) (accepted : Nesting.deepest input ≤ 128) :
    im.run m cap base p input = .ok (im.root.run m cap base p input) := by
  simp [Image.run,(im.scan.accepts_iff input).mpr accepted]

end RegexRel.SourceMatch.Trust.NativeRootEntryGuard14
