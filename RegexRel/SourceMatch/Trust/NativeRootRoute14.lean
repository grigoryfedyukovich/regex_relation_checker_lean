module

public import RegexRel.SourceMatch.Trust.NativeRootArena14
public import RegexRel.SourceMatch.Trust.NativeRootEntryGuard14

/-! A single entry point for the two supported first-atom routes.
A delimiter, an unrelated arm, a nesting diagnostic, an allocator halt
and a failed defensive check are distinct outcomes. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRootRoute14

open NativeRootEntry14 (expected concatBase Prepared Room)
open NativeRootArena14 (initial)
open NativePaidRepeat14 (Image)
open NativePlacementPayMeter14 (Receipt)
open NativePlacementPay14 (Checkpoint)
open NativeRepeatDot14 (Payload)
open MirPaid14 (Exec Meter lift newCut)
open MirPaidEntry14 (seedCut)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)
open NativeRepeatClass14 (continueWith)

structure Program (raw : ByteArray) (manifest : String) where
  guardImage : NativeRootEntryGuard14.Image raw manifest
  rows : NativePlacementPay14.checked
    ((NativeAtomDot14.growth guardImage.root.concat.parser.atom).calls.raw.capture.image.splitOn "\n") = true

def load (raw : ByteArray) (manifest : String) : Option (Program raw manifest) := do
  let im ← NativeRootEntryGuard14.load raw manifest
  if ok : NativePlacementPay14.checked
      ((NativeAtomDot14.growth im.root.concat.parser.atom).calls.raw.capture.image.splitOn "\n") = true
  then some ⟨im,ok⟩ else none

def Program.dotSite (im : Program raw manifest) : Image raw manifest :=
  ⟨im.guardImage.root.concat.parser,im.rows⟩

abbrev DotReceipt := Receipt Checkpoint (NativeConcatApply14.Step Payload)

inductive Outcome where
  | dot (r : DotReceipt)
  | bracket (out : NativeConcatClass14.Result)
  | other (root : Prepared)

def tag (out : NativeConcatClass14.Result) : Option Outcome := some (.bracket out)

variable (im : Program raw manifest) (m : Meter) (addr : Address) (base cap funds : Nat)
  (p : Policy) (input : String)

def invoke (root : Prepared) : Exec Outcome :=
  let e := root.concat
  MirPaid14.bind (lift (MirBorrow14.read e.cell e.receiver)) fun c =>
    match peek c.input c.pos with
    | none => MirPaid14.pure (.other root)
    | some tok =>
      if tok.character = '.' then
        lift ((NativeConcatPay14.run im.dotSite (concatBase base) cap initial e funds).map Outcome.dot)
      else if tok.character = '[' then
        continueWith tag (NativeConcatClass14.run im.guardImage.root.concat.parser
          (concatBase base) cap initial e m addr initial.u.owners.nextId)
      else MirPaid14.pure (.other root)

def run : Except FrontendError (Exec Outcome) :=
  (im.guardImage.run m cap base p input).map fun root =>
    MirPaid14.bind root (invoke im m addr base cap funds)

theorem nesting {fault : FrontendError} (failed : Nesting.scan input = .error fault) :
    run im m addr base cap funds p input = .error fault := by
  rw [run,NativeRootEntryGuard14.scan_stop _ _ _ _ _ _ failed]
  rfl

theorem cursor_denial (depth : Nesting.deepest input ≤ 128)
    (short : m.limits .cursorCollect < input.toList.length) :
    run im m addr base cap funds p input =
      .ok ⟨[],.error ⟨newCut input,.cursor :: m.parents⟩⟩ := by
  rw [run,NativeRootEntryGuard14.scan_pass _ _ _ _ _ _ depth,
    NativeRootEntry14.cursor_denial _ _ _ _ _ _ short]
  rfl

theorem seed_denial (depth : Nesting.deepest input ≤ 128)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (short : m.limits .alternateSeed = 0) :
    run im m addr base cap funds p input =
      .ok ⟨[newCut input],.error ⟨seedCut,.alternate :: m.parents⟩⟩ := by
  rw [run,NativeRootEntryGuard14.scan_pass _ _ _ _ _ _ depth,
    NativeRootEntry14.seed_denial _ _ _ _ _ _ fits short]
  rfl

theorem enters (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed) :
    run im m addr base cap funds p input =
      .ok ((invoke im m addr base cap funds (expected base p input)).prepend [newCut input,seedCut]) := by
  rw [run,NativeRootEntryGuard14.scan_pass _ _ _ _ _ _ depth,
    NativeRootEntry14.run_exact _ _ room _ _ fits funded]
  simp only [Except.map,MirPaid14.bind_prepend,MirPaid14.pure_bind]

theorem dot_call (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {e : Entry} (first : peek input 0 = some e) (dot : e.character = '.') :
    run im m addr base cap funds p input =
      .ok ⟨[newCut input,seedCut],.ok ((NativeConcatPay14.run im.dotSite (concatBase base)
        cap initial (expected base p input).concat funds).map Outcome.dot)⟩ := by
  obtain ⟨_,live,_⟩ := NativeRootEntry14.receiver_live base p input
  rw [enters im m addr base cap funds p input depth room fits funded]
  simp only [invoke,live,MirPaid14.lift_some,MirCursor14.initial,first,dot,↓reduceIte]
  rfl

theorem class_call (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {e : Entry} (first : peek input 0 = some e) (bracket : e.character = '[') :
    run im m addr base cap funds p input =
      .ok ((continueWith tag (NativeConcatClass14.run im.guardImage.root.concat.parser
        (concatBase base) cap initial (expected base p input).concat m addr initial.u.owners.nextId)).prepend
          [newCut input,seedCut]) := by
  obtain ⟨_,live,_⟩ := NativeRootEntry14.receiver_live base p input
  rw [enters im m addr base cap funds p input depth room fits funded]
  simp [invoke,live,MirCursor14.initial,first,bracket]

end RegexRel.SourceMatch.Trust.NativeRootRoute14
