module

public import RegexRel.SourceMatch.Trust.NativeJointStart14
public import RegexRel.SourceMatch.Trust.NativeRootResult14

/-! Select the child by reading the actual byte-backed bump result. Both
children start in the arena containing the consumed receiver. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRoute14

open NativeJointStart14 (Start Fits store atToken)
open NativeRootRoute14 (Program Outcome tag)
open NativeRootEntry14 (expected concatBase Room)
open NativeRepeatClass14 (continueWith)
open NativeRootResult14 (reference inspect)
open MirPaid14 (Meter Exec newCut)
open MirPaidEntry14 (seedCut)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)

variable (im : Program raw manifest) (m : Meter) (addr : Address)
  (frame cap funds : Nat) (p : Policy) (input : String)

def invoke (s : Start) : Exec Outcome :=
  let c := s.root.concat
  if s.token.character = '.' then
    MirPaid14.lift ((NativeConcatPay14.run im.dotSite (concatBase frame) cap s.pool c funds).map Outcome.dot)
  else if s.token.character = '[' then
    continueWith tag (NativeConcatClass14.run im.guardImage.root.concat.parser
      (concatBase frame) cap s.pool c m addr s.pool.u.owners.nextId)
  else MirPaid14.lift none

def run : Except FrontendError (Exec Outcome) :=
  (NativeJointStart14.run im m frame cap p input).map fun start =>
    MirPaid14.bind start (invoke im m addr frame cap funds)

theorem early {halt : Journal.Halt} {paid : List ParserClassTimeline.Cut}
    (denied : im.guardImage.run m cap frame p input = .ok ⟨paid,.error halt⟩) :
    run im m addr frame cap funds p input = .ok ⟨paid,.error halt⟩ := by
  rw [run,NativeJointStart14.run,denied]
  rfl

theorem nesting {fault : FrontendError} (failed : Nesting.scan input = .error fault) :
    run im m addr frame cap funds p input = .error fault := by
  rw [run,NativeJointStart14.run,NativeRootEntryGuard14.scan_stop _ _ _ _ _ _ failed]
  rfl

structure Admission (m : Meter) (frame cap : Nat) (p : Policy) (input : String) : Prop where
  fits : Fits p input
  depth : Nesting.deepest input ≤ 128
  room : Room frame cap
  cursor : input.toList.length ≤ m.limits .cursorCollect
  seed : 1 ≤ m.limits .alternateSeed

variable {m frame cap p input} (h : Admission m frame cap p input)
  {e : Entry} (first : peek input 0 = some e)

include h first

theorem invoke_eq (arm : e.character = '.' ∨ e.character = '[') :
    run im m addr frame cap funds p input =
      .ok ((invoke im m addr frame cap funds (atToken frame p input e)).prepend
        [newCut input,seedCut]) := by
  have hit := (NativeJointStart14.entry im m frame cap p input h.fits h.depth
    h.room h.cursor h.seed first arm).1
  rw [run,hit]
  rfl

theorem on_dot (dot : e.character = '.') :
    run im m addr frame cap funds p input =
      .ok ⟨[newCut input,seedCut],.ok ((NativeConcatPay14.run im.dotSite (concatBase frame)
        cap (store p input) (expected frame p input).concat funds).map Outcome.dot)⟩ := by
  rw [invoke_eq im addr funds h first (.inl dot)]
  unfold invoke
  rw [ite_eq_left (show (atToken frame p input e).token.character = '.' from dot)]
  rfl

theorem on_class (bracket : e.character = '[') :
    run im m addr frame cap funds p input =
      .ok ((continueWith tag (NativeConcatClass14.run im.guardImage.root.concat.parser
        (concatBase frame) cap (store p input) (expected frame p input).concat m addr
        (store p input).u.owners.nextId)).prepend [newCut input,seedCut]) := by
  rw [invoke_eq im addr funds h first (.inr bracket)]
  simp [invoke,atToken,bracket]

theorem dot_payment (dot : e.character = '.') :
    let b := concatBase frame
    let a := store p input
    let c := (expected frame p input).concat
    let cursor := MirCursor14.initial input p
    if NativeConcatPay14.charged cursor ≤ funds then
      NativeConcatPay14.Accepted im.dotSite b cap a c cursor funds
    else NativeConcatPay14.Denied im.dotSite b cap a c cursor funds := by
  have s := NativeJointStart14.linked h.fits h.room first (Or.inl dot)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have width : input.utf8ByteSize < 2^64 := by
    have := NativeRootArena14.bytes input
    have n := h.fits.length
    omega
  exact NativeConcatPay14.execute im.dotSite s.call.room s.call.fresh s.call.ready
    s.call.called s.census live exclusive related width first dot s.dotSpace funds

theorem class_trace (bracket : e.character = '[') :
    (run im m addr frame cap funds p input).map (continueWith (inspect frame p input)) =
      .ok ((continueWith NativeRepeatClassExit14.project (reference im m addr frame p input)).prepend
        [newCut input,seedCut]) := by
  have s := NativeJointStart14.linked h.fits h.room first (Or.inr bracket)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have width : input.utf8ByteSize < 2^64 := by
    have := NativeRootArena14.bytes input
    have n := h.fits.length
    omega
  have same := NativeConcatClassTrace14.trace im.guardImage.root.concat.parser m addr
    (store p input).u.owners.nextId (a := store p input) (e := (expected frame p input).concat)
    s.call s.census live exclusive related width first bracket s.classSpace
  rw [on_class im addr funds h first bracket]
  simp only [Except.map,NativeRootResult14.forget_tag,same]
  rfl

theorem class_equivalent (bracket : e.character = '[') :
    (run im m addr frame cap funds p input).map (continueWith (inspect frame p input)) =
    (NativeRootRoute14.run im m addr frame cap funds p input).map
      (continueWith (inspect frame p input)) := by
  rw [class_trace im addr funds h first bracket,
    NativeRootResult14.class_trace im m addr frame cap funds p input h.depth h.room
      h.cursor h.seed first bracket h.fits.length]

theorem class_returns (bracket : e.character = '[') {paid : List ParserClassTimeline.Cut}
    {out : NativeConcatClass14.Result}
    (ran : run im m addr frame cap funds p input = .ok ⟨paid,.ok (some (.bracket out))⟩) :
    (NativeConcatClass14.arena out).Valid ∧
    NativeHistory14.Future (store p input).u.owners (NativeConcatClass14.arena out).u.owners := by
  have s := NativeJointStart14.linked h.fits h.room first (Or.inr bracket)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have width : input.utf8ByteSize < 2^64 := by
    have := NativeRootArena14.bytes input
    have n := h.fits.length
    omega
  rw [on_class im addr funds h first bracket] at ran
  let res := NativeConcatClass14.run im.guardImage.root.concat.parser (concatBase frame)
    cap (store p input) (expected frame p input).concat m addr (store p input).u.owners.nextId
  have observed := congrArg Journal.Receipt.output (Except.ok.inj ran)
  change (continueWith tag res).output = .ok (some (.bracket out)) at observed
  have child : res.output = .ok (some out) := by
    cases hit : res.output with
    | error halt => simp [continueWith,Except.map,hit] at observed
    | ok val =>
      cases val with
      | none => simp [continueWith,Except.map,hit] at observed
      | some result =>
        simp [continueWith,Except.map,hit,tag] at observed
        rw [observed]
  have restored := NativeConcatClassTrace14.restore im.guardImage.root.concat.parser m addr
    (store p input).u.owners.nextId (a := store p input) (e := (expected frame p input).concat)
    s.call s.census live exclusive related width first bracket s.classSpace child
  exact ⟨restored.1,restored.2.1⟩

end RegexRel.SourceMatch.Trust.NativeJointRoute14
