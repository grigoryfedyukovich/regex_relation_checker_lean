module

public import RegexRel.SourceMatch.Trust.NativeRootRoute14

/-! The initial dot balance and the typed class receipt are different
measures. The root execution carries each to its own observation point. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRootResult14

open NativeRootEntry14 (expected concatBase Room)
open NativeRootRoute14 (Program Outcome run tag)
open NativeRootArena14 (initial first valid)
open NativeRepeatClass14 (continueWith)
open NativeRepeatClassExit14 (Observation project)
open NativeConcatPay14 (Accepted Denied)
open MirPaid14 (Exec Meter newCut)
open MirPaidEntry14 (seedCut)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

def inspect (base : Nat) (p : Policy) (input : String) : Outcome → Option Observation
  | .bracket out => NativeConcatClass14.inspect (concatBase base) (expected base p input).concat out
  | _ => none

theorem forget_tag (base : Nat) (p : Policy) (input : String) (x : Exec NativeConcatClass14.Result) :
    continueWith (inspect base p input) ((continueWith tag x).prepend [newCut input,seedCut]) =
    (continueWith (NativeConcatClass14.inspect (concatBase base) (expected base p input).concat) x).prepend
      [newCut input,seedCut] := by
  rcases x with ⟨paid,halt|out⟩
  · rfl
  cases out <;> rfl

variable (im : Program raw manifest) (m : Meter) (addr : Address) (base cap funds : Nat)
  (p : Policy) (input : String)

def reference :=
  NativeClassParser14.reference im.guardImage.root.concat.parser.atom.parser.cls.parser
    m addr (expected base p input).concat.receiver 0 initial.u.owners.nextId
    (MirCursorModel14.updated (expected base p input).concat.cell (MirCursor14.initial input p))
    p.alphabet

theorem class_trace (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {tok : Entry} (found : peek input 0 = some tok) (bracket : tok.character = '[')
    (bound : input.toList.length ≤ 16378) :
    (run im m addr base cap funds p input).map (continueWith (inspect base p input)) =
      .ok ((continueWith project (reference im m addr base p input)).prepend [newCut input,seedCut]) := by
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live base p input
  have ready := first room p found (Or.inr bracket)
  have width : input.utf8ByteSize < 2^64 := by
    have bytes := NativeRootArena14.bytes input
    omega
  have same := NativeConcatClassTrace14.trace im.guardImage.root.concat.parser m addr
    initial.u.owners.nextId ready valid live exclusive related width found bracket
    ((NativeRootArena14.class_bound _).mpr bound)
  rw [NativeRootRoute14.class_call im m addr base cap funds p input depth room fits funded found bracket]
  simp only [Except.map,forget_tag,same]
  rfl

theorem dot_exit (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {tok : Entry} (found : peek input 0 = some tok) (dot : tok.character = '.')
    (width : input.utf8ByteSize < 2^64) :
    ∃ receipt, run im m addr base cap funds p input =
      .ok ⟨[newCut input,seedCut],.ok (some (.dot receipt))⟩ ∧
    (if NativePaidDotRoute14.price p.alphabet p.dotMatchesNewline ≤ funds then
      ∃ next, receipt.outcome = .ok next ∧
        receipt.remaining = funds-NativePaidDotRoute14.price p.alphabet p.dotMatchesNewline ∧
        (NativeConcatPay14.payloadOf next).arena.Valid ∧
        (NativeConcatPay14.payloadOf next).remaining = receipt.remaining
    else ∃ pending request, receipt.outcome = .error (.denied pending request) ∧
      request.line = NativePaidRepeatExit14.denialLine p funds ∧
      receipt.remaining < request.bytes ∧
      receipt.remaining + (receipt.accepted.map NativePlacementPayMeter14.Request.bytes).sum = funds) := by
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live base p input
  have h := first room p found (Or.inl dot)
  have exactRun := NativeConcatPay14.execute im.dotSite h.room h.fresh h.ready h.called valid
    live exclusive related width found dot (NativeRootArena14.dot_room p) funds
  rw [NativeRootRoute14.dot_call im m addr base cap funds p input depth room fits funded found dot]
  by_cases enough : NativePaidDotRoute14.price p.alphabet p.dotMatchesNewline ≤ funds
  · rw [ite_eq_left (show NativeConcatPay14.charged (MirCursor14.initial input p) ≤ funds from enough)] at exactRun
    obtain ⟨requests,step,ret,ran,census,data,_⟩ := exactRun
    rw [ran]
    refine ⟨_,rfl,?_⟩
    rw [ite_eq_left enough]
    exact ⟨step,rfl,rfl,census,by rw [data];rfl⟩
  · rw [ite_eq_right (show ¬ NativeConcatPay14.charged (MirCursor14.initial input p) ≤ funds from enough)] at exactRun
    obtain ⟨paid,left,checkpoint,request,ran,site,short,debits⟩ := exactRun
    rw [ran]
    refine ⟨_,rfl,?_⟩
    rw [ite_eq_right enough]
    exact ⟨checkpoint,request,rfl,site,short,debits⟩

end RegexRel.SourceMatch.Trust.NativeRootResult14
