module

public import RegexRel.SourceMatch.Trust.NativeJointDot14
public import RegexRel.SourceMatch.Trust.NativePaidRepeatExit14
public import RegexRel.SourceMatch.Trust.NativeJointCursor14

/-! Extract the actual denied placement from the paid repetition caller.
All preceding allocations and their still-live bytes are retained in the
checkpoint. The expression vector is untouched at this cut. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointDenied14

open NativePaidRepeat14 (Image image)
open NativeParserStore14 (Physical Arena)
open NativeParserFrame14 (classRoom VacantAbove)
open NativeClassScan14 (InputCell)
open NativePlacementPay14 (Checkpoint)
open NativePlacementPayMeter14 (Receipt Request)
open NativeDotDispatch14 (Call)
open NativeJointDot14 (checkpoint)
open NativePaidDotRoute14 (bumpedCall ReturnedExpr)
open NativeReceiverInit14 (base limit targets)
open NativeJointStart14 (encoding)
open NativeJointCursor14 (Active)
open NativeVecPayStore14 (State)
open NativeRepeatReturn14 (Expr)
open MirBorrow14 (Ref)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

private theorem denied_inside {c : NativeAtomDot14.Caller} {call : Call}
    {funds : Nat} {paid : List Request} {left : Nat} {cut : Checkpoint} {req : Request}
    (stopped : NativePaidDotRoute14.atCall c call funds =
      ⟨paid,left,.error (.denied cut req)⟩) :
    NativePlacementPay14.run c.u c.kept c.limit call.mode call.skip funds =
      ⟨paid,left,.error (.denied cut req)⟩ := by
  generalize step : NativePlacementPay14.run c.u c.kept c.limit call.mode call.skip funds = recpt
  unfold NativePaidDotRoute14.atCall NativePlacementPayMeter14.bind at stopped
  rw [step] at stopped
  obtain ⟨history,balance,result⟩ := recpt
  cases result with
  | error reason => cases stopped; rfl
  | ok ret =>
    cases finish : NativePaidDotRoute14.finish c call ret <;>
      simp [NativePlacementPayMeter14.lift,finish,Receipt.prepend] at stopped

private theorem unfinish {im : Image raw manifest} {b cap : Nat} {a : Arena}
    {stack : Physical} {r : Ref} {call : Call} {rc : Receipt Checkpoint ReturnedExpr}
    {after : InputCell} {paid : List Request} {left : Nat} {cut : Checkpoint} {req : Request}
    (stopped : NativePaidRepeat14.finish im b cap a stack r call rc =
      some (after,⟨paid,left,.error (.denied cut req)⟩)) :
    rc = ⟨paid,left,.error (.denied cut req)⟩ := by
  obtain ⟨history,balance,result⟩ := rc
  cases result with
  | error reason => cases stopped; rfl
  | ok ret =>
    unfold NativePaidRepeat14.finish at stopped
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp stopped
    dsimp only at tail
    split at tail
    · obtain ⟨_,_,resume⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_,_,impossible⟩ := Option.bind_eq_some_iff.mp resume
      cases impossible
    · contradiction


theorem extract (im : Image raw manifest) {b cap : Nat} {a : Arena} {s : Physical}
    {r : Ref} {cell : InputCell} {c : Cursor Policy} {funds : Nat}
    {paid : List Request} {left : Nat} {cut : Checkpoint} {req : Request}
    (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (routed : NativeDotDispatch14.enter (image im).dispatch r cell = some (bumpedCall cell c))
    (stopped : NativePaidRepeat14.run im b cap a s r cell funds =
      some (MirCursorModel14.updated cell c,⟨paid,left,.error (.denied cut req)⟩)) :
    NativePlacementPay14.run a.u a.kept a.limit c.config.alphabet c.config.dotMatchesNewline funds =
      ⟨paid,left,.error (.denied cut req)⟩ := by
  simp only [NativePaidRepeat14.run,NativeParserTransfer14.entry_eq room fresh,
    NativeParserSite14.receiver_eq,NativePaidDotRoute14.run,routed,
    Bind.bind,Option.bind,Pure.pure] at stopped
  have under := unfinish (im := im) (b := b) (cap := cap) (a := a)
    (stack := NativeParserStack14.atomIn b s r) (r := r) (call := bumpedCall cell c)
    (rc := NativePaidDotRoute14.atCall
      (NativeParserStore14.dot a b cap (NativeParserStack14.atomIn b s r)) (bumpedCall cell c) funds)
    (paid := paid) (left := left) (cut := cut) (req := req) (after := MirCursorModel14.updated cell c)
    stopped
  exact denied_inside (c := NativeParserStore14.dot a b cap (NativeParserStack14.atomIn b s r))
    (call := bumpedCall cell c) (funds := funds) under

structure Held (s : State) (xs : List Expr) (c : Cursor Policy) (cut : Checkpoint) : Prop where
  same : NativeCoexist14.Keeps s.arena.limit s.arena.u.bytes (checkpoint cut).bytes
  receiver : NativeReceiverBytesLayout14.Readable (checkpoint cut).bytes base encoding (targets c.input) c
  parts : NativeVecPayBytes14.readItems (checkpoint cut).bytes s.buffer.data s.buffer.length = some xs

theorem retain {s : State} {xs : List Expr} {c : Cursor Policy} {loans generation}
    {cut : Checkpoint} (active : Active s xs c loans generation)
    (frame : NativeCoexist14.Keeps s.arena.limit s.arena.u.bytes (checkpoint cut).bytes) :
    Held s xs c cut := by
  have h := active.shared
  have bound := h.storage.endpoint
  unfold NativeVecPayStore14.Buffer.endpoint at bound
  have len := h.storage.room
  refine ⟨frame,NativeCoexist14.readable h.fits (fun q low => frame q (low.trans_le h.inside))
    h.receiver,?_⟩
  exact (NativeVecPayBytes14.readItems_congr _ s.arena.u.bytes _ _
    (fun q _ hi => frame q (by omega))).trans h.storage.decoded

end RegexRel.SourceMatch.Trust.NativeJointDenied14
