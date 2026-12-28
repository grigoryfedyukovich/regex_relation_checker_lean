module

public import RegexRel.SourceMatch.Trust.NativeJointPush14
public import RegexRel.SourceMatch.Trust.NativeJointDenied14
public import RegexRel.SourceMatch.Trust.NativeVecPayRoot14
public import RegexRel.SourceMatch.Trust.NativeJointRoute14

/-! The entered dot caller pays for set construction and the parts
append on the same receiver heap. The first refused gate stops the caller. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointPaid14

open NativeJointCursor14 (Active start reattach)
open NativeJointStart14 (advanced atToken)
open NativeJointRoute14 (Admission)
open NativeRootRoute14 (Program)
open NativeRootEntry14 (concatBase expected)
open NativeVecPayStore14 (State withArena request Space)
open NativeVecPayRoot14 (DotReport price)
open NativeVecPayCaller14 (atEntry dot)
open NativeRepeatDot14 (Payload)
open MirPaid14 (Exec Meter lift newCut)
open MirPaidEntry14 (seedCut)
open MatchRelA4Unsupported (FrontendError)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)
open MirCursor14 (initial)

def run (im : Program raw manifest) (m : Meter) (frame cap funds : Nat)
    (p : Policy) (input : String) : Except FrontendError (Exec DotReport) :=
  (NativeJointStart14.run im m frame cap p input).map fun receipt =>
    MirPaid14.bind receipt fun enter =>
      if enter.token.character = '.' then
        lift (atEntry im.guardImage.root.concat (NativeVecPayCaller14.dot im.dotSite) Payload.arena cap (concatBase frame)
          enter.root.concat (.empty enter.pool enter.root.concat.parts.owner) funds)
      else lift none

variable (im : Program raw manifest) {m : Meter} {frame cap : Nat} {p : Policy} {input : String}
  (h : Admission m frame cap p input) {e : Entry} (first : peek input 0 = some e)
  (isDot : e.character = '.')

def Checked (frame cap funds : Nat) (p : Policy) (input : String) (r : DotReport) : Prop :=
  let c := {initial input p with pos := 1}
  let s := start p input
  let loans := (advanced p input).loans
  let b := concatBase frame
  let entry := (expected frame p input).concat
  r.conserves funds ∧
  if funds < price p then
    ∃ cut req, r.outcome = .error (.denied (.inl cut) req) ∧
      req.line = NativePaidRepeatExit14.denialLine p funds ∧ r.remaining < req.bytes ∧
      NativeJointDenied14.Held s [] c cut ∧
      NativePlacementPay14.run s.arena.u s.arena.kept s.arena.limit p.alphabet p.dotMatchesNewline
        funds = ⟨r.accepted,r.remaining,.error (.denied cut req)⟩
  else
    ∃ next : NativeConcatFrame14.Next Payload, ∃ x : NativeRepeatReturn14.Expr, ∃ past,
      let fresh := withArena s next.state.2.arena
      MirBorrow14.read next.state.1 entry.receiver = some c ∧
      Active fresh [] c loans 5 ∧ x.place ∈ fresh.arena.kept ∧
      Space fresh ∧ (request b fresh).bytes = 160 ∧
      NativeJointPush14.Effect b cap entry.stack next fresh [] x c loans 5 past
        (funds-price p) r ∧
      (if funds < price p + 160 then
         ∃ cut req, r.outcome = .error (.denied (.inr cut) req) ∧ req.line = 54537 ∧
          req.bytes = 160 ∧ r.remaining = funds-price p
       else ∃ out, r.outcome = .ok (.appended out) ∧ r.remaining = funds-price p-160 ∧
          Active out.payload.2 [x] c loans 5)

include h first isDot

theorem entered (funds : Nat) :
    run im m frame cap funds p input = .ok ⟨[newCut input,seedCut],.ok
      (atEntry im.guardImage.root.concat (NativeVecPayCaller14.dot im.dotSite) Payload.arena cap (concatBase frame)
        (expected frame p input).concat (start p input) funds)⟩ := by
  rw [run,(NativeJointStart14.entry im m frame cap p input h.fits h.depth h.room h.cursor h.seed
    first (.inl isDot)).1]
  simp only [Except.map,MirPaid14.bind,Journal.Receipt.bind,atToken,isDot,↓reduceIte]
  rfl

set_option maxHeartbeats 800000 in
theorem execute (funds : Nat)
    (plain : NativeConcatApply14.bare {initial input p with pos := 1}) :
    ∃ r, run im m frame cap funds p input = .ok ⟨[newCut input,seedCut],.ok (some r)⟩ ∧
      Checked frame cap funds p input r := by
  rw [entered im h first isDot funds]
  let b := concatBase frame
  let caller := (expected frame p input).concat
  let c := {initial input p with pos := 1}
  let loans := (advanced p input).loans
  let s := start p input
  have active := NativeJointCursor14.initial_active h.fits first
  have valid := active.shared.storage
  have width : input.utf8ByteSize < 2^64 := active.ready.readable.stable.width
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have entry := NativeRootArena14.first h.room p first (Or.inl isDot)
  have space := NativeJointStart14.dot_space h.fits
  by_cases denied : funds < price p
  · obtain ⟨accepted,left,cut,ask,child,line,short,total⟩ := NativePaidRepeatExit14.denied im.dotSite
      entry.room entry.fresh valid.census live exclusive related width first isDot denied space
    have routed := (NativePaidDotRoute14.receiver (im := NativePaidRepeat14.image im.dotSite)
      live exclusive related width first isDot).1
    have original := NativeJointDenied14.extract im.dotSite entry.room entry.fresh routed child
    have keeps := (NativeJointDot14.denied
      (NativePaidDotRoute14.Image.placement (NativePaidRepeat14.image im.dotSite)).returns
      valid.census.heap valid.census.fence space original).1
    have actual : atEntry im.guardImage.root.concat (NativeVecPayCaller14.dot im.dotSite) Payload.arena cap b caller s funds =
        some ⟨accepted,left,.error (.denied (.inl cut) ask)⟩ := by
      have owner : caller.parts.owner = s.buffer.owner := rfl
      change NativePaidRepeat14.run _ (NativeConcatFrame14.childBase b) _ s.arena caller.stack caller.receiver caller.cell _ = _ at child
      have called : caller.block = 9 := entry.called
      simp [atEntry,called,owner,NativeVecPayCaller14.dot,child,NativeVecPayCaller14.resumeChild,
        NativeVecPayCaller14.fromChild]
    rw [actual]
    refine ⟨_,rfl,total,?_⟩
    rw [ite_eq_left denied]
    exact ⟨cut,ask,rfl,line,short,NativeJointDenied14.retain active keeps,original⟩
  · have enough := Nat.le_of_not_gt denied
    obtain ⟨ret,next,past,ran,conserved,read,_,fitted,resident,bound,carries,_⟩ :=
      NativeVecPayRoute14.dot_funded im.guardImage.root.concat im.dotSite (s := s) (items := [])
        entry.room entry.fresh entry.ready entry.called rfl valid live exclusive related width
        first isDot plain enough space (show 3 + 4 ≤ 2^64 by decide)
    let x := NativeRepeatDot14.span (initial input p) ret
    let fresh := withArena s next.state.2.arena
    let left := funds-price p
    have linked : Active fresh [] c loans 5 :=
      reattach active (NativeJointHeap14.extend active.shared carries)
    have bounded : fresh.arena.limit < 2^63 := by rw [bound]; exact space
    have placement : Space fresh := by
      refine ⟨(show 160 < 2^63 by decide),?_⟩
      change 8 * max 1 ((fresh.arena.limit + 7) / 8) + 160 ≤ 2^64
      omega
    have debit : (request b fresh).bytes = 160 := rfl
    have full : ¬fresh.buffer.length < fresh.buffer.capacity := Nat.lt_irrefl 0
    have commit := NativeJointPush14.commit NativePlacementPay14.Checkpoint next linked fitted
      (by simp) resident entry.room entry.ready entry.fresh past left
    rw [ran]
    refine ⟨_,rfl,conserved,?_⟩
    rw [ite_eq_right denied]
    refine ⟨next,x,past,read,linked,resident,placement,debit,commit,?_⟩
    by_cases low : funds < price p + 160
    · have unpaid : ¬(request b fresh).bytes ≤ left := by rw [debit]; unfold left; omega
      erw [ite_eq_left low,NativeVecPayRoute14.quote,ite_eq_right full,ite_eq_right unpaid]
      exact ⟨_,_,rfl,rfl,debit,rfl⟩
    · have paid : (request b fresh).bytes ≤ left := by rw [debit]; unfold left; omega
      erw [ite_eq_right low,NativeVecPayRoute14.quote,ite_eq_right full,ite_eq_left paid,ite_eq_left placement]
      have grown := NativeJointHeap14.grow linked.shared rfl fitted placement (by simp) resident
      exact ⟨_,rfl,rfl,reattach linked grown⟩

end RegexRel.SourceMatch.Trust.NativeJointPaid14
