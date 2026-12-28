module

public import RegexRel.SourceMatch.Trust.NativeJointClassPay14
public import RegexRel.SourceMatch.Trust.NativeJointHalt14

/-! Begin the class transaction with the guarded input. The typed
reference selects the returned native class and its actual byte-backed
intervals. A journal halt admits no vector operation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointClassRoot14

open NativeJointClassPay14 (Result Payment EntryValid)
open NativeJointClassSync14 (Joint Synced)
open NativeJointCursor14 (start Active)
open NativeJointStart14 (advanced store)
open NativeJointRoute14 (Admission)
open NativeRootRoute14 (Program)
open NativeRootEntry14 (expected concatBase)
open NativeRootResult14 (reference)
open NativeRepeatClass14 (rawRun span)
open NativeConcatFrame14 (childBase)
open NativeClassEnd14 (view View ReturnedClass)
open MirPaid14 (Exec Meter newCut)
open MirPaidEntry14 (seedCut)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open RustParserStream (Entry peek)
open MirCursor14 (initial)
open RegexSourceLanguage (Policy)

private theorem invert (x : Exec ReturnedClass) {paid : List ParserClassTimeline.Cut} {v : View}
    (obs : MirPaid14.bind x view = ⟨paid,.ok (some (.ok v))⟩) :
    ∃ d, x = ⟨paid,.ok (some (.ok v.last v.stop d))⟩ ∧ d.out.state.read d.result = some v.rows := by
  obtain ⟨cuts,status⟩ := x
  cases status with
  | error => cases obs
  | ok maybe =>
    cases maybe with
    | none => cases obs
    | some val =>
      cases val with
      | error => cases obs
      | ok last stop d =>
        change (view (.ok last stop d)).prepend cuts = _ at obs
        rw [view,NativeClassCompare14.observe] at obs
        cases rd : d.out.state.read d.result with
        | none => rw [rd] at obs; cases obs
        | some words =>
          rw [rd] at obs
          change (⟨cuts ++ [],.ok (some (.ok ⟨last,stop,words⟩))⟩ : Exec (ParserSites.Result View)) = _ at obs
          rw [List.append_nil] at obs
          cases obs
          exact ⟨d,rfl,rd⟩

def run (im : Program raw manifest) (m : Meter) (addr : Address) (frame cap funds : Nat)
    (p : Policy) (input : String) : Except FrontendError (Exec Result) :=
  (NativeJointStart14.run im m frame cap p input).map fun receipt =>
    MirPaid14.bind receipt fun enter =>
      if enter.token.character = '[' then
        NativeJointClassPay14.run im.guardImage.root.concat m addr enter.pool.u.owners.nextId
          (concatBase frame) cap funds enter.root.concat
          (.empty enter.pool enter.root.concat.parts.owner) enter.receiver.loans
      else MirPaid14.lift none

variable (im : Program raw manifest) (addr : Address) {m : Meter} {frame cap : Nat}
    {p : Policy} {input : String}

def rawClass (m : Meter) (frame cap : Nat) (p : Policy) (input : String) :=
  let root := (expected frame p input).concat
  let a := store p input
  rawRun im.guardImage.root.concat.parser (childBase (concatBase frame)) cap a m addr
    a.u.owners.nextId root.stack root.receiver root.cell (initial input p)

variable (h : Admission m frame cap p input) {e : Entry}
    (first : peek input 0 = some e) (bracket : e.character = '[')
include h first bracket

theorem valid :
    EntryValid (concatBase frame) cap (expected frame p input).concat (start p input) []
      (initial input p) (advanced p input).loans 5 := by
  have entry := NativeRootArena14.first h.room p first (.inr bracket)
  obtain ⟨_,live,exclusive,_⟩ := NativeRootEntry14.receiver_live frame p input
  refine ⟨entry.room,entry.fresh,entry.ready,entry.called,rfl,
    NativeJointCursor14.initial_active h.fits first,live,exclusive,
    NativeJointStart14.class_space h.fits,?_⟩
  change 3+1+5*(input.toList.length+1)+2 < 2^64
  have len := h.fits.length
  omega

theorem entered (funds : Nat) :
    run im m addr frame cap funds p input = .ok
      ((NativeJointClassPay14.run im.guardImage.root.concat m addr (store p input).u.owners.nextId
        (concatBase frame) cap funds (expected frame p input).concat (start p input)
        (advanced p input).loans).prepend [newCut input,seedCut]) := by
  rw [run,(NativeJointStart14.entry im m frame cap p input h.fits h.depth h.room h.cursor h.seed
    first (.inr bracket)).1]
  simp only [Except.map,MirPaid14.bind,Journal.Receipt.bind,NativeJointStart14.atToken,
    bracket,↓reduceIte]
  rfl

theorem reference_eq :
    MirPaid14.bind (rawClass im addr m frame cap p input) view = reference im m addr frame p input := by
  have v := valid h first bracket
  have r := v.active.ready.readable.stable
  exact (NativeRepeatClass14.execution im.guardImage.root.concat.parser m addr
    (store p input).u.owners.nextId v.room v.free v.active.shared.storage.census v.live v.exclusive
    r.stream r.width first bracket v.space).2.1

theorem refusal {paid : List ParserClassTimeline.Cut} {halt : Journal.Halt}
    (failed : rawClass im addr m frame cap p input = ⟨paid,.error halt⟩) (funds : Nat) :
    run im m addr frame cap funds p input = .ok ⟨[newCut input,seedCut] ++ paid,.error halt⟩ := by
  have refused := NativeJointClassPay14.refused im.guardImage.root.concat m addr
    (store p input).u.owners.nextId (valid h first bracket) first bracket failed funds
  rw [entered im addr h first bracket funds,refused]
  rfl

theorem typed {paid : List ParserClassTimeline.Cut} {v : View}
    (value : reference im m addr frame p input = ⟨paid,.ok (some (.ok v))⟩) :
    ∃ d, rawClass im addr m frame cap p input = ⟨paid,.ok (some (.ok v.last v.stop d))⟩ ∧
      d.out.state.read d.result = some v.rows :=
  invert _ ((reference_eq im addr h first bracket).trans value)

set_option maxHeartbeats 800000 in
theorem delivery {paid : List ParserClassTimeline.Cut} {v : View}
    (value : reference im m addr frame p input = ⟨paid,.ok (some (.ok v))⟩)
    (plain : NativeConcatApply14.bare {initial input p with pos := v.stop}) (funds : Nat) :
    let b := concatBase frame
    let entry := (expected frame p input).concat
    ∃ d : NativeClassDeliver14.Delivered, ∃ j : Joint, ∃ r : Payment,
      let x := span (initial input p) v.stop d
      run im m addr frame cap funds p input =
        .ok ⟨[newCut input,seedCut] ++ paid,.ok (some (.returned j.loans r))⟩ ∧
      rawClass im addr m frame cap p input = ⟨paid,.ok (some (.ok v.last v.stop d))⟩ ∧
      d.out.state.read d.result = some v.rows ∧
      Synced (childBase b) cap entry (start p input) [] (initial input p) 5 v.stop x j ∧
      r = NativeVecPayCaller14.liftPush [] (NativeVecPayRoute14.quote b entry.stack j.next x
        j.storage [] funds) ∧ r.conserves funds ∧
      NativeJointPush14.Effect b cap entry.stack j.next j.storage [] x {initial input p with pos := v.stop}
        j.loans (5+(v.stop-1)) [] funds r ∧
      j.storage.arena.u.read x.place = some v.rows ∧ j.storage.arena.u.owners = d.out.state.owners := by
  obtain ⟨d,ran,rows⟩ := typed im addr h first bracket value
  obtain ⟨j,r,done,linked,eq,paidParts,effect,reads,registry⟩ := NativeJointClassPay14.success
    im.guardImage.root.concat m addr (store p input).u.owners.nextId (valid h first bracket)
    first bracket ran plain funds
  refine ⟨d,j,r,?_,ran,rows,linked,eq,paidParts,effect,(reads d.result).trans rows,registry⟩
  rw [entered im addr h first bracket funds,done]
  rfl

end RegexRel.SourceMatch.Trust.NativeJointClassRoot14
