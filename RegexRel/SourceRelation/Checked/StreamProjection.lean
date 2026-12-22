module

public import RegexRel.SourceRelation.Checked.StreamAgreement

/-! Project the two healthy publications onto one file capacity. Each
image exhausts the capacity independently, even when the marker repair
makes one frame longer. The header is shared and is debited only once. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamEmission

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open CommandDispatch (service)
open InterruptedProcess (Native)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open WritePair (previousIO guardedIO)
open StreamRecord (healthy gate header check)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

open WritePair (visible sample play)
open RouteEnvelope (erase)
open PinTransport (oldPacket extend)

def truncate (k : Nat) (s : Delivery.Seen) : Delivery.Seen :=
  if k < s.out.size then ⟨.abort .otherWrite,s.out.extract 0 k,.empty⟩ else s

def clip (k : Nat) (a : Pair) : Pair := {a with guardedSeen := truncate k a.guardedSeen}

theorem prefix_bytes (k : Nat) (s : Delivery.Seen) :
    (truncate k s).out = s.out.extract 0 k := by
  unfold truncate
  split
  · rfl
  · exact (StreamLimit.whole (Nat.le_of_not_gt ‹_›)).symm

theorem prefix_size (k : Nat) (s : Delivery.Seen) :
    (truncate k s).out.size = min k s.out.size := by
  simp [prefix_bytes]

theorem truncate_twice (j k : Nat) (s : Delivery.Seen) :
    truncate j (truncate k s) = truncate (min j k) s := by
  by_cases cut : k < s.out.size
  · have small := lt_of_le_of_lt (Nat.min_le_right j k) cut
    by_cases js : j < k
    · simp only [truncate,ite_eq_left cut,ite_eq_left small,ByteArray.size_extract,
        Nat.sub_zero,min_eq_left cut.le,ite_eq_left js,ByteArray.extract_extract,Nat.zero_add]
    · simp only [truncate,ite_eq_left cut,ByteArray.size_extract,
        Nat.sub_zero,min_eq_left cut.le,ite_eq_right js,min_eq_right (Nat.le_of_not_gt js)]
  · by_cases le : j ≤ k
    · simp only [truncate,ite_eq_right cut,min_eq_left le]
    · simp only [truncate,ite_eq_right cut,min_eq_right (by omega : k ≤ j),
        ite_eq_right (by omega : ¬j < s.out.size)]

def head (early : Bool) (l : Launch) := if early then l.header else ByteArray.empty

def view (io : Emit.Service) (early : Bool) (l : Launch) (json : Bool) (code : UInt8)
    (b : ByteArray) := visible (sample io l json b) early l code b

theorem uninterrupted (early : Bool) (l : Launch) (json : Bool) (code : UInt8) (b : ByteArray) :
    view Emit.good early l json code b = ⟨.exit code,head early l ++ b,.empty⟩ := by
  rfl

theorem project (early : Bool) (l : Launch) (json : Bool) (code : UInt8) (b : ByteArray)
    (k : Nat) (paid : (head early l).size ≤ k) :
    view (StreamLimit.service k (head early l).size) early l json code b =
      truncate k (view Emit.good early l json code b) := by
  let h := head early l
  let io := StreamLimit.service k h.size
  have header_eq : (if early then (io .header l.header).bytes l.header else ByteArray.empty) = h := by
    cases early with
    | false => rfl
    | true =>
      change l.header.size ≤ k at paid
      change (StreamLimit.send k l.header).bytes l.header = l.header
      rw [(StreamLimit.delivered ..).mpr paid]
      rfl
  have body := StreamLimit.body_bytes json h b k paid
  have success : io (Emit.body json) b = .delivered ↔ (h ++ b).size ≤ k := by
    have q : io (Emit.body json) b = StreamLimit.send (k-h.size) b := by cases json <;> rfl
    rw [q,StreamLimit.delivered,ByteArray.size_append]
    change h.size ≤ k at paid
    omega
  rw [uninterrupted]
  change (⟨WritePair.outcome (io (Emit.body json) b) code,
    (if early then (io .header l.header).bytes l.header else ByteArray.empty) ++
      (io (Emit.body json) b).bytes b,.empty⟩ : Delivery.Seen) =
      truncate k ⟨.exit code,h ++ b,.empty⟩
  rw [header_eq]
  by_cases lt : k < (h ++ b).size
  · have fault := (StreamLimit.report_abort json h b k paid).mpr lt
    change (io (Emit.body json) b).fault = _ at fault
    change h ++ (io (Emit.body json) b).bytes b = _ at body
    simp only [truncate,ite_eq_left lt,WritePair.outcome,fault,body]
  · rw [success.mpr (Nat.le_of_not_gt lt),truncate,ite_eq_right lt]
    rfl

def before (io : Emit.Service) (pin : Canonical.Capture) (lim : Schema.Limits) (early : Bool)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) :=
  IntegratedRoute.result early l io (previousIO io pin lim l p s)

def after (io : Emit.Service) (pin : Canonical.Capture) (lim : Schema.Limits) (early : Bool)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Pair :=
  let next := guardedIO io pin lim l p s
  ⟨next.file, IntegratedRoute.result early l io next, ReceiptDetail.summary l p s⟩

theorem frames (pin : Canonical.Capture) (lim : Schema.Limits) (early : Bool)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) (io : Emit.Service) :
    let d := erase (oldPacket pin lim l p s)
    let opts := (GuardedProcess.config pin l.route d).options
    let render := view io early l opts.json (Publication.code opts d.reply)
    before io pin lim early l p s = render (PairedOutput.oldFrame pin l d) ∧
    (after io pin lim early l p s).guardedSeen = render (GuardedProcess.render pin l.route d) := by
  let d := erase (oldPacket pin lim l p s)
  let opts := (GuardedProcess.config pin l.route d).options
  constructor
  · exact (WritePair.previous_local io early lim l p s).trans
      (play _ early l opts d.reply (PairedOutput.oldFrame pin l d) d)
  · exact (WritePair.guarded_local io early lim l p s).trans
      (play _ early l opts d.reply (GuardedProcess.render pin l.route d)
        (erase (ReceiptDetail.packet pin (extend lim) l p s)))

theorem pair_projection (pin : Canonical.Capture) (lim : Schema.Limits) (early : Bool)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) (k : Nat) (paid : (head early l).size ≤ k) :
    let io := StreamLimit.service k (head early l).size
    before io pin lim early l p s = truncate k (before Emit.good pin lim early l p s) ∧
    after io pin lim early l p s = clip k (after Emit.good pin lim early l p s) := by
  let io := StreamLimit.service k (head early l).size
  obtain ⟨a,b⟩ := frames pin lim early l p s io
  obtain ⟨c,d⟩ := frames pin lim early l p s Emit.good
  constructor
  · rw [a,c]
    exact project _ _ _ _ _ _ paid
  · have e : (after io pin lim early l p s).guardedSeen =
        truncate k (after Emit.good pin lim early l p s).guardedSeen := by
      rw [b,d]
      exact project _ _ _ _ _ _ paid
    exact congrArg (fun o => (⟨(after io pin lim early l p s).guardedFile,
      o, (after io pin lim early l p s).detail⟩ : Pair)) e

end RegexRel.SourceRelation.Checked.StreamEmission
