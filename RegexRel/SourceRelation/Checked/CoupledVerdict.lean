module

public import RegexRel.SourceRelation.Checked.CoupledLimits
public import RegexRel.SourceRelation.Checked.PredecessorReceipt

/-! The two input files have independent stdout devices, thread IDs and
receipt encodings. Recover a single clocked run on the original operands
and characterize the first failed frame of each publication. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Coupled

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open InterruptedProcess (Native observe)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open StreamRecord (healthy header)
open StreamEmission (full full_iff healthy_shape)

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384


variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {z : Other} {c : Report} {k : Nat}

open StreamLimit (writeAll)
open StreamReceiver (extract)
open RustSearchWitness (encode)
open Decisions (Meaning)
open RelationModel (Fit)

def Delivered (h body : ByteArray) (k : Nat) (actual : Native) : Prop :=
  (writeAll k [h,body]).bytes = actual.out ∧
  (writeAll k [h,body]).failedAt = (if actual.status = -6 then some 1 else none) ∧
  (actual.status = -6 → ∃ t, StreamCapture.recover actual = some (.stdout t) ∧
    actual = StreamEmission.signal (h ++ body) k t)

theorem Written.frames {n u : Native} {h body : ByteArray} (w : Written n u k)
    (ok : 0 ≤ n.status) (shape : n.out = h ++ body) (paid : h.size ≤ k) :
    Delivered h body k u := by
  refine ⟨?_,?_,?_⟩
  · rw [StreamLimit.visible,w.prefix,shape]
    simp [StreamLimit.flatten]
  · simp only [StreamLimit.two_frames,ite_eq_right (Nat.not_lt.mpr paid),(w.status ok).1,shape,ByteArray.size_append]
  · intro cut
    obtain ⟨t,hook,value,_⟩ := w.hook ok cut
    exact ⟨t,hook,by rw [← shape]; exact value⟩

theorem both_writes (ok : check program help x z a = some (.report c)) :
    ∃ left right, let h := header program x
                  c.original.out = h ++ left ∧ c.guarded.out = h ++ right ∧
                  ∀ j, c.quota.admits j →
                    Delivered h left j x.native ∧ Delivered h right j z.native := by
  obtain ⟨_,_,_,⟨s,whole,g⟩,_⟩ := (smallest program help ok).1
  obtain ⟨lo,hi,_,n,m,_⟩ := common_status program help whole g
  obtain ⟨code,left,right,one,two⟩ := healthy_shape program ((full_iff program help).mp whole).2.1
  rw [one] at n
  rw [two] at m
  refine ⟨left,right,n,m,fun j adm => ?_⟩
  obtain ⟨paid,_,_,_,l,r⟩ := ((sound program help ok).2 j).mpr adm
  exact ⟨l.frames lo n paid,r.frames hi m paid⟩

theorem header_writes (ok : check program help x z a = some (.header k)) (left right : ByteArray) :
    let h := header program x
    writeAll k [h,left] = ⟨x.native.out,some 0⟩ ∧
    writeAll k [h,right] = ⟨z.native.out,some 0⟩ := by
  obtain ⟨_,_,_,_,cut,out,eq,_⟩ := header_erases program help ok
  simp [writeAll,Nat.not_le.mpr cut,eq,out]

/-- The certificate on an interrupted original is exactly the one that
the one-image inverse returns. Agreement does not rely on observing a
witness character or on the other image completing. -/
theorem original_inverse (ok : check program help x z a = some (.report c))
    (bad : x.native.status = -6) :
    StreamEmission.expand program help x a = some (c.original,c.pair) := by
  obtain ⟨paid,_,_,⟨s,whole,g⟩,l,_⟩ := (smallest program help ok).1
  have lo := (common_status program help whole g).1
  obtain ⟨t,hook,same,_⟩ := l.hook lo bad
  obtain ⟨_,pos,lt,_⟩ := (StreamCapture.stdout_iff ..).mp hook
  have short := (l.status lo).1.mp bad
  have ready : (header program {x with native := c.original}).size ≤ c.quota.first := paid
  have made := (StreamEmission.emit_iff program help (x := {x with native := c.original})
    (a := a) (k := c.quota.first) (t := t) (y := x)
    (r := .main (StreamEmission.truncate c.quota.first s)
      (.report (StreamEmission.clip c.quota.first c.pair)))).mpr
    ⟨pos,lt,short,s,c.pair,whole,by
      rw [StreamEmission.sampleInput,ite_eq_right (Nat.not_lt.mpr ready)]
      change { x with native := StreamEmission.signal c.original.out c.quota.first t } = x
      rw [← same], by rw [StreamEmission.result,ite_eq_right (Nat.not_lt.mpr ready)]⟩
  exact (StreamEmission.expand_iff program help).mpr ⟨_,_,_,_,_,whole,made⟩

/-- One replay backs both clock inputs, the checked predecessor walk,
validation against the original operands, minimality and exact stops. -/
theorem meaning (ok : check program help x z a = some (.report c)) :
    ∃ file rows l p s, x.clock = ClockWire.encode rows ∧ z.clock = ClockWire.encode rows ∧
      x.wire = some file ∧ z.wire = some c.pair.guardedFile ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      let cfg := l.route.val.cfg
      let meaning := Meaning cfg.policy l.route.val.fields.request
      let ready := Fit p.graphs.profile cfg.cap.toNat cfg.deadline.toNat pk.clock.clock
      let d := c.pair.detail
      PredecessorArray.Precise program.base.base.path cfg.cap.toNat s.timed.worker ∧
      PredecessorArray.validate program.base.base.original program.base.base.path
        p.graphs cfg.cap.toNat s.timed.worker = some (.ok pk.result.reply) ∧
      (∀ room bytes tag, extract room d = some (bytes,tag) ↔
        ∃ w, (pk.result.reply.witness = some (encode w) ∧ pk.result.reply.relation = some tag) ∧
          (ready ∧ meaning (.found w tag)) ∧
          bytes = (encode w).toUTF8 ∧ (encode w).utf8ByteSize ≤ room) ∧
      (d.phase = .exhausted ↔ ready ∧ meaning .exhausted) ∧
      (ReceiptDetail.late d.phase = true →
        0 < d.polls ∧ d.lastMs = some (pk.clock.clock (d.polls - 1)) ∧
        (∀ i, i + 1 < d.polls → pk.clock.clock i < cfg.deadline.toNat) ∧
        cfg.deadline.toNat ≤ pk.clock.clock (d.polls - 1)) ∧
      (ReceiptDetail.full d.phase = true →
        d.nodes = cfg.cap.toNat ∧ d.visited = cfg.cap.toNat + 1 ∧
        (∀ i, i < d.polls → pk.clock.clock i < cfg.deadline.toNat) ∧
        ∃ parent later, d.phase = .refusal parent later) := by
  obtain ⟨_,report⟩ := (report_iff program help).mp ok
  obtain ⟨_,same,obs,good,wire,_⟩ := (read_iff program).mp report
  obtain ⟨file,rows,l,p,s,clock,present,replay,path,valid,found,lang⟩ :=
    PredecessorArray.healthy program good
  refine ⟨file,rows,l,p,s,clock,same.trans clock,present,wire,replay,path,valid,fun room bytes tag => ?_,
    Decisions.classify_iff.symm.trans (lang.findings.decision .exhausted),
    lang.findings.firstLate,lang.findings.capacityCut⟩
  rw [StreamReceiver.extract_iff]
  refine exists_congr fun w => ?_
  rw [found w tag,← lang.findings.decision (.found w tag),Decisions.classify_iff]
  simp [Decisions.Claim.phase]

end RegexRel.SourceRelation.Checked.Coupled
