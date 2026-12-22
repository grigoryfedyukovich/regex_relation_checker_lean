module

public import RegexRel.SourceRelation.Checked.StreamAgreement

/-! Compute witness bytes when publication stopped before the witness
was observable. The output file capacity and the separate recovery
capacity refer to different buffers. A refusal, deadline or exhaustive
answer is never reclassified as a witness. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamReceiver

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open RustSearchFound (RelationTag)
open RustSearchWitness (encode)
open Decisions (classify Claim Meaning)
open RelationModel (Fit)
open ReceiptDetail (Detail)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def extract (room : Nat) (d : Detail) : Option (ByteArray × RelationTag) := do
  let some (.found word tag) := classify d.phase | none
  let b ← WitnessBytes.collect room word
  return (b,tag)

theorem extract_iff {room : Nat} {d : Detail} {b : ByteArray} {tag : RelationTag} :
    extract room d = some (b,tag) ↔
    ∃ w, classify d.phase = some (.found w tag) ∧
      b = (encode w).toUTF8 ∧ (encode w).utf8ByteSize ≤ room := by
  unfold extract
  cases h : classify d.phase with
  | none => simp
  | some claim =>
    cases claim with
    | exhausted => simp
    | found w t =>
      by_cases fits : (encode w).utf8ByteSize ≤ room
      · simp [WitnessBytes.collect_exact,fits]
        grind
      · simp [WitnessBytes.collect_exact,fits]

theorem stopped {d : Detail} (unresolved :
    ReceiptDetail.late d.phase = true ∨ ReceiptDetail.full d.phase = true ∨ d.phase = .exhausted)
    (room : Nat) : extract room d = none := by
  cases phase : d.phase <;> simp_all [ReceiptDetail.late,ReceiptDetail.full,extract,classify]

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}

theorem callers (ok : StreamRecord.check program help x a = some (.main obs (.report ans))) :
    ∃ file rows l p s,
      x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      let ctx := CheckedReceipts.context pin l.route p.input pk
      (∀ viaCLI, DispatchRoute.run ctx pg.guarded.image program.base.dispatch
        program.base.base.original viaCLI l.route.val.fields.request =
        some (.success pk.result.reply)) ∧
      WitnessBytes.validate program.base.base.original program.base.base.path p.graphs
        l.route.val.cfg.cap.toNat s.timed.worker = some (.ok pk.result.reply) ∧
      (∀ w t, (pk.result.reply.witness = some (encode w) ∧ pk.result.reply.relation = some t) ↔
        classify ans.detail.phase = some (.found w t)) ∧
      ReportLanguages.Returned program.base x.lim ans l p s := by
  obtain ⟨_,_,rows,file,l,p,s,_,wire,_,clock,ran,lang,_⟩ :=
    StreamRecord.report_evidence program help ok
  refine ⟨file,rows,l,p,s,clock,wire,ran,lang.callers,lang.witnessBytes.2,fun w t => ?_,lang⟩
  exact (lang.findings.witness w t).trans (lang.findings.decision (.found w t)).symm

theorem original_bytes (ok : StreamRecord.check program help x a = some (.main obs (.report ans))) :
    ∃ file rows l p s,
      x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      WitnessBytes.validate program.base.base.original program.base.base.path p.graphs
        l.route.val.cfg.cap.toNat s.timed.worker = some (.ok pk.result.reply) ∧
      ∀ room b tag, extract room ans.detail = some (b,tag) ↔
        ∃ w, pk.result.reply.witness = some (encode w) ∧ pk.result.reply.relation = some tag ∧
          b = (encode w).toUTF8 ∧ (encode w).utf8ByteSize ≤ room := by
  obtain ⟨file,rows,l,p,s,clock,wire,ran,_,val,found,_⟩ := callers program help ok
  refine ⟨file,rows,l,p,s,clock,wire,ran,val,fun room b tag => ?_⟩
  rw [extract_iff]
  exact exists_congr fun w => by rw [← found w tag,and_assoc]

/-- One source interpretation simultaneously accounts for successful
bounded recovery, exhaustive negatives, and both kinds of stop. -/
theorem command_semantics
    (ok : StreamRecord.check program help x a = some (.main obs (.report ans))) :
    ∃ file rows l p s,
      x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      let cfg := l.route.val.cfg
      let meaning := Meaning cfg.policy l.route.val.fields.request
      let ready := Fit p.graphs.profile cfg.cap.toNat cfg.deadline.toNat pk.clock.clock
      let d := ans.detail
      (∀ room b tag, extract room d = some (b,tag) ↔
        ∃ w, (ready ∧ meaning (.found w tag)) ∧
          b = (encode w).toUTF8 ∧ (encode w).utf8ByteSize ≤ room) ∧
      (d.phase = .exhausted ↔ ready ∧ meaning .exhausted) ∧
      (ReceiptDetail.late d.phase = true →
        0 < d.polls ∧ d.lastMs = some (pk.clock.clock (d.polls - 1)) ∧
        (∀ i, i + 1 < d.polls → pk.clock.clock i < cfg.deadline.toNat) ∧
        cfg.deadline.toNat ≤ pk.clock.clock (d.polls - 1)) ∧
      (ReceiptDetail.full d.phase = true →
        d.nodes = cfg.cap.toNat ∧ d.visited = cfg.cap.toNat + 1 ∧
        (∀ i, i < d.polls → pk.clock.clock i < cfg.deadline.toNat) ∧
        ∃ parent later, d.phase = .refusal parent later) := by
  obtain ⟨file,rows,l,p,s,clock,wire,ran,_,_,_,lang⟩ := callers program help ok
  refine ⟨file,rows,l,p,s,clock,wire,ran,fun room b tag => ?_,
    Decisions.classify_iff.symm.trans (lang.findings.decision .exhausted),
    lang.findings.firstLate,lang.findings.capacityCut⟩
  rw [extract_iff]
  exact exists_congr fun w => and_congr_left' (lang.findings.decision (.found w tag))

end RegexRel.SourceRelation.Checked.StreamReceiver
