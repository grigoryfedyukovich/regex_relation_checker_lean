module

public import RegexRel.SourceRelation.Checked.StreamReconstruction
public import RegexRel.SourceRelation.Checked.StreamReceiver

/-! A single original command prices every interrupted observation. A
reporting thread cannot buy back a failed heap or stack test by writing
fewer bytes. A pre-analysis header fault is deliberately independent of
the later resource check. -/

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
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}
  {es : List Reading} {k t : Nat}


open CommandBudget (Need quote fits resize)
open CommandDispatch (Result)
open StreamRecord (ioFor)
open StreamReceiver (extract)
open RustSearchWitness (encode)
open Decisions (Meaning)
open RelationModel (Fit)

def price (x : Input) (a : Limit) : Option Need :=
  quote program x.target a (service x.probe projection) x.files x.args x.config.files.service
    (x.config.files.format ConfigSnapshot.display) Emit.good

theorem complete_budget (ok : full program help x a = some (obs,ans)) :
    ∃ req, price program x a = some req ∧ fits req req.heap req.stack = true ∧
      ∀ heap stack, full program help x (resize a heap stack) =
        if fits req heap stack then some (obs,ans) else none := by
  obtain ⟨_,_,lo,hi,_⟩ := original program help ok
  have observed : RecordCommand.check program help x a = some (.main obs (.report ans)) := by
    unfold full at ok
    simp only [guard,ite_eq_left (And.intro lo hi),Bind.bind,pure,Option.bind_some] at ok
    obtain ⟨r,ran,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases r with
    | auxiliary => contradiction
    | main s out =>
      cases out with
      | stopped => contradiction
      | report b =>
        change some (s,b) = some (obs,ans) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ran
  obtain ⟨_,dev,_,_,_,_,_,req,classification,_,_,_,_,_,_,_,_,_,_,_,amount,safe,all⟩ :=
    RecordCommand.report program help observed
  obtain rfl := Option.some.inj (((DeviceProfile.returned_iff _).mpr ⟨lo,hi⟩).symm.trans classification)
  refine ⟨req,amount,safe,fun heap stack => ?_⟩
  cases le : fits req heap stack <;> simp [full,lo,hi,all,le]

theorem header_independent {y : Input}
    (valid : StreamRecord.gate program y = true)
    (ok : check program help y a = some (.main obs (.stopped .header))) (other : Limit) :
    check program help y other = some (.main obs (.stopped .header)) := by
  obtain ⟨port,rows,parts,d,clock,ran,fr,cut⟩ := (StreamRecord.check_iff program help).mp ok
  rw [StreamRecord.run,ite_eq_left valid] at ran
  obtain ⟨_,dispatch,native⟩ := (FileCommand.check_iff program help).mp ran
  have stopped := (CommandReceipt.stop_iff program).mp
    ((CommandDispatch.main_iff program help).mp dispatch)
  refine (StreamRecord.check_iff program help).mpr ⟨port,rows,parts,d,clock,?_,?_,cut⟩
  · rw [StreamRecord.run,ite_eq_left valid]
    exact (FileCommand.check_iff program help).mpr ⟨valid,
      (CommandDispatch.main_iff program help).mpr ((CommandReceipt.stop_iff program).mpr stopped),native⟩
  · simp only [StreamRecord.frames,StreamRecord.headerOnly,↓reduceIte] at fr ⊢
    exact fr

theorem all_limits (ok : full program help x a = some (obs,ans)) :
    ∃ req, price program x a = some req ∧ fits req req.heap req.stack = true ∧
    ∀ bytes tid heap stack, 0 < tid → tid < 2^64 → bytes < x.native.out.size →
      let y := sampleInput program x bytes tid
      let r := result program x bytes obs ans
      let b := resize a heap stack
      (emit program help x b bytes tid = if fits req heap stack then some (y,r) else none) ∧
      (check program help y b =
        if bytes < (header program x).size ∨ fits req heap stack = true then some r else none) := by
  obtain ⟨req,amount,safe,all⟩ := complete_budget program help ok
  refine ⟨req,amount,safe,fun bytes tid heap stack pos lt short => ⟨?_,?_⟩⟩
  · unfold emit
    simp only [guard,ite_eq_left (And.intro pos (And.intro lt short)),Bind.bind,pure,Option.bind_some,all]
    cases fits req heap stack <;> rfl
  · by_cases early : bytes < (header program x).size
    · have valid : StreamRecord.gate program (sampleInput program x bytes tid) = true := by
        rw [sampleInput,ite_eq_left early]
        exact ((full_iff program help).mp ok).1
      simp only [result,early,true_or,↓reduceIte]
      exact header_independent program help valid (generated_header program help ok pos lt early) _
    · have paid := Nat.le_of_not_gt early
      obtain ⟨_,cost,_,_,charge,_,schedule⟩ :=
        StreamRecord.thresholds program help (generated_report program help ok pos lt short paid)
      rw [sampleInput,ite_eq_right early] at charge
      have same : price program x a = some cost := charge
      obtain rfl := Option.some.inj (amount.symm.trans same)
      simp only [result,early,false_or,↓reduceIte]
      exact schedule heap stack

/-- The reconstructed healthy side has the same witness and resource stop
as the accepted cut. No second certificate, end time or trace is supplied. -/
theorem original_meaning {n : Native} {b : Pair} (ok : expand program help x a = some (n,b)) :
    ∃ file rows l p s, x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      let cfg := l.route.val.cfg
      let meaning := Meaning cfg.policy l.route.val.fields.request
      let ready := Fit p.graphs.profile cfg.cap.toNat cfg.deadline.toNat pk.clock.clock
      let d := b.detail
      (∀ room bytes tag, extract room d = some (bytes,tag) ↔
        ∃ w, (ready ∧ meaning (.found w tag)) ∧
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
  obtain ⟨_,_,s,_,_,complete,made⟩ := (expand_iff program help).mp ok
  obtain ⟨_,_,_,_,_,other,_,eq⟩ := identifies program help made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (complete.symm.trans other))
  have acceptedCut := accepted program help made
  rw [eq] at acceptedCut
  have semantic := StreamReceiver.command_semantics program help acceptedCut
  exact semantic

end RegexRel.SourceRelation.Checked.StreamEmission
