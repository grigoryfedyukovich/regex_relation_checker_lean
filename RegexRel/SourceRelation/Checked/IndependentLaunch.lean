module

public import RegexRel.SourceRelation.Checked.CoupledCompleteness

/-! Decode the guarded receipt under its own trace. The launch is computed
from command fields only, so two replays can share preparation without
requiring the same clock, run, outcome, or report size. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Separate

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open InterruptedProcess (Native observe)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open StreamRecord (healthy gate header)
open StreamEmission (start preflight healthy_iff healthy_shape)
open Coupled (Other Written solve infer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}
  {z : Other} {f : ByteArray} {l : Launch} {p : Price}

/-- Project the single launch that pricing and both replay functions use. -/
def prepare (x : Input) (a : Limit) : Option (Launch × Price) := do
  let .proceed args early ← start program x Emit.good | none
  preflight program x a early args

theorem prepare_iff :
    prepare program x a = some (l,p) ↔
    ∃ args early, start program x Emit.good = some (.proceed args early) ∧
      preflight program x a early args = some (l,p) := by
  unfold prepare
  cases h : start program x Emit.good with
  | none => simp
  | some step =>
    cases step with
    | stop => simp
    | proceed v e => cases e <;> simp

/-- Only the second event file and the reconstructed source receipt vary. -/
def second (x : Input) (z : Other) (file : ByteArray) : Input :=
  { x with clock := z.clock, wire := some file, native := z.native }

theorem same_launch : prepare program (second x z f) a = prepare program x a := rfl

/-- Restore the source-format wire without using the first clock or its RR1. -/
def sourceFile (x : Input) (a : Limit) (z : Other) : Option ByteArray := do
  let (u,q) ← prepare program x a
  let rows ← ClockWire.read z.clock
  let g ← z.wire
  PinTransport.restore pg x.lim u q rows g

theorem source_iff :
    sourceFile program x a z = some f ↔
      ∃ u q rows g, prepare program x a = some (u,q) ∧
        ClockWire.read z.clock = some rows ∧ z.wire = some g ∧
        PinTransport.restore pg x.lim u q rows g = some f := by
  simp only [sourceFile,Bind.bind,Option.bind_eq_some_iff,Prod.exists]
  constructor
  · rintro ⟨u,q,h,r,t,g,w,e⟩
    exact ⟨u,q,r,g,h,t,w,e⟩
  · rintro ⟨u,q,r,g,h,t,w,e⟩
    exact ⟨u,q,h,r,t,g,w,e⟩

theorem plan (h : prepare program x a = some (l,p)) :
    MeteredRoute.quote pg l (VerifiedRoute.charge pin a l).fees = some p := by
  obtain ⟨_,_,_,done⟩ := (prepare_iff program).mp h
  exact ((IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp
      ((CharsetRelation.preflight_exact program).symm.trans done))).2.2

/-- Each complete observation makes its launch and exact receipt transport
recoverable. The deterministic plan binds the operands of the two runs. -/
structure Evidence (x : Input) (a : Limit) (b : Pair) (l : Launch) (p : Price) : Prop where
  prepared : prepare program x a = some (l,p)
  run : ∃ rows file s,
    ClockWire.read x.clock = some rows ∧ x.wire = some file ∧
    PinTransport.replay pg x.lim l p rows file = some s ∧
    b.guardedFile = PinTransport.newFile pin x.lim l p s ∧
    ReportLanguages.Returned program.base x.lim b l p s

theorem evidence (h : healthy program x a = some (obs,ans)) :
    ∃ u q, Evidence program x a ans u q := by
  obtain ⟨rows,read,valid⟩ := (healthy_iff program).mp h
  obtain ⟨args,early,file,u,q,s,wire,entry,ran,_,_,guarded,_,lang,bound⟩ :=
    CommandReceipt.report_sound program (fun _ => (0 : Nat)) valid
  exact ⟨u,q,(prepare_iff program).mpr ⟨args,early,entry,
    (CharsetRelation.preflight_exact program).trans bound.agreement.start⟩,
    rows,file,s,read,wire,ran,guarded,lang⟩

theorem validated (v : Evidence program x a ans l p) :
    RecordCommand.Validated program x ans l.route.val.cfg.policy l.route.val.fields.request := by
  obtain ⟨rows,file,s,read,wire,ran,_,lang⟩ := v.run
  exact ⟨file,rows,l,p,s,((ClockWire.read_iff ..).mp read).2.1,wire,ran,rfl,rfl,lang⟩

theorem transport (v : Evidence program x a ans l p) :
    ∃ rows file, ClockWire.read x.clock = some rows ∧ x.wire = some file ∧
      PinTransport.restore pg x.lim l p rows ans.guardedFile = some file ∧
      ans.guardedFile.size = file.size + 78 := by
  obtain ⟨rows,file,s,read,wire,ran,hit,_⟩ := v.run
  have up : PinTransport.upgrade pg x.lim l p rows file = some ans.guardedFile :=
    Option.map_eq_some_iff.mpr ⟨s,ran,hit.symm⟩
  have quote := plan program v.prepared
  exact ⟨rows,file,read,wire,(PinTransport.roundtrip quote).mp up,
    (PinTransport.exact_growth quote up).1⟩

/-- A successful replay at the second clock recovers exactly its source RR1.
In particular the guard need not send that extra file to the checker. -/
theorem inverse (h : healthy program (second x z f) a = some (obs,ans))
    (wire : z.wire = some ans.guardedFile) :
    sourceFile program x a z = some f := by
  obtain ⟨u,q,ev⟩ := evidence program h
  obtain ⟨es,file,clock,w,restored,_⟩ := transport program ev
  have eq : f = file := Option.some.inj w
  subst file
  exact (source_iff program).mpr ⟨u,q,es,_,ev.prepared,clock,wire,restored⟩

end RegexRel.SourceRelation.Checked.Separate
