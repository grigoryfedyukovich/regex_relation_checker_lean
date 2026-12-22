module

public import RegexRel.SourceRelation.Checked.StreamRecord

/-! Even a zero-byte report cut carries the decision on the original
operands. The uninterrupted and interrupted replay have the same price.
Consequently one pair of thresholds suffices for the entire reader. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamRecord

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection Validated)
open StreamCapture (Port recover splitFrames)
open StreamLimit (flatten cut writeAll)
open CommandDispatch (Result service)
open CommandBudget (Need quote resize fits)
open InterruptedProcess (Native)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {p : Port} {rows : List Reading}
  {obs : Delivery.Seen} {ans : Pair} {req : Need} {bs : List ByteArray}
  {full : Native}

theorem report_evidence (ok : check program help x a = some (.main obs (.report ans))) :
    FileCommand.Started program.base.base.route x.probe x.files x.args x.config ∧
    ∃ t es file l plan s,
      recover x.native = some (.stdout t) ∧ x.wire = some file ∧
      ClockSites.Backed [] es ∧ x.clock = ClockWire.encode es ∧
      PinTransport.replay pg x.lim l plan es file = some s ∧
      ReportLanguages.Returned program.base x.lim ans l plan s ∧
      es = ClockSites.readings s.timed.trace ∧ s.timed.trace.valid = true ∧
      MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      CommandWitness.Exact program.base.base.path s := by
  obtain ⟨port,es,parts,device,clock,ran,partsOK,_⟩ := (check_iff program help).mp ok
  obtain ⟨started,backed,file,l,q,s,_,present,replayed,lang,raw,valid,fit,polls,ex,_⟩ :=
    FileCommand.report program help ((report_iff program help).mp ran)
  cases port with
  | stderr => simp [frames,headerOnly,reportOnly,guard] at partsOK
  | stdout t => exact ⟨started,t,es,file,l,q,s,device,present,backed,
      ((ClockWire.read_iff ..).mp clock).2.1,replayed,lang,raw,valid,fit,polls,ex⟩

theorem validated (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ policy request, Validated program x ans policy request := by
  obtain ⟨_,_,es,file,l,q,s,_,wire,_,clock,ran,lang,_⟩ := report_evidence program help ok
  exact ⟨_,_,⟨file,es,l,q,s,clock,wire,ran,rfl,rfl,lang⟩⟩

theorem report_frames :
    frames program help x a p rows (.main obs (.report ans)) = some bs ↔
    p ≠ .stderr ∧ (header program x).size ≤ x.native.out.size ∧
    ∃ n, ideal program x a rows = some n ∧ splitFrames p (header program x) n = some bs := by
  by_cases h : p ≠ .stderr ∧ (header program x).size ≤ x.native.out.size
  · simp [frames,headerOnly,reportOnly,guard,h.1,h.2,Option.bind_eq_some_iff]
  · have no : frames program help x a p rows (.main obs (.report ans)) = none := by
      simp [frames,headerOnly,reportOnly,guard,h]
    rw [no]
    exact ⟨fun e => (nomatch e),fun q => (h ⟨q.1,q.2.1⟩).elim⟩

theorem report_prefix (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ t es n body, recover x.native = some (.stdout t) ∧ ClockWire.read x.clock = some es ∧
      ideal program x a es = some n ∧ n.out = header program x ++ body ∧
      n.err = .empty ∧ 0 ≤ n.status ∧ n.status ≤ 255 ∧
      cut n.out x.native.out = true ∧ (header program x).size ≤ x.native.out.size ∧
      (writeAll x.native.out.size [header program x,body]).failedAt = some 1 ∧
      ∀ json, (ioFor program x (.stdout t) (Emit.body json) body).fault = some .otherWrite ∧
        header program x ++ (ioFor program x (.stdout t) (Emit.body json) body).bytes body =
          x.native.out := by
  obtain ⟨port,es,parts,device,clock,_,output,short⟩ := (check_iff program help).mp ok
  obtain ⟨ne,paid,n,unlimited,split⟩ := (report_frames program help).mp output
  cases port with
  | stderr => contradiction
  | stdout t =>
    obtain ⟨flat,lo,hi⟩ := StreamCapture.split_exact _ _ _ _ split
    rw [flat] at short
    let b := n.out.extract (header program x).size n.out.size
    have eq : n.err = .empty ∧ n.out = header program x ++ b := by
      simp only [splitFrames] at split
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp split
      obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp tail
      by_contra bad
      simp only [b] at bad
      simp [guard,bad] at g
    change cut n.out x.native.out = true at short
    refine ⟨t,es,n,b,device,clock,unlimited,eq.2,eq.1,lo,hi,short,paid,?_,fun json => ?_⟩
    · have smaller := ((StreamLimit.cut_iff _ _).mp short).1
      rw [eq.2,ByteArray.size_append] at smaller
      simp [StreamLimit.two_frames,Nat.not_lt.mpr paid,smaller]
    · apply (StreamCapture.body_receipt _ _ _ _ _ paid).mpr
      rw [← eq.2]
      exact short

theorem healthy_price
    (ran : run program help x a p rows = some (.main obs (.report ans)))
    (priced : quote program x.target a (service x.probe projection) x.files x.args
      x.config.files.service (x.config.files.format ConfigSnapshot.display)
      (ioFor program x p) = some req) :
    quote program x.target a (service x.probe projection) x.files x.args x.config.files.service
      (x.config.files.format ConfigSnapshot.display) Emit.good = some req := by
  have dispatch := ((FileCommand.check_iff program help).mp ((report_iff program help).mp ran)).2.1
  have checked := (CommandDispatch.main_iff program help).mp dispatch
  obtain ⟨_,ordinary,early,file,start,_⟩ := (CommandReceipt.report_iff program).mp checked
  obtain ⟨na,v,f,cfg,h,sel,bounds,norm,typed,actual,config,print,_⟩ :=
    (CommandStart.proceed_iff program.base.base.route).mp start
  have healthy : CommandStart.run program.base.base.route (service x.probe projection) x.files
      x.args x.config.files.service (x.config.files.format ConfigSnapshot.display) Emit.good =
        some (.proceed ordinary early) :=
    (CommandStart.proceed_iff program.base.base.route).mpr
      ⟨na,v,f,cfg,h,sel,bounds,norm,typed,actual,config,print,fun _ => rfl⟩
  unfold quote at priced ⊢
  rw [start] at priced
  rw [healthy]
  exact priced

theorem ideal_resize
    (ok : ideal program x a rows = some full)
    (priced : quote program x.target a (service x.probe projection) x.files x.args
      x.config.files.service (x.config.files.format ConfigSnapshot.display) Emit.good = some req)
    {heap stack : Nat} (paid : fits req heap stack = true) :
    ideal program x (resize a heap stack) rows = some full := by
  unfold ideal at ok ⊢
  obtain ⟨⟨seen,answer⟩,ran,native⟩ := Option.bind_eq_some_iff.mp ok
  cases answer with
  | stopped => contradiction
  | report pair =>
    obtain ⟨cost,eq,_,all⟩ := CommandBudget.report_budget program ran
    obtain rfl := Option.some.inj (eq.symm.trans priced)
    rw [all,ite_eq_left paid]
    exact native

theorem thresholds (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ port req, recover x.native = some port ∧
      quote program x.target a (service x.probe projection) x.files x.args x.config.files.service
        (x.config.files.format ConfigSnapshot.display) (ioFor program x port) = some req ∧
      quote program x.target a (service x.probe projection) x.files x.args x.config.files.service
        (x.config.files.format ConfigSnapshot.display) Emit.good = some req ∧
      fits req req.heap req.stack = true ∧
      ∀ heap stack, check program help x (resize a heap stack) =
        if fits req heap stack then some (.main obs (.report ans)) else none := by
  obtain ⟨port,es,parts,device,clock,ran,generated,short⟩ := (check_iff program help).mp ok
  have file := (report_iff program help).mp ran
  have ready : gate program x = true := ((FileCommand.check_iff program help).mp file).1
  obtain ⟨_,_,_,_,_,_,req,_,_,_,_,_,_,_,_,price,legal,all⟩ := FileCommand.report program help file
  have healthy := healthy_price program help ran price
  refine ⟨port,req,device,price,healthy,legal,fun heap stack => ?_⟩
  cases fit : fits req heap stack with
  | true =>
    rw [ite_eq_left rfl]
    refine (check_iff program help).mpr ⟨port,es,parts,device,clock,
      (report_iff program help).mpr ?_,?_,short⟩
    · rw [all,ite_eq_left fit]
    · obtain ⟨ne,paid,n,unlimited,split⟩ := (report_frames program help).mp generated
      exact (report_frames program help).mpr
        ⟨ne,paid,n,ideal_resize program unlimited healthy fit,split⟩
  | false =>
    have fail : run program help x (resize a heap stack) port es = none := by
      simp only [run,ready,↓reduceIte]
      rw [all,ite_eq_right (by simp [fit])]
    simp [check,device,clock,fail]

end RegexRel.SourceRelation.Checked.StreamRecord
