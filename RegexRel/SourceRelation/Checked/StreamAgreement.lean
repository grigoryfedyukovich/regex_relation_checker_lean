module

public import RegexRel.SourceRelation.Checked.StreamVerdict

/-! Cancel the output fault after reconstruction. This uses the same
input, RR1 bytes and clocks. Each admitted prefix determines the same
uninterrupted pair, even with a different admitted memory budget. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamRecord

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open CommandDispatch (service)
open CommandBudget (resize fits)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open InterruptedProcess (Native)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}

def healthy (x : Input) (a : Limit) : Option (Delivery.Seen × Pair) := do
  let es ← ClockWire.read x.clock
  let (seen,.report report) ← CommandTranscript.recover program x.target a x.lim
    (service x.probe projection) x.files x.args x.config.files.service
    (x.config.files.format ConfigSnapshot.display) Emit.good es x.wire | none
  return (seen,report)

theorem recover_healthy (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ seen report, healthy program x a = some (seen,report) ∧
      report.guardedFile = ans.guardedFile ∧ report.detail = ans.detail := by
  obtain ⟨port,es,parts,_,clock,ran,_⟩ := (check_iff program help).mp ok
  have dispatch := ((FileCommand.check_iff program help).mp ((report_iff program help).mp ran)).2.1
  have checked := (CommandDispatch.main_iff program help).mp dispatch
  obtain ⟨abi,ordinary,early,file,start,wire,dev⟩ := (CommandReceipt.report_iff program).mp checked
  obtain ⟨na,v,f,cfg,h,sel,bounds,norm,typed,actual,config,print,_⟩ :=
    (CommandStart.proceed_iff program.base.base.route).mp start
  have step : CommandStart.run program.base.base.route (service x.probe projection) x.files
      x.args x.config.files.service (x.config.files.format ConfigSnapshot.display) Emit.good =
        some (.proceed ordinary early) :=
    (CommandStart.proceed_iff program.base.base.route).mpr
      ⟨na,v,f,cfg,h,sel,bounds,norm,typed,actual,config,print,fun _ => rfl⟩
  obtain ⟨l,plan,prepare,_,paid,s,replay,_,pair⟩ :=
    (InterruptedProcess.device_iff program).mp dev
  let prev := WritePair.previousIO Emit.good pin x.lim l plan s
  let next := WritePair.guardedIO Emit.good pin x.lim l plan s
  let seen := IntegratedRoute.result early l Emit.good prev
  let report : Pair := ⟨next.file,IntegratedRoute.result early l Emit.good next,
    ReceiptDetail.summary l plan s⟩
  have returns : CommandTranscript.recover program x.target a x.lim
      (service x.probe projection) x.files x.args x.config.files.service
      (x.config.files.format ConfigSnapshot.display) Emit.good es x.wire =
      some (seen,.report report) := by
    apply (CommandTranscript.recover_iff program).mpr
    apply (CommandReceipt.report_iff program).mpr
    refine ⟨abi,ordinary,early,file,step,wire,(InterruptedProcess.device_iff program).mpr ?_⟩
    exact ⟨l,plan,prepare,fun _ => rfl,paid,s,replay,rfl,rfl⟩
  refine ⟨seen,report,?_,?_,?_⟩
  · simp only [healthy,clock,Bind.bind,Option.bind_some,returns]
    rfl
  · rw [← pair]
    rfl
  · rw [← pair]

theorem read_prefix (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ seen report n, healthy program x a = some (seen,report) ∧
      FileCommand.observe .stderrAvailable 0 (.main seen (.report report)) = some n ∧
      StreamLimit.cut n.out x.native.out = true ∧
      report.guardedFile = ans.guardedFile ∧ report.detail = ans.detail := by
  obtain ⟨_,es,n,_,_,clock,unlimited,_,_,_,_,short,_⟩ := report_prefix program help ok
  obtain ⟨seen,report,good,wire,detail⟩ := recover_healthy program help ok
  have recover_healthy_eq := good
  unfold healthy at good
  simp only [clock,Bind.bind,Option.bind_some] at good
  obtain ⟨⟨s,answer⟩,ran,e⟩ := Option.bind_eq_some_iff.mp good
  cases answer with
  | stopped => contradiction
  | report b =>
    change some (s,b) = some (seen,report) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨_,_,n,recover_healthy_eq,?_,short,wire,detail⟩
    unfold ideal at unlimited
    simp only [ran,Bind.bind,Option.bind_some] at unlimited
    exact unlimited

def ceiling (a : Limit) := resize a (2^63 - 1) (2^63 - 1)

theorem check_ceiling (ok : check program help x a = some (.main obs (.report ans))) :
    check program help x (ceiling a) = some (.main obs (.report ans)) := by
  obtain ⟨_,req,_,_,_,safe,all⟩ := thresholds program help ok
  have paid : fits req (2^63 - 1) (2^63 - 1) = true := by
    simp only [fits,decide_eq_true_eq] at safe ⊢
    omega
  rw [ceiling,all,ite_eq_left paid]

/-- Replacing the native observation can change both output streams,
the thread and the location of the failure. The proof compares the
entire guarded certificate and detail, including undecided phases. -/
theorem cuts_agree {other : Native} {seen : Delivery.Seen} {pair : Pair}
    {heap stack : Nat}
    (left : check program help x a = some (.main obs (.report ans)))
    (right : check program help {x with native := other} (resize a heap stack) =
      some (.main seen (.report pair))) :
    ans.guardedFile = pair.guardedFile ∧ ans.detail = pair.detail ∧
    (x.native.out.size ≤ other.out.size →
      other.out.extract 0 x.native.out.size = x.native.out) := by
  obtain ⟨u,l,n,a1,o1,cut1,file1,detail1⟩ :=
    read_prefix program help (check_ceiling program help left)
  obtain ⟨v,r,m,a2,o2,cut2,file2,detail2⟩ :=
    read_prefix program help (check_ceiling program help right)
  change healthy program x (ceiling a) = some (v,r) at a2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a1.symm.trans a2))
  obtain rfl := Option.some.inj (o1.symm.trans o2)
  refine ⟨file1.symm.trans file2,detail1.symm.trans detail2,fun le => ?_⟩
  have h1 := ((StreamLimit.cut_iff _ _).mp cut1).2
  have h2 : n.out.extract 0 other.out.size = other.out := ((StreamLimit.cut_iff _ _).mp cut2).2
  exact (congrArg (fun b : ByteArray => b.extract 0 x.native.out.size) h2).symm.trans (by
    simp only [ByteArray.extract_extract,Nat.zero_add,min_eq_left le]
    exact h1)

end RegexRel.SourceRelation.Checked.StreamRecord
