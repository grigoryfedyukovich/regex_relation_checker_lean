module

public import RegexRel.SourceRelation.Checked.StreamEmission

/-! Exact image of the producer. Every strict cut of a completed record is
accepted. In the report branch every accepted cut comes from exactly one
healthy native observation, with no supplied capacity or chosen thread. -/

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


open CommandDispatch (Result)
open StreamRecord (ioFor report_iff report_frames)
open InterruptedProcess (diagnostic)
open StreamCapture (reason)

theorem generated_header (ok : full program help x a = some (obs,ans))
    (pos : 0 < t) (lt : t < 2^64) (early : k < (header program x).size) :
    check program help (sampleInput program x k t) a =
      some (.main (truncate k obs) (.stopped .header)) := by
  obtain ⟨valid,good,_⟩ := (full_iff program help).mp ok
  obtain ⟨rows,clock,recvd⟩ := (healthy_iff program).mp good
  obtain ⟨abi,_,_,_,started,_⟩ := (CommandReceipt.report_iff program).mp recvd
  obtain ⟨out,_,_,_,b,parts⟩ := original program help ok
  let h := header program x
  have short : k < x.native.out.size := by
    rw [out,parts,ByteArray.size_append]
    omega
  have headEq : x.native.out.extract 0 k = h.extract 0 k := by
    rw [out,parts,ByteArray.extract_append]
    simp [h,Nat.sub_eq_zero_of_le early.le]
  obtain ⟨device,width,cut⟩ := generated_signal pos lt short
  let y := {x with native := signal x.native.out k t,clock := ByteArray.empty,wire := none}
  have reach : start program x (ioFor program y (.stdout t)) = some (.stop .header (truncate k obs)) := by
    have io : ioFor program y (.stdout t) = limited program x k := by
      change StreamLimit.service (signal x.native.out k t).out.size h.size = _
      rw [width]
      rfl
    rw [io,(split_start program started).2 k early,truncate,← out,ite_eq_left short,headEq]
  rw [sampleInput,ite_eq_left early]
  apply (StreamRecord.check_iff program help).mpr
  refine ⟨.stdout t,[],[h],device,(ClockWire.empty_iff _).mpr rfl,?_,?_,?_⟩
  · have validY : StreamRecord.gate program y = true := valid
    change StreamRecord.run program help y a (.stdout t) [] = _
    rw [StreamRecord.run,ite_eq_left validY]
    exact (FileCommand.check_iff program help).mpr ⟨valid,(CommandDispatch.main_iff program help).mpr
      ((CommandReceipt.stop_iff program).mpr ⟨abi,rfl,rfl,reach⟩),
      model_receipt (.inl rfl) out.symm short⟩
  · change StreamRecord.frames program help y a (.stdout t) [] _ = some [h]
    simp [StreamRecord.frames,StreamRecord.headerOnly,y,guard]
    rfl
  · change StreamLimit.cut (StreamLimit.flatten [h]) (signal x.native.out k t).out = true
    rw [StreamLimit.cut_iff,width]
    simp only [StreamLimit.flatten,ByteArray.append_empty]
    exact ⟨early,headEq.symm⟩

theorem accepted {y : Input} {r : Result Unit}
    (made : emit program help x a k t = some (y,r)) :
    check program help y a = some r := by
  obtain ⟨pos,lt,short,s,b,ok,rfl,rfl⟩ := (emit_iff program help).mp made
  unfold result
  split
  · exact generated_header program help ok pos lt ‹_›
  · exact generated_report program help ok pos lt short (Nat.le_of_not_gt ‹_›)

def restore (x : Input) (a : Limit) : Option Native := do
  let (s,_) ← healthy program x a
  InterruptedProcess.observe 0 s

theorem restore_iff {n : Native} :
    restore program x a = some n ↔
      ∃ seen pair, healthy program x a = some (seen,pair) ∧
        InterruptedProcess.observe 0 seen = some n := by
  simp [restore,Option.bind_eq_some_iff]

theorem restored (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ n s b, restore program x a = some n ∧
      full program help {x with native := n} a = some (s,b) ∧
      StreamLimit.cut n.out x.native.out = true ∧
      ∃ tid, StreamCapture.recover x.native = some (.stdout tid) ∧
        emit program help {x with native := n} a x.native.out.size tid =
          some (x,.main obs (.report ans)) := by
  obtain ⟨s,b,n,good,native,cut,_⟩ := StreamRecord.read_prefix program help ok
  obtain ⟨t,_,_,_,device,_,_,_,_,_,_,_,paid,_⟩ := StreamRecord.report_prefix program help ok
  obtain ⟨_,_,_,_,_,ran,_⟩ := (StreamRecord.check_iff program help).mp ok
  have valid := ((FileCommand.check_iff program help).mp ((report_iff program help).mp ran)).1
  have whole : full program help {x with native := n} a = some (s,b) :=
    (full_iff program help).mpr ⟨valid,good,native⟩
  refine ⟨n,s,b,(restore_iff program).mpr ⟨s,b,good,native⟩,whole,cut,t,device,?_⟩
  obtain ⟨status,pos,lt,err⟩ := (StreamCapture.stdout_iff ..).mp device
  obtain ⟨short,bytes⟩ := (StreamLimit.cut_iff ..).mp cut
  have eq : signal n.out x.native.out.size t = x.native := by
    unfold signal
    rw [bytes,← status,← err]
  have same : sampleInput program {x with native := n} x.native.out.size t = x := by
    have le : (header program {x with native := n}).size ≤ x.native.out.size := paid
    simp only [sampleInput,ite_eq_right (Nat.not_lt.mpr le),eq]
  have generated := (emit_iff program help).mpr
    ⟨pos,lt,short,s,b,whole,same,rfl⟩
  have value := accepted program help generated
  rw [Option.some.inj (ok.symm.trans value)]
  exact generated

theorem image :
    check program help x a = some (.main obs (.report ans)) ↔
      ∃ n k t, emit program help {x with native := n} a k t = some (x,.main obs (.report ans)) := by
  constructor
  · intro ok
    obtain ⟨n,_,_,_,_,_,t,_,made⟩ := restored program help ok
    exact ⟨n,_,t,made⟩
  · rintro ⟨_,_,_,made⟩
    exact accepted program help made

theorem identifies {n : Native}
    (made : emit program help {x with native := n} a k t = some (x,.main obs (.report ans))) :
    restore program x a = some n ∧ k = x.native.out.size ∧
      StreamCapture.recover x.native = some (.stdout t) ∧
      ∃ s b, full program help {x with native := n} a = some (s,b) ∧
        obs = truncate k s ∧ ans = clip k b := by
  obtain ⟨pos,lt,short,s,b,ok,same,res⟩ := (emit_iff program help).mp made
  obtain ⟨dev,width,_⟩ := generated_signal pos lt short
  obtain ⟨_,good,nat⟩ := (full_iff program help).mp ok
  have sig : signal n.out k t = x.native := by
    have := congrArg Input.native same
    unfold sampleInput at this
    split at this <;> exact this
  change (signal n.out k t).out.size = k at width
  change StreamCapture.recover (signal n.out k t) = _ at dev
  rw [sig] at width dev
  refine ⟨(restore_iff program).mpr ⟨s,b,good,nat⟩,width.symm,dev,s,b,ok,?_⟩
  unfold result at res
  split at res
  · cases res
  · cases res
    exact ⟨rfl,rfl⟩

theorem unique {n m : Native} {j u : Nat} {seen : Delivery.Seen} {pair : Pair}
    (left : emit program help {x with native := n} a k t = some (x,.main obs (.report ans)))
    (right : emit program help {x with native := m} a j u = some (x,.main seen (.report pair))) :
    n = m ∧ k = j ∧ t = u ∧ obs = seen ∧ ans = pair := by
  obtain ⟨an,ak,atd,_⟩ := identifies program help left
  obtain ⟨bm,bj,bu,_⟩ := identifies program help right
  have d := Option.some.inj (atd.symm.trans bu)
  have e := Option.some.inj ((accepted program help left).symm.trans (accepted program help right))
  cases d
  cases e
  exact ⟨Option.some.inj (an.symm.trans bm),ak.trans bj.symm,rfl,rfl,rfl⟩

end RegexRel.SourceRelation.Checked.StreamEmission
