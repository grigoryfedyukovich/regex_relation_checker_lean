module

public import RegexRel.SourceRelation.Checked.StreamOrigin

/-! Synthesize a new file observation directly from an accepted complete
record. The generator has no call to the limited-output reader. It erases
clock and RR1 exactly on the pre-analysis side of the header boundary. -/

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

def full (x : Input) (a : Limit) : Option (Delivery.Seen × Pair) := do
  guard (0 ≤ x.native.status ∧ x.native.status ≤ 255)
  let .main seen (.report answer) ← RecordCommand.check program help x a | none
  return (seen,answer)

theorem full_iff :
    full program help x a = some (obs,ans) ↔
      StreamRecord.gate program x = true ∧ healthy program x a = some (obs,ans) ∧
      InterruptedProcess.observe 0 obs = some x.native := by
  constructor
  · intro ok
    unfold full at ok
    obtain ⟨_,g,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,run,ok⟩ := Option.bind_eq_some_iff.mp ok
    have ret : DeviceProfile.classify x.native = some .returned := by
      apply (DeviceProfile.returned_iff _).mpr
      simpa [guard] using g
    obtain ⟨profile,rows,d,clock,read,_⟩ := (RecordCommand.check_iff program help).mp run
    obtain rfl := Option.some.inj (ret.symm.trans d)
    cases r with
    | auxiliary => contradiction
    | main s reply =>
      cases reply with
      | stopped => contradiction
      | report b =>
        change some (s,b) = some (obs,ans) at ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        obtain ⟨valid,ran,observed⟩ := (FileCommand.check_iff program help).mp
          ((RecordCommand.report_iff program help).mp read)
        exact ⟨valid,(healthy_iff program).mpr
          ⟨rows,clock,(CommandDispatch.main_iff program help).mp ran⟩,observed⟩
  · rintro ⟨valid,good,native⟩
    obtain ⟨code,b,_,shape,_⟩ := healthy_shape program good
    have status : 0 ≤ x.native.status ∧ x.native.status ≤ 255 := by
      rw [shape,InterruptedProcess.normal] at native
      rw [← Option.some.inj native]
      have bound := code.toNat_lt
      change code.toNat < 256 at bound
      change 0 ≤ (code.toNat : Int) ∧ (code.toNat : Int) ≤ 255
      omega
    obtain ⟨rows,clock,recvd⟩ := (healthy_iff program).mp good
    have accepted := (RecordCommand.check_iff program help
      (x := x) (a := a) (r := .main obs (.report ans))).mpr
      ⟨.returned,rows,(DeviceProfile.returned_iff _).mpr status,clock,
        (RecordCommand.report_iff program help).mpr ((FileCommand.check_iff program help).mpr
          ⟨valid,(CommandDispatch.main_iff program help).mpr recvd,native⟩),by simp⟩
    simp [full,status,accepted]

theorem original (ok : full program help x a = some (obs,ans)) :
    x.native.out = obs.out ∧ x.native.err = .empty ∧ 0 ≤ x.native.status ∧ x.native.status ≤ 255 ∧
    ∃ b, obs.out = header program x ++ b := by
  obtain ⟨_,good,n⟩ := (full_iff program help).mp ok
  obtain ⟨code,b,_,shape,_⟩ := healthy_shape program good
  rw [shape,InterruptedProcess.normal] at n
  rw [shape,← Option.some.inj n]
  have bound := code.toNat_lt
  change code.toNat < 256 at bound
  exact ⟨rfl,rfl,by simp,by simp; omega,b,rfl⟩

def signal (b : ByteArray) (k t : Nat) : Native :=
  ⟨-6,b.extract 0 k,diagnostic t reason⟩

def sampleInput (x : Input) (k t : Nat) : Input :=
  let value := signal x.native.out k t
  if k < (header program x).size then {x with native := value,clock := .empty,wire := none}
  else {x with native := value}

def result (x : Input) (k : Nat) (s : Delivery.Seen) (b : Pair) : Result Unit :=
  .main (truncate k s) (if k < (header program x).size then .stopped .header else .report (clip k b))

def emit (x : Input) (a : Limit) (k t : Nat) : Option (Input × Result Unit) := do
  guard (0 < t ∧ t < 2^64 ∧ k < x.native.out.size)
  let (s,b) ← full program help x a
  return (sampleInput program x k t,result program x k s b)

theorem emit_iff {y : Input} {r : Result Unit} :
    emit program help x a k t = some (y,r) ↔
      0 < t ∧ t < 2^64 ∧ k < x.native.out.size ∧
      ∃ s b, full program help x a = some (s,b) ∧
        sampleInput program x k t = y ∧ result program x k s b = r := by
  by_cases h : 0 < t ∧ t < 2^64 ∧ k < x.native.out.size
  · simp [emit,guard,h.1,h.2.2,Option.bind_eq_some_iff]
  · have no : emit program help x a k t = none := by
      unfold emit
      simp only [guard,ite_eq_right h]
      rfl
    rw [no]
    exact ⟨fun e => (nomatch e),fun p => (h ⟨p.1,p.2.1,p.2.2.1⟩).elim⟩

theorem generated_signal {b : ByteArray} (pos : 0 < t) (lt : t < 2^64) (short : k < b.size) :
    StreamCapture.recover (signal b k t) = some (.stdout t) ∧
    (signal b k t).out.size = k ∧ StreamLimit.cut b (signal b k t).out = true := by
  have width : (signal b k t).out.size = k := by simp [signal,min_eq_left short.le]
  exact ⟨(StreamCapture.stdout_iff ..).mpr ⟨rfl,pos,lt,rfl⟩,width,
    (StreamLimit.cut_iff ..).mpr (by rw [width]; exact ⟨short,rfl⟩)⟩

theorem model_receipt {b : ByteArray} {answer : CommandReceipt.Answer}
    (kind : answer = .stopped .header ∨ ∃ z, answer = .report z)
    (out : obs.out = b) (short : k < b.size) :
    FileCommand.observe (Port.stdout t).hook (Port.stdout t).thread (.main (truncate k obs) answer) =
      some ((Port.stdout t).model (signal b k t)) := by
  rw [truncate,out,ite_eq_left short]
  rcases kind with rfl | ⟨z,rfl⟩ <;>
    simp [FileCommand.observe,CommandTranscript.observe,InterruptedProcess.observe,Port.model,
      Port.thread,signal,DeviceProfile.Failure.reason]

theorem healthy_ideal (ok : full program help x a = some (obs,ans))
    (clock : ClockWire.read x.clock = some es) :
    StreamRecord.ideal program x a es = some x.native := by
  obtain ⟨_,good,n⟩ := (full_iff program help).mp ok
  obtain ⟨_,clock',recvd⟩ := (healthy_iff program).mp good
  obtain rfl := Option.some.inj (clock.symm.trans clock')
  have ran := (CommandTranscript.recover_iff program).mpr recvd
  simp only [StreamRecord.ideal,ran,Bind.bind,Option.bind_some]
  exact n

theorem generated_report (ok : full program help x a = some (obs,ans))
    (pos : 0 < t) (lt : t < 2^64) (short : k < x.native.out.size)
    (paid : (header program x).size ≤ k) :
    check program help (sampleInput program x k t) a =
      some (.main (truncate k obs) (.report (clip k ans))) := by
  obtain ⟨valid,good,_⟩ := (full_iff program help).mp ok
  obtain ⟨rows,clock,recvd⟩ := (healthy_iff program).mp good
  obtain ⟨out,err,lo,hi,b,parts⟩ := original program help ok
  obtain ⟨device,width,cut⟩ := generated_signal pos lt short
  let y := {x with native := signal x.native.out k t}
  let h := header program x
  let body := x.native.out.extract h.size x.native.out.size
  have io : ioFor program y (.stdout t) = limited program x k := by
    change StreamLimit.service (signal x.native.out k t).out.size h.size = _
    rw [width]
    rfl
  have split : StreamCapture.splitFrames (.stdout t) h x.native = some [h,body] := by
    have eq : x.native.out = h ++ body := by
      unfold body
      rw [out,parts]
      have zero : (header program x).extract (header program x).size ((header program x).size + b.size) =
          .empty := ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right ..)
      simp [h,ByteArray.extract_append,zero]
    have yes : x.native.err = .empty ∧ x.native.out = h ++ x.native.out.extract h.size x.native.out.size := ⟨err,eq⟩
    unfold StreamCapture.splitFrames
    simp only [guard,ite_eq_left (And.intro lo hi),Bind.bind,pure,Option.bind_some]
    rw [ite_eq_left yes]
    rfl
  have flat := (StreamCapture.split_exact _ _ _ _ split).1
  rw [sampleInput,ite_eq_right (Nat.not_lt.mpr paid)]
  apply (StreamRecord.check_iff program help).mpr
  refine ⟨.stdout t,rows,[h,body],device,clock,(report_iff program help).mpr
    ((FileCommand.check_iff program help).mpr ⟨valid,(CommandDispatch.main_iff program help).mpr ?_,
      model_receipt (.inr ⟨_,rfl⟩) out.symm short⟩),
    (report_frames program help).mpr ⟨by simp,?_,x.native,healthy_ideal program help ok clock,split⟩,?_⟩
  · change receipt program x a rows (ioFor program y (.stdout t)) _ = _
    rw [io]
    exact paid_report program recvd paid
  · change h.size ≤ (signal x.native.out k t).out.size
    rw [width]
    exact paid
  · rw [flat]
    exact cut

end RegexRel.SourceRelation.Checked.StreamEmission
