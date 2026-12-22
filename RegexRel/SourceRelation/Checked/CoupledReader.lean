module

public import RegexRel.SourceRelation.Checked.CommonQuota

/-! A paired reader for the original and repaired command. Each capture
supplies its own exit, bytes, hook, event file and receipt. Check the
original receipt once and derive both complete publications from it.
Persistent ambiguity of a successful write is recorded explicitly. -/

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


structure Other where
  native : Native
  clock : ByteArray
  wire : Option ByteArray

structure Report where
  quota : Range
  original : Native
  guarded : Native
  pair : Pair

inductive Answer where
  | header (bytes : Nat)
  | report (c : Report)


variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {z : Other} {c : Report} {k : Nat}


/-- The three comparisons in this branch are obligations on the new
observation. No complete stdout, capacity, thread or split is an input. -/
def readReport (x : Input) (z : Other) (a : Limit) : Option Report := do
  guard (StreamRecord.gate program x = true ∧ z.clock = x.clock)
  let (s,b) ← healthy program x a
  guard (z.wire = some b.guardedFile)
  let n ← observe 0 s
  let m ← observe 0 b.guardedSeen
  let q ← solve n m x.native z.native
  return ⟨q,n,m,b⟩

def mate (x : Input) (z : Other) : Input :=
  {x with native := z.native, clock := z.clock, wire := z.wire}

def stopped (x : Input) (a : Limit) : Bool :=
  match StreamRecord.check program help x a with
  | some (.main _ (.stopped .header)) => true
  | _ => false

def check (x : Input) (z : Other) (a : Limit) : Option Answer :=
  if x.native.out.size < (header program x).size then
    if x.native.out = z.native.out ∧ StreamRecord.gate program x = true ∧
        stopped program help x a = true ∧ stopped program help (mate x z) a = true then
      some (.header x.native.out.size)
    else none
  else Answer.report <$> readReport program x z a

theorem read_iff :
    readReport program x z a = some c ↔
      StreamRecord.gate program x = true ∧ z.clock = x.clock ∧
      ∃ obs, healthy program x a = some (obs,c.pair) ∧ z.wire = some c.pair.guardedFile ∧
        observe 0 obs = some c.original ∧ observe 0 c.pair.guardedSeen = some c.guarded ∧
        solve c.original c.guarded x.native z.native = some c.quota := by
  constructor
  · intro e
    unfold readReport at e
    obtain ⟨_,guarded,e⟩ := Option.bind_eq_some_iff.mp e
    have hg : StreamRecord.gate program x = true ∧ z.clock = x.clock := by simpa [guard] using guarded
    obtain ⟨⟨obs,b⟩,good,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,wire,e⟩ := Option.bind_eq_some_iff.mp e
    have w : z.wire = some b.guardedFile := by simpa [guard] using wire
    obtain ⟨n,old,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨m,new,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨q,limits,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    exact ⟨hg.1,hg.2,obs,good,w,old,new,limits⟩
  · rintro ⟨gate,clock,s,good,wire,old,new,limits⟩
    simp [readReport,gate,clock,good,wire,old,new,limits]

theorem report_iff :
    check program help x z a = some (.report c) ↔
      (header program x).size ≤ x.native.out.size ∧ readReport program x z a = some c := by
  unfold check
  split
  · next h => split <;> simp [Nat.not_le.mpr h]
  · next h => simp [Nat.le_of_not_gt h]

theorem stopped_iff :
    stopped program help x a = true ↔
      ∃ s, StreamRecord.check program help x a = some (.main s (.stopped .header)) := by
  unfold stopped
  cases r : StreamRecord.check program help x a with
  | none => simp
  | some v =>
    cases v with
    | auxiliary => simp
    | main s t =>
      cases t with
      | report => simp
      | stopped e => cases e <;> simp

theorem header_iff :
    check program help x z a = some (.header k) ↔
      StreamRecord.gate program x = true ∧ x.native.out = z.native.out ∧ k = x.native.out.size ∧
      (∃ s, StreamRecord.check program help x a = some (.main s (.stopped .header))) ∧
      (∃ s, StreamRecord.check program help (mate x z) a = some (.main s (.stopped .header))) := by
  simp only [← stopped_iff]
  constructor
  · unfold check
    split
    · split
      · next yes =>
        intro h
        cases h
        exact ⟨yes.2.1,yes.1,rfl,yes.2.2⟩
      · simp
    · simp
  · rintro ⟨gate,same,rfl,left,right⟩
    obtain ⟨s,ok⟩ := (stopped_iff program help).mp left
    obtain ⟨_,_,_,_,cut,_⟩ := StreamRecord.header_stop program help ok
    have lt := ((StreamLimit.cut_iff ..).mp cut).1
    rw [check,ite_eq_left lt,ite_eq_left ⟨same,gate,left,right⟩]

theorem header_erases (ok : check program help x z a = some (.header k)) :
    x.clock = .empty ∧ z.clock = .empty ∧ x.wire = none ∧ z.wire = none ∧
    k < (header program x).size ∧ x.native.out = (header program x).extract 0 k ∧
    z.native.out = x.native.out ∧
    ∃ t u, StreamCapture.recover x.native = some (.stdout t) ∧
      StreamCapture.recover z.native = some (.stdout u) := by
  obtain ⟨_,same,rfl,⟨_,l⟩,_,r⟩ := (header_iff program help).mp ok
  obtain ⟨lc,lw,t,lt,cut,_⟩ := StreamRecord.header_stop program help l
  obtain ⟨rc,rw,u,rt,_⟩ := StreamRecord.header_stop program help r
  obtain ⟨size,out⟩ := (StreamLimit.cut_iff ..).mp cut
  exact ⟨lc,rc,lw,rw,size,out.symm,same.symm,t,u,lt,rt⟩

theorem header_free (ok : check program help x z a = some (.header k)) (other : Limit) :
    check program help x z other = some (.header k) := by
  obtain ⟨gate,same,rfl,⟨s,l⟩,u,r⟩ := (header_iff program help).mp ok
  exact (header_iff program help).mpr ⟨gate,same,rfl,
    ⟨s,StreamEmission.header_independent program help gate l other⟩,
    ⟨u,StreamEmission.header_independent program help (y := mate x z) gate r other⟩⟩

end RegexRel.SourceRelation.Checked.Coupled
