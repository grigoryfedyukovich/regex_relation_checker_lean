module

public import RegexRel.SourceRelation.Checked.CoupledVerdict

/-! A single admitted returning run suffices for every common file size,
including cuts that destroy both reports, cuts that leave either side
alone, and the entire final interval of successful writes. -/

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


open StreamEmission (sampleInput generated_header signal)

def realize (n : Native) (k t : Nat) : Native :=
  if k < n.out.size then signal n.out k t else n

def expected (n m : Native) (k : Nat) : Range :=
  if k < max n.out.size m.out.size then .exact k else .atLeast (max n.out.size m.out.size)

theorem realize_written (n : Native) (k t : Nat) (good : 0 < t ∧ t < 2^64) :
    Written n (realize n k t) k := by
  unfold realize
  split
  · exact .inr ⟨‹_›,t,good.1,good.2,rfl⟩
  · exact .inl ⟨by omega,rfl⟩

/-- On the report branch both devices receive the exact checked bytes.
No side is required to stop first. -/
theorem all_reports {s : Delivery.Seen} {b : Pair} {m : Native}
    (ok : full program help x a = some (s,b)) (other : observe 0 b.guardedSeen = some m)
    (paid : (header program x).size ≤ k)
    (t u : Nat) (left : 0 < t ∧ t < 2^64) (right : 0 < u ∧ u < 2^64) :
    let y := {x with native := realize x.native k t}
    let g : Other := ⟨realize m k u,x.clock,some b.guardedFile⟩
    check program help y g a =
      some (.report ⟨expected x.native m k,x.native,m,b⟩) := by
  have l := realize_written x.native k t left
  have r := realize_written m k u right
  obtain ⟨lo,hi,_⟩ := common_status program help (x := x) (n := x.native) ok other
  have q : infer (realize x.native k t) (realize m k u) = expected x.native m k :=
    inferred lo hi l r
  dsimp only
  rw [← q]
  exact complete program help (x := {x with native := realize x.native k t})
    (z := ⟨realize m k u,x.clock,some b.guardedFile⟩) (a := a) (k := k)
    ⟨paid,rfl,rfl,⟨s,ok,other⟩,l,r⟩

/-- Erasing the analysis evidence at a header failure never requires a
counterfactual budget and imposes no equality on the thread numbers. -/
theorem all_headers {s : Delivery.Seen} {b : Pair}
    (ok : full program help x a = some (s,b)) (short : k < (header program x).size)
    (t u : Nat) (left : 0 < t ∧ t < 2^64) (right : 0 < u ∧ u < 2^64) (any : Limit) :
    check program help (sampleInput program x k t) ⟨signal x.native.out k u,.empty,none⟩ any =
      some (.header k) := by
  have l := generated_header program help ok left.1 left.2 short
  have r := generated_header program help ok right.1 right.2 short
  have gate := ((full_iff program help).mp ok).1
  have size : k < x.native.out.size := by
    obtain ⟨out,_,_,_,body,eq⟩ := StreamEmission.original program help ok
    rw [out,eq,ByteArray.size_append]
    omega
  have out := (StreamEmission.generated_signal left.1 left.2 size).2.1
  apply header_free program help (a := a) _ any
  rw [sampleInput,ite_eq_left short] at l r ⊢
  exact (header_iff program help).mpr ⟨gate,rfl,out.symm,⟨_,l⟩,⟨_,r⟩⟩

/-- Holding the arguments and budget fixed, the event bytes are forced
by the same worker run that supplies the guarded publication. -/
theorem measured (ok : check program help x z a = some (.report c)) :
    ∃ file rows l p s, x.wire = some file ∧ z.wire = some c.pair.guardedFile ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      ClockSites.Backed [] rows ∧ x.clock = ClockWire.encode (ClockSites.readings s.timed.trace) ∧
      z.clock = ClockWire.encode (ClockSites.readings s.timed.trace) ∧
      s.timed.trace.valid = true ∧ MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      CommandWitness.Exact program.base.base.path s ∧
      ReportLanguages.Returned program.base x.lim c.pair l p s := by
  obtain ⟨_,same,wire,⟨o,whole,_⟩,_⟩ := (smallest program help ok).1
  let y := {x with native := c.original}
  have run : RecordCommand.check program help y a = some (.main o (.report c.pair)) := by
    obtain ⟨_,_,lo,hi,_⟩ := StreamEmission.original program help whole
    unfold full at whole
    simp only [guard,ite_eq_left (And.intro lo hi),Bind.bind,pure,Option.bind_some] at whole
    obtain ⟨r,ran,eq⟩ := Option.bind_eq_some_iff.mp whole
    cases r with
    | auxiliary => contradiction
    | main obs ans =>
      cases ans with
      | stopped => contradiction
      | report b =>
        change some (obs,b) = some (o,c.pair) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ran
  obtain ⟨_,_,rows,file,l,p,s,_,_,_,_,backed,present,replay,lang,clock,valid,fit,polls,path,_⟩ :=
    RecordCommand.report program help run
  exact ⟨file,rows,l,p,s,present,wire,replay,backed,clock,same.trans clock,valid,fit,polls,path,lang⟩

end RegexRel.SourceRelation.Checked.Coupled
