module

public import RegexRel.SourceRelation.Checked.QualifiedProcess
public import RegexRel.SourceRelation.Checked.FrameLimit

/-! A request determines the graph plan and a byte reservation before
the first poll. With that plan fixed, bounded acceptance is equivalent
to a complete execution with its exact wire image and process. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.BudgetedOutput

open SourceMatch RelationEvidence
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open Resource.LiveStorage (Policy)
open QualifiedProcess (allocate preflight automatic Certified)

variable {ctx : Canonical.Context} {program : Pipeline.Program ctx.pin.mir}
  {p : Policy} {x : Request} {q : QueryInput} {b : Prepared}
  {context : Context} {file : ByteArray} {events : List Clock.Event} {out : MatchCLI.Process}

def reserve (ctx : Canonical.Context) (p : Policy) (x : Request) (q : QueryInput)
    (b : Prepared) (limit : Nat) : Nat :=
  QualifiedProcess.publication p (FrontendStorage.reserve q) x q b ctx.cfg.cap.toNat limit

def choose (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (x : Request) (ceiling : Prepared → Nat) :
    Option (QueryInput × Prepared) := do
  let (input,graph,_) ← automatic ctx program p x
  if reserve ctx p x input graph (ceiling graph) < 2^64 then some (input,graph) else none

variable {ceiling : Prepared → Nat}

theorem choose_iff :
    choose ctx program p x ceiling = some (q,b) ↔
      (∃ cost, automatic ctx program p x = some (q,b,cost)) ∧
      reserve ctx p x q b (ceiling b) < 2^64 := by
  unfold choose
  constructor
  · intro ok
    obtain ⟨⟨a,g,n⟩,made,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · rename_i bound
      cases ok
      exact ⟨⟨n,made⟩,bound⟩
    · contradiction
  · rintro ⟨⟨n,made⟩,bound⟩
    simp only [made,Bind.bind,Option.bind_some,bound,↓reduceIte]

theorem ready (ok : choose ctx program p x ceiling = some (q,b)) :
    preflight (allocate ctx q) program p x (reserve ctx p x q b (ceiling b)) = some (q,b) := by
  obtain ⟨⟨n,made⟩,bound⟩ := choose_iff.mp ok
  obtain ⟨threshold,_,_⟩ := QualifiedProcess.automatic_run made
  apply (threshold _).mpr
  refine ⟨bound,?_⟩
  rw [(QualifiedProcess.automatic_iff.mp made).2]
  exact Nat.le_max_left _ _

theorem minimal_slots (ok : choose ctx program p x ceiling = some (q,b))
    (r : RustNfaArena.Resources) (fits : FrontendStorage.layouts r q = true) :
    (allocate ctx q).first.stateSlots ≤ r.stateSlots ∧
      (allocate ctx q).second.edgeSlots ≤ r.edgeSlots := by
  obtain ⟨⟨_,made⟩,_⟩ := choose_iff.mp ok
  exact (QualifiedProcess.automatic_run made).2.1 r fits

/-- Exact admission interval when the caller requests a larger budget. -/
theorem allowance (ok : choose ctx program p x ceiling = some (q,b)) (n : Nat) :
    (preflight (allocate ctx q) program p x n = some (q,b) ∧
      reserve ctx p x q b (ceiling b) ≤ n) ↔
    reserve ctx p x q b (ceiling b) ≤ n ∧ n < 2^64 := by
  have fit := ready ok
  have least := ((QualifiedProcess.budget_range fit _).mp fit).2
  rw [QualifiedProcess.budget_range fit]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,least.trans h.1⟩,h.1⟩⟩

/-- The evidence reader uses exactly one parse and one construction. -/
def read (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (context : Context) (ceiling : Prepared → Nat) (events : List Clock.Event)
    (file : ByteArray) : Option MatchCLI.Process := do
  let (_,graph) ← choose ctx program p context.request ceiling
  QualifiedProcess.consume ctx context graph events file

theorem read_iff :
    read ctx program p context ceiling events file = some out ↔
      ∃ input graph, choose ctx program p context.request ceiling = some (input,graph) ∧
        QualifiedProcess.inspect (allocate ctx input) context program p
          (reserve ctx p context.request input graph (ceiling graph)) events file = some out := by
  unfold read
  constructor
  · intro ok
    obtain ⟨⟨input,graph⟩,planned,ok⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨input,graph,planned,?_⟩
    simp only [QualifiedProcess.inspect,ready planned,Bind.bind,Option.bind_some]
    exact ok
  · rintro ⟨input,graph,planned,ok⟩
    simp only [QualifiedProcess.inspect,ready planned,Bind.bind,Option.bind_some] at ok
    rw [planned]
    exact ok

def bytes (ctx : Canonical.Context) (context : Context) (b : Prepared) (seen : Observed.Run b) :
    ByteArray :=
  let i := inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat seen.timed.trace.clock
  ⟨(Wire.encode (expected context i).header seen.rows).toArray⟩

def process (ctx : Canonical.Context) (context : Context) (b : Prepared) (seen : Observed.Run b) :
    MatchCLI.Process :=
  let env := Observed.configure ctx seen.timed.trace
  let r := RustNfaBackend.project b.profile seen.timed.worker
  ⟨Publication.code env.options r,
    Publication.frame context.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      env.options context.request b r, ByteArray.empty⟩

def Fits (ctx : Canonical.Context) (context : Context) (b : Prepared) (seen : Observed.Run b) : Prop :=
  seen.rows.length ≤ context.limits.records ∧ (bytes ctx context b seen).size ≤ context.limits.bytes

variable {seen : Observed.Run b}

theorem wire_iff (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat events = some seen) :
    Wire.readFile context (inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      seen.timed.trace.clock) file = some seen.timed.worker ↔
    Fits ctx context b seen ∧ file = bytes ctx context b seen := by
  have iff := Wire.file_iff_observed (ctx := context) (file := file) program.base.worker observed
  dsimp only at iff
  rw [iff]
  constructor
  · rintro ⟨size,rows,data⟩
    have eq : file = bytes ctx context b seen := by
      cases file
      unfold bytes
      congr 1
      exact Array.toList_inj.mp (by simpa using data)
    exact ⟨⟨rows,eq ▸ size⟩,eq⟩
  · rintro ⟨⟨rows,size⟩,rfl⟩
    exact ⟨size,rows,by simp [bytes]⟩

/-- Accepted bytes determine the entire timed execution, including the
poll sites checked against local evidence and the absence of a suffix. -/
theorem extract (accepted : read ctx program p context ceiling events file = some out) :
    ∃ input, ∃ graph : Prepared, ∃ actual : Observed.Run graph,
      choose ctx program p context.request ceiling = some (input,graph) ∧
      Observed.inspect program.base.image graph ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events =
        some actual ∧ actual.timed.remaining = [] ∧ Fits ctx context graph actual ∧
      file = bytes ctx context graph actual ∧ out = process ctx context graph actual := by
  obtain ⟨a,g,planned,ok⟩ := read_iff.mp accepted
  have front := (QualifiedProcess.preflight_iff.mp (ready planned)).1
  obtain ⟨q,b,record,timed,prepared,received,verified,_,done,delivered⟩ :=
    SourceProcess.inspected (QualifiedProcess.inspect_iff.mp ok).2
  cases front.symm.trans prepared
  have observed := ((timed_iff_inspected program.base.worker).mp verified).2
  have raw := SourceProcess.checked_file received verified
  obtain ⟨fit,equal⟩ := (wire_iff (ctx := ctx) (program := program) observed).mp raw
  refine ⟨a,g,⟨timed,record.payload⟩,planned,observed,done,fit,equal,?_⟩
  simp only [checkDelivery,verified,Bind.bind,Option.bind_some] at delivered
  exact (Option.some.inj delivered).symm

/-- Construct the bounded record from the observed run, even when the
search stopped before any language verdict became available. -/
theorem complete (sizing : context.byteSize = Wire.measured)
    (planned : choose ctx program p context.request ceiling = some (q,b))
    (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) (done : seen.timed.remaining = []) (fit : Fits ctx context b seen) :
    read ctx program p context ceiling events (bytes ctx context b seen) =
      some (process ctx context b seen) := by
  let env := allocate ctx q
  let i := inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat seen.timed.trace.clock
  let trust := expected context i
  let record := Schema.wrap trust seen.rows
  have bound : Schema.Bound trust record := by
    refine ⟨rfl,rfl,rfl,?_,rfl,fit.1,rfl⟩
    change context.byteSize trust.header seen.rows ≤ context.limits.bytes
    rw [sizing]
    simpa only [bytes,ByteArray.size,List.size_toArray,Wire.measured,trust,i] using fit.2
  have timed : checkTimed context b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record =
      some seen.timed := (timed_iff_inspected program.base.worker).mpr ⟨bound,observed⟩
  have received : SourceProcess.recover context i (bytes ctx context b seen) = some record := by
    have checked : check i seen.rows = some seen.timed.worker :=
      (Observed.inspect_exact program.base.worker observed).2.2.2.2.2
    have pos := (check_sound checked).1
    simp only [check,pos,↓reduceIte] at checked
    obtain ⟨cursor,started,verified⟩ := Option.bind_eq_some_iff.mp checked
    have removed : Wire.remove (Wire.header trust.header) (bytes ctx context b seen).data.toList =
        some (seen.rows.flatMap Wire.row) := Wire.remove_iff.mpr (by simp [bytes,Wire.encode,trust,i])
    simp only [SourceProcess.recover,fit.2,pos,and_self,↓reduceIte]
    rw [show expected context i = trust from rfl]
    simp only [removed,Bind.bind,Option.bind_some,started,SourceProcess.collect_complete verified fit.1]
    rfl
  have good := ready planned
  have accepted := SourceProcess.inspect_complete (ctx := env)
    (QualifiedProcess.preflight_iff.mp good).1 received timed done
  apply read_iff.mpr
  refine ⟨q,b,planned,QualifiedProcess.inspect_iff.mpr ⟨⟨q,b,good⟩,?_⟩⟩
  rw [accepted]
  change checkDelivery context ctx.options b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events record = some (process ctx context b seen)
  simp only [checkDelivery,timed,Bind.bind,Option.bind_some]
  rfl

theorem read_exact (sizing : context.byteSize = Wire.measured)
    (planned : choose ctx program p context.request ceiling = some (q,b))
    (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) :
    read ctx program p context ceiling events file = some out ↔
      seen.timed.remaining = [] ∧ Fits ctx context b seen ∧
      file = bytes ctx context b seen ∧ out = process ctx context b seen := by
  constructor
  · intro ok
    obtain ⟨a,g,actual,made,ran,rest⟩ := extract ok
    cases planned.symm.trans made
    cases observed.symm.trans ran
    exact rest
  · rintro ⟨done,fit,rfl,rfl⟩
    exact complete sizing planned observed done fit

theorem budget_refusal (sizing : context.byteSize = Wire.measured)
    (planned : choose ctx program p context.request ceiling = some (q,b))
    (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen)
    (small : context.limits.records < seen.rows.length ∨
      context.limits.bytes < (bytes ctx context b seen).size) :
    read ctx program p context ceiling events file = none := by
  cases answer : read ctx program p context ceiling events file with
  | none => rfl
  | some result =>
    have fit := ((read_exact sizing planned observed).mp answer).2.1
    exact (small.elim (Nat.not_lt_of_le fit.1) (Nat.not_lt_of_le fit.2)).elim

theorem certify_run (planned : choose ctx program p x ceiling = some (q,b))
    (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) :
    Certified (Observed.configure (allocate ctx q) seen.timed.trace) program p x q b
      (reserve ctx p x q b (ceiling b)) seen.timed.worker := by
  obtain ⟨worker,actual,cert⟩ := QualifiedProcess.certify
    (ctx := Observed.configure (allocate ctx q) seen.timed.trace) (program := program) (ready planned) rfl
  have ran := (Observed.inspect_exact program.base.worker observed).2.2.2.2.1
  cases actual.symm.trans ran
  exact cert

/-- Neither the witness, timing values nor an estimate of the final
string length is needed to calculate these charges. -/
def frameSize (ctx : Canonical.Context) (b : Prepared) : Nat :=
  FrameLimit.limit ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat b

def work (ctx : Canonical.Context) (p : Policy) (b : Prepared) : Nat :=
  FrameLimit.workLimit p (frameSize ctx b)

def budget (ctx : Canonical.Context) (p : Policy) (x : Request) (q : QueryInput) (b : Prepared) : Nat :=
  reserve ctx p x q b (work ctx p b)

def plan (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (x : Request) :=
  choose ctx program p x (work ctx p)

def inspect (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir) (p : Policy)
    (context : Context) (events : List Clock.Event) (file : ByteArray) :=
  read ctx program p context (work ctx p) events file

/-- An independent allowance for the source buffer and timing replacement
fits even while two growing output buffers coexist. -/
structure Covered (ctx : Canonical.Context) (p : Policy) (x : Request)
    (q : QueryInput) (b : Prepared) (count : Nat) (r : RustNfaBackend.BackendReport) : Prop where
  size : count ≤ frameSize ctx b
  representable : budget ctx p x q b < 2^64
  live : ∀ witness old fresh extra : Nat,
    witness ≤ p.vector.slots (QualifiedProcess.reportBytes r) →
    old ≤ p.vector.slots count → fresh ≤ p.vector.slots count →
    extra ≤ FrameLimit.scratch p (frameSize ctx b) →
    FrontendStorage.resident q b + witness + (old + fresh + extra) ≤ budget ctx p x q b

theorem covers (policy : context.policy = ctx.cfg.policy)
    (planned : plan ctx program p context.request = some (q,b))
    (observed : Observed.inspect program.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) :
    Covered ctx p context.request q b (process ctx context b seen).out.size
      (RustNfaBackend.project b.profile seen.timed.worker) := by
  have cert := certify_run planned observed
  have valid := (Observed.inspect_exact program.base.worker observed).2.1
  have bound : (process ctx context b seen).out.size ≤ frameSize ctx b := by
    simp only [process,policy]
    have fit := FrameLimit.certified cert (Clock.valid_clock _ valid).2
    exact fit
  refine ⟨bound,(choose_iff.mp planned).2,?_⟩
  intro witness old fresh extra w o n h
  have mono : Monotone p.vector.slots := fun _ _ le =>
    Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  have kept : witness ≤ p.vector.frozen 1 (WitnessReplay.allowance ctx.cfg.cap.toNat) := by
    simp only [Resource.LiveStorage.Growth.frozen,one_mul]
    exact
      w.trans (mono (QualifiedProcess.report_bound (ctx := Observed.configure (allocate ctx q) seen.timed.trace) cert))
  have copy := Resource.LiveStorage.Growth.relocation_fits p.vector 1 (frameSize ctx b)
    old fresh (o.trans (mono bound)) (n.trans (mono bound))
  simp only [one_mul] at copy
  have extraFit := (Nat.add_le_add copy h).trans
    (FrameLimit.scratch_fits p (frameSize ctx b) cert.trace.adequatePolicy)
  exact (Nat.add_le_add (Nat.add_le_add cert.front.live kept) extraFit).trans
    (Nat.le_max_right ..)

/-- The prior post-render test is entailed by the input plan. -/
theorem inspect_output (policy : context.policy = ctx.cfg.policy)
    (accepted : inspect ctx program p context events file = some out) :
    ∃ input graph, plan ctx program p context.request = some (input,graph) ∧
      QualifiedProcess.inspectOutput (allocate ctx input) context program p
        (budget ctx p context.request input graph) (work ctx p graph) events file = some out ∧
      out.out.size ≤ frameSize ctx graph := by
  obtain ⟨input,graph,seen,planned,ran,_,_,_,reported⟩ := extract accepted
  have fit := (covers (context := context) policy planned ran).size
  rw [← reported] at fit
  refine ⟨input,graph,planned,QualifiedProcess.output_iff.mpr ⟨?_,
    fit.trans (FrameLimit.le_workLimit _ _),input,graph,ready planned,le_rfl⟩,fit⟩
  obtain ⟨a,g,made,ok⟩ := read_iff.mp accepted
  cases planned.symm.trans made
  exact ok

end RegexRel.SourceRelation.Checked.BudgetedOutput
