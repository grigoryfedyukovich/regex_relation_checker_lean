module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.ClassEscape
public import RegexRel.SourceMatch.Trust.Outgoing
public import RegexRel.SourceRelation.Checked.ProductOwnership
public import RegexRel.SourceRelation.Checked.WitnessReplay
public import RegexRel.SourceRelation.Checked.SourceProcess

/-! Execution with decoded class and literal handlers, interval representatives,
owned search state on both branches and predecessor replay on returned words.
The admissions share one MIR input. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Pipeline

open RegexAbsenceCertificate (Prepared)
open SourceMatch

structure Program (mir : String) where
  base : SourceProcess.Program mir
  parser : Trust.ClassEscape.Image mir
  same : parser.base = base.frontend.grammar
  labels : Trust.Outgoing.Program
  outgoing : Trust.Outgoing.decode mir = some labels
  pair : ProductOwnership.Program
  owns : ProductOwnership.decode mir = some pair
  validator : WitnessReplay.Program mir

def load (mir : String) : Option (Program mir) := do
  let parser ← Trust.ClassEscape.decode mir
  let validator ← WitnessReplay.decode mir
  match hc : Trust.Compiler.decode mir with
  | none => none
  | some compiler =>
    match hi : Checked.decode mir with
    | none => none
    | some image =>
      match hf : Trust.StorageFrames.checkedDecode mir with
      | none => none
      | some frame =>
        match hl : Trust.Outgoing.decode mir with
        | none => none
        | some labels =>
          match hp : ProductOwnership.decode mir with
          | none => none
          | some pair =>
            let base : SourceProcess.Program mir := ⟨⟨parser.base,compiler,hc⟩,image,hi,frame,hf⟩
            some ⟨base,parser,rfl,labels,hl,pair,hp,validator⟩

variable {mir : String}

def workers (p : Program mir) : Workers
  | .single _ => Trust.Outgoing.owned p.labels p.base.frame p.base.image
  | .product k l r =>
    ProductOwnership.executeWith (Trust.Outgoing.letters p.labels (.product k l r)) p.pair p.base.image

theorem workers_agree (p : Program mir) (b : Prepared) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (safe : Resource.prepareCheck cap b = true) :
    workers p b.query b.profile cap deadline clock =
      Checked.execute p.base.image b.profile cap deadline clock := by
  cases b with
  | mk q profile =>
    cases q with
    | single g =>
      exact (Trust.Outgoing.owned_exact p.outgoing _ _ _ _ _ _).trans
        (SourceProcess.workers_agree p.base ⟨.single g,profile⟩ _ _ _ safe)
    | product k l r =>
      exact (ProductOwnership.executeWith_exact (Trust.Outgoing.letters_exact p.outgoing profile)
        p.pair p.base.image profile cap deadline clock).trans
        (ProductOwnership.execute_exact p.base.worker p.owns profile cap deadline clock safe)

def finish (ctx : Canonical.Context) (p : Program ctx.pin.mir) (b : Prepared) :
    Option AnalysisReturn := do
  let found ← workers p b.query b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  let checked ← WitnessReplay.validateRun p.validator b ctx.cfg.cap.toNat found
  pure (match checked with
    | .ok report => .success report
    | .error text => .invalidWitness text)

theorem finish_exact (ctx : Canonical.Context) (p : Program ctx.pin.mir) (b : Prepared)
    (safe : Resource.prepareCheck ctx.cfg.cap.toNat b = true) :
    finish ctx p b = Checked.finish (Process.workers p.base.image) ctx b := by
  simp only [finish,Checked.finish,workers_agree p b _ _ _ safe,Process.workers]
  cases ran : Checked.execute p.base.image b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock with
  | none => rfl
  | some worker =>
    simp only [Bind.bind,Option.bind_some,
      WitnessReplay.validate_run_exact p.validator b p.base.worker ctx.accepted.2.2 ran,
      WitnessReplay.pinned_exact p.validator (SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded)]
    rfl

def guarded (ctx : Canonical.Context) (p : Program ctx.pin.mir) (b : Prepared) :=
  if Resource.prepareCheck ctx.cfg.cap.toNat b then finish ctx p b else none

theorem guarded_exact (ctx : Canonical.Context) (p : Program ctx.pin.mir) (b : Prepared) :
    guarded ctx p b = if Resource.prepareCheck ctx.cfg.cap.toNat b then
      Checked.finish (SourceProcess.workers p.base) ctx b else none := by
  unfold guarded
  split
  · rename_i safe
    rw [finish_exact ctx p b safe]
    simp only [Checked.finish,Process.workers,SourceProcess.workers_agree p.base b _ _ _ safe]
  · rfl

def analyze (ctx : Canonical.Context) (p : Program ctx.pin.mir) (x : RelationModel.Request) :
    Option AnalysisReturn := do
  let selector ← SourceBridgeSelector.decode SourceMatch.Fix04.runner
  let route ← selector.resolve ctx.route
  if route ≠ canonical then none else
    match ← Trust.ClassEscape.read p.parser ctx.cfg x with
    | .error error => return .frontend error
    | .ok query =>
      let b ← Trust.Frontend.build p.base.frontend ctx.first query
      guarded ctx p b

theorem analyze_exact (ctx : Canonical.Context) (p : Program ctx.pin.mir) (x : RelationModel.Request) :
    analyze ctx p x = SourceProcess.analyze ctx p.base x := by
  simp only [analyze,SourceProcess.analyze,Trust.ClassEscape.read_exact _ _ _ _ p.same,guarded_exact]
  rfl

variable {ctx : Canonical.Context} {p : Program ctx.pin.mir} {x : RelationModel.Request}
  {query : RegexScalarCodec.QueryInput} {b : Prepared}

theorem from_text (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked p.base.frontend ctx.cfg ctx.first x = some (query,b)) :
    ∃ report, analyze ctx p x = some (.success report) ∧
      AnalysisResult (Process.workers p.base.image) ctx x query b report := by
  rw [analyze_exact]
  exact SourceProcess.from_text width same accepted

theorem success_iff (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (report : RustNfaBackend.BackendReport) :
    analyze ctx p x = some (.success report) ↔
      ∃ query b, Trust.Frontend.checked p.base.frontend ctx.cfg ctx.first x = some (query,b) ∧
        AnalysisResult (Process.workers p.base.image) ctx x query b report := by
  rw [analyze_exact]
  exact SourceProcess.success_iff width same report

end RegexRel.SourceRelation.Checked.Pipeline
