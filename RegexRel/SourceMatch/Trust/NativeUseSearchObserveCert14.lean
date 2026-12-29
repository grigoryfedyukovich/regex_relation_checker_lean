module

public import RegexRel.SourceMatch.Trust.NativeUseSearchEntryCert14

/-! A checked layout also simulates runs with partial resources.
    Any Boolean answer is sound under the transition bound. A
    timeout or state-limit exit is reported without a Boolean. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchObserveCert14

open NativeParserStore14 (Arena)
open NativeUseSearchDrive14 (Context Matches Report)
open NativeUseSearchDecision14 (Relation answer overlap)
open RustSearchMachine (Query)
open SourceRelation.Checked.CapturedKeys14 (Image)

def typedAnswer (query : Query) : RustSearchDriver.Stop → Option Bool
  | .exhausted => some (!overlap query)
  | .found _ => some (overlap query)
  | .timeoutHead _ | .timeoutExpansion _ _ | .stateLimit _ _ => none

theorem answers_match {query : Query} {physical : NativeUseSearchDrive14.Stop} {logical : RustSearchDriver.Stop}
    (agrees : Matches physical logical) :
    answer query physical = typedAnswer query logical := by
  cases physical <;> cases logical <;> first | rfl | contradiction

theorem runs {raw manifest keyRows rows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {arena : Arena} {layout : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query} {cap timeout wordMax : Nat}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (valid : arena.Valid) (graphs : NativeUseSearchNext14.GraphsAt arena.u arena.kept query ctx.scan.views)
    (start : NativeUseSearchStart14.At arena.u query views)
    (arithmetic : cap*RustSearchResources.fanout query ≤ wordMax)
    (ready : NativeUseSearchEntryCert14.ready ctx arena layout views cap timeout = true) :
    ∃ physical logical,
      NativeUseSearchDrive14.run ctx arena layout views cap = some physical ∧
      RustSearchDriver.run ctx.scan.profile cap (1000000*timeout) ctx.scan.clock = some logical ∧
      RustSearchDriver.StoreSafe ctx.scan.profile cap logical ∧ Matches physical.reason logical.reason ∧
      NativeUseSearchDecision14.decideRelation ctx arena layout views cap = typedAnswer query logical.reason ∧
      ∀ bit, typedAnswer query logical.reason = some bit → (bit = true ↔ Relation query ctx.scan.profile) := by
  obtain ⟨initial,before,positive,frame,native,typed,world,checked⟩ :=
    NativeUseSearchEntryCert14.boots keys program valid graphs start ready
  obtain ⟨logical,ran,safe⟩ := RustSearchDriver.run_admitted ctx.scan.profile cap (1000000*timeout)
    (RustSearchResources.fanout query) wordMax ctx.scan.clock positive arithmetic (RustSearchResources.outgoing_bound query)
  have drove : RustSearchDriver.drive ctx.scan.profile cap (1000000*timeout) ctx.scan.clock cap before = some logical := by
    simpa [RustSearchDriver.run,typed] using ran
  obtain ⟨physical,trace⟩ := NativeUseSearchDriveCert14.trace im keys advance program frame rfl world checked drove
  obtain ⟨reported,_,agrees⟩ := NativeUseSearchDrive14.run_refines positive native typed trace
  have mapped : NativeUseSearchDecision14.decideRelation ctx arena layout views cap = typedAnswer query logical.reason := by
    simp only [NativeUseSearchDecision14.decideRelation,reported,Option.bind_eq_bind,Option.bind_some,answers_match agrees]
  refine ⟨physical,logical,reported,ran,safe,agrees,mapped,?_⟩
  intro bit hasAnswer
  have definitive : RustSearchResources.Definitive logical := by
    cases stop : logical.reason <;> simp_all [typedAnswer,RustSearchResources.Definitive]
  have correct := NativeUseSearchLanguage14.definitive_correct ctx.scan.profile positive arithmetic ran definitive
  have reflects := NativeUseSearchVerdict14.transfer agrees correct
  obtain ⟨actual,answered,sound⟩ := NativeUseSearchDecision14.answer_correct reflects
  have same := Option.some.inj (answered.symm.trans ((answers_match agrees).trans hasAnswer))
  exact same ▸ sound

end RegexRel.SourceMatch.Trust.NativeUseSearchObserveCert14
