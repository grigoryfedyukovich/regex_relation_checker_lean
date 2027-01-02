import RegexRel.OneReader.ForwardCliDefaultControls
import RegexRel.OneReader.ForwardCliDefaultOutput
import RegexRel.OneReader.RelationCliJsonExact

/-! Close the default Forward JSON caller on its installed analysis answer.
The published bytes are the checked edits of serde's draft. Exit policy
uses the live rule, default inconclusive code and returned verdict. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Output
open ClosedRegistry (Setup)
open RelationCliJson (Services Shell PatchInput finalFrame rendering beforeTime newTime ok)
open RelationCliPolicy (rulePacket statusPacket)
open RelationCliExit (beforeDrops drops Ready)
open ValueMemory (E4V Memory BoxAccess plain plainBox allowed)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

structure Checks (cli img : Array String) : Prop where
  layout : BaseReport.refreshLayout img = true
  refresh : BaseReport.refreshCapture.check img = true
  typed : Refresh.admitted Refresh.text = true
  patch : RelationCliPatch.check cli = true
  policy : RelationCliPolicy.policyBody.check cli = true
  yes : RelationCliPolicy.yesBody.check cli = true
  no : RelationCliPolicy.noBody.check cli = true
  verdict : ReportVerdictLeaf.gate img = true

def defaultExit (rule : MatchCLI.Rule) : MatchCLI.CI := ⟨rule,10,by decide,by decide⟩

structure SerializerInput (svc : Services) (r : Shell) (a b c d e old prior : Nat)
    (draft mid final : String) : Prop where
  serialized : svc.serialize (r.packet (beforeTime a b c d e old prior)) = some draft
  ordered : svc.start ≤ svc.finish
  first : PatchInput draft "rendering_ms" old (rendering svc) mid
  second : PatchInput mid "total_ms" prior (Refresh.total a b c d e (rendering svc)) final

def finalOutput (s : Store) (svc : Services) (r : Shell) (a b c d e old prior : Nat)
    (draft mid final : String) (rule : MatchCLI.Rule) (verdict : MatchCLI.Status) : Store :=
  drops (beforeDrops (finalFrame s r a b c d e old prior draft mid final svc) (defaultExit rule) verdict)

theorem installed_report (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (checked : Checks cli cfg.img) (svc : Services) (depth : Nat) (seed : Store)
    (command : Dispatch.Command) (verbose : Bool) (rule : MatchCLI.Rule) (verdict : MatchCLI.Status)
    (r : Shell) (a b c d e old prior : Nat) (draft mid final : String)
    (serde : SerializerInput svc r a b c d e old prior draft mid final)
    (status : r.status = statusPacket verdict) {after : Store}
    (reply : Installed.analysis cfg depth (Dispatch.name command) (Dispatch.operands command)
      (Dispatch.beforeCall (finalStartup seed command true verbose (rulePacket rule)) command) =
      some (ok (r.packet (beforeTime a b c d e old prior)),after)) :
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header true verbose (rulePacket rule)) command
    let machine := Installed.execution cfg cli (services cli cfg.img svc) depth seed command true verbose (rulePacket rule)
    let reached := after.set 102 (ok (r.packet (beforeTime a b c d e old prior)))
    let out := finalOutput reached svc r a b c d e old prior draft mid final rule verdict
    machine.run false = some out ∧
    machine.Trace plain plainBox true initial (initial.set 1 arg) out ∧
    (Installed.install cfg cli (services cli cfg.img svc) depth).CloneFreeDirectory (depth+1) (machine.job true initial) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box true initial x y →
        m.view y = out ∧ allowed [] (m.history y) = true ∧
        (∀ q t i, m.occupies y q i → m.occupies y t i → q = t) := by
  let report := r.packet (beforeTime a b c d e old prior)
  let reached := after.set 102 (ok report)
  let rendered := finalFrame reached r a b c d e old prior draft mid final svc
  obtain ⟨present,ruleAt,valueAt,ownerAt⟩ := Installed.returned_control reply
  have printed : RelationCliJson.render cli cfg.img svc reached = some rendered :=
    RelationCliJson.exact svc reached r a b c d e old prior draft mid final g.runner rfl present
      serde.serialized serde.ordered checked.layout checked.refresh checked.typed serde.second.newFit
      checked.patch serde.first serde.second
  obtain ⟨at99,_,_,_,_,_,one,two,ownerSaved⟩ :=
    RelationCliJson.observed_exact reached r a b c d e old prior draft mid final svc
  change rendered 99 = _ at at99
  change rendered 1 = _ at one
  change rendered 2 = _ at two
  change rendered 94 = _ at ownerSaved
  change reached 94 = owner at ownerAt
  have ready : Ready rendered (defaultExit rule) verdict := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [one]
      exact ruleAt
    · rw [at99]
      exact congrArg some status
    · rw [two]
      exact valueAt
    · rw [ownerSaved,ownerAt]
      intro impossible
      cases impossible
  have retired := RelationCliExit.exact ready g.runner checked.policy checked.yes checked.no checked.verdict
  exact Installed.from_reference cfg g (services cli cfg.img svc) depth seed command true verbose
    (rulePacket rule) (run_published g svc (Installed.analysis cfg depth) seed command verbose
      (rulePacket rule) reply printed retired)

theorem installed_error (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (diagnostic : RelationCliDiagnostic.check cli = true) (svc : Services) (depth : Nat) (seed : Store)
    (command : Dispatch.Command) (json verbose : Bool) (rule : MatchCLI.Rule) (error : FrontendError)
    {after : Store} (reply : Installed.analysis cfg depth (Dispatch.name command) (Dispatch.operands command)
      (Dispatch.beforeCall (finalStartup seed command json verbose (rulePacket rule)) command) =
      some (Diagnostic.inputError error,after)) :
    (Installed.execution cfg cli (services cli cfg.img svc) depth seed command json verbose (rulePacket rule)).run false =
      some (Diagnostic.finalError (after.set 102 (Diagnostic.inputError error)) error) := by
  rw [Installed.run_exact cfg g]
  exact run_diagnostic g diagnostic svc (Installed.analysis cfg depth) seed command json verbose (rulePacket rule) error reply

theorem outcome (s : Store) (svc : Services) (r : Shell) (a b c d e old prior : Nat)
    (draft mid final : String) (rule : MatchCLI.Rule) (verdict : MatchCLI.Status) :
    let out := finalOutput s svc r a b c d e old prior draft mid final rule verdict
    out 0 = .node "Ok" [.nat (MatchCLI.exitCode (defaultExit rule) verdict).toNat] ∧
    out RelationCliJson.stdoutSlot = .str (final ++ "\n") ∧
    out RelationCliJson.clockSlot =
      .node "RenderFinish" [.nat svc.finish,.node "RenderStart" [.nat svc.start,s RelationCliJson.clockSlot]] ∧
    out RelationCliJson.patchSlot =
      .node "PatchReceipt" [RelationCliPatch.dropReceipt "total_ms" prior (Refresh.total a b c d e (rendering svc)),
        .node "PatchReceipt" [RelationCliPatch.dropReceipt "rendering_ms" old (rendering svc),s RelationCliJson.patchSlot]] ∧
    out RelationCliExit.cliJournal = RelationCliExit.record (RelationCliExit.record (RelationCliExit.record
      (RelationCliExit.record (s RelationCliExit.cliJournal) 138 (.str final))
      99 (r.packet (newTime a b c d e svc))) 94 (s 94)) 1 (s 1) ∧
    out 99 = .released ∧ out 94 = .released ∧ out 1 = .released ∧ out 138 = .released ∧
    out 990 = s 990 ∧ out 991 = s 991 ∧ out 992 = s 992 ∧ out 993 = s 993 := by
  dsimp only
  let rendered := finalFrame s r a b c d e old prior draft mid final svc
  obtain ⟨exit,reportDrop,ownerDrop,cliDrop,recorded⟩ :=
    RelationCliExit.outcome_model rendered (defaultExit rule) verdict
  refine ⟨exit,?_,?_,?_,recorded,reportDrop,ownerDrop,cliDrop,?_,?_,?_,?_,?_⟩ <;>
    cases fails : MatchCLI.fails (defaultExit rule).rule verdict <;>
    simp only [finalOutput,beforeDrops,fails,ite_false,ite_true] <;> rfl

end RegexRel.OneReader.ForwardCli.DefaultStartup.Output
