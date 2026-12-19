module

public import RegexRel.MatchArena
public import RegexRel.MatchRelB2Language

@[expose] public section
namespace RegexRel.MatchRelB3

open MatchArena (Room Ready)
open MatchConfig (Job Checked Typed Sized request startup request_limits)
open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa)
open RustNfaCompile (SourceAdmissible stateCost edgeCost fromExpr)
open RustParserAnchors (eraseAnchors)

/-- On a compiler-admissible expression, modeled shortage is precisely a
    deficient state-slot count, index width, or edge-slot count. -/
theorem plan_shortage (resources : Resources) (expr : Expr)
    (admitted : SourceAdmissible resources.wordMax expr) :
    fromExpr resources (eraseAnchors expr) = none ↔
      resources.stateSlots < stateCost resources.wordMax expr ∨
        resources.wordMax < stateCost resources.wordMax expr ∨
        resources.edgeSlots < edgeCost resources.wordMax expr := by
  have canBuild : (∃ graph, fromExpr resources (eraseAnchors expr) = some graph) ↔
      Room resources expr := by
    rw [MatchArena.erased_compiles]
    exact ⟨fun fit => fit.2, fun room => ⟨admitted, room⟩⟩
  have notReady : fromExpr resources (eraseAnchors expr) = none ↔ ¬ Room resources expr := by
    cases built : fromExpr resources (eraseAnchors expr) with
    | none => simp only [built, reduceCtorEq, exists_false, false_iff] at canBuild
              simp only [canBuild, not_false_eq_true]
    | some graph =>
      have ready := canBuild.mp ⟨graph, built⟩
      simp [ready]
  rw [notReady]
  unfold Room
  omega

/-- Successful startup supplies the widths needed to derive the graph plan
    from the original pattern. The Ready witness fixes both orientations and
    their exact dimensions. -/
theorem plan_ready_iff (job : Job) (config : Checked) (bytes : ByteArray)
    (render : RegexConfig.Error → String) (platform : 100000 ≤ job.rs.wordMax)
    (typed : Typed job.rs.wordMax job.flags) (started : startup render job = .ok (config, bytes)) :
    let q := request job config
    match ParserSites.parse q.policy q.pattern with
    | .error fault => ¬ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList ∧
        ∀ (run : MatchOrient.Run),
          MatchArena.directAnalyze job.rs q run = some (.inl (MatchCLI.rejectedBy q run.t fault.report))
    | .ok tree =>
      let expr := tree.expr
      ((∃! graph, Ready job.rs expr graph) ↔
        stateCost job.rs.wordMax expr ≤ job.rs.stateSlots ∧
        stateCost job.rs.wordMax expr ≤ job.rs.wordMax ∧
        edgeCost job.rs.wordMax expr ≤ job.rs.edgeSlots) ∧
      (fromExpr job.rs (eraseAnchors expr) = none ↔
        job.rs.stateSlots < stateCost job.rs.wordMax expr ∨
        job.rs.wordMax < stateCost job.rs.wordMax expr ∨
        job.rs.edgeSlots < edgeCost job.rs.wordMax expr) := by
  have size := MatchArena.startup_size platform typed started
  have limits := request_limits job config size
  have wordPositive := Nat.le_trans limits.1 limits.2.1
  dsimp only
  have parsed := MatchRelB2.parsed_language (request job config) wordPositive limits.2.2.2.2.2
  cases outcome : ParserSites.parse (request job config).policy (request job config).pattern with
  | error fault =>
    rw [outcome] at parsed
    exact ⟨parsed.2.2.1, parsed.2.2.2 job.rs⟩
  | ok tree =>
    rw [outcome] at parsed
    exact ⟨MatchArena.allocated_iff size outcome, plan_shortage job.rs tree.expr parsed.2.2.2.1⟩

end RegexRel.MatchRelB3
