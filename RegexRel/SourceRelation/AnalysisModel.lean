module

public import RegexRel.SourceRelation.AnalysisEntry
public import RegexRel.RelationModel.Endpoint

@[expose] public section
namespace RegexRel.SourceRelation

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RegexAbsenceCertificate (Prepared prepare compileOperand)
open RegexScalarCodec (QueryInput Operand)
open RustSearchExpand (ObservationSupply)
open RustSearchMachine (ProductQuery)
open RustNfaBackend (BackendReport)
open SourceMatch

theorem model_parse_operand (cfg : NativeConfig) (text : String) (tree : Parsed) :
    Parse.run cfg text = .ok tree ↔ RustParserAnchors.checkedWhole cfg.policy text = .ok tree :=
  (Parse.run_ok cfg text tree).trans (ParserSites.parse_ok _ _ _)

theorem model_compile_operand {rs : Resources} {tree : Parsed} {compiled : RustNfaBackend.Compiled}
    (ready : compileOperand rs tree.expr = some compiled) :
    compileSource rs tree = some compiled := by
  unfold compileOperand at ready
  split at ready
  · unfold compileSource
    unfold RustNfaBackend.compile at ready
    rw [Build.run, Build.fromExpr_eq]
    exact ready
  · contradiction

theorem model_prepare_binary {cfg : NativeConfig} {rs : Resources} {kind : ProductQuery}
    {left right : String} {request : QueryInput} {built : Prepared}
    (read : RelationModel.parse cfg.policy (.pair kind left right) = .ok request)
    (prepared : prepare rs request = some built) :
    ∃ trees, parsePair cfg left right = .ok trees ∧
      buildPair kind rs rs trees = some built := by
  cases leftCheck : RustParserAnchors.checkedWhole cfg.policy left with
  | error => simp [RelationModel.parse, leftCheck] at read
  | ok first =>
    cases rightCheck : RustParserAnchors.checkedWhole cfg.policy right with
    | error => simp [RelationModel.parse, leftCheck, rightCheck] at read
    | ok second =>
      have req : request = .paired kind (.source left first.expr) (.source right second.expr) := by
        simpa [RelationModel.parse, leftCheck, rightCheck] using read.symm
      subst request
      unfold prepare at prepared
      obtain ⟨a, ca, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨b, cb, finished⟩ := Option.bind_eq_some_iff.mp prepared
      have pairGraph : buildPair kind rs rs (first, second) =
          some ⟨.product kind a.nfa b.nfa, (a.side, b.side)⟩ := by
        simp [buildPair, model_compile_operand (tree := first) ca, model_compile_operand (tree := second) cb]
      exact ⟨(first, second), (parse_pair_ok _ _ _ _ _).mpr
        ⟨(model_parse_operand _ _ _).mpr leftCheck, (model_parse_operand _ _ _).mpr rightCheck⟩,
        pairGraph.trans finished⟩

theorem model_prepare_empty {cfg : NativeConfig} {rs : Resources} {pattern : String}
    {request : QueryInput} {built : Prepared}
    (read : RelationModel.parse cfg.policy (.empty pattern) = .ok request)
    (prepared : prepare rs request = some built) :
    ∃ tree, Parse.run cfg pattern = .ok tree ∧ buildOne rs tree = some built := by
  cases checked : RustParserAnchors.checkedWhole cfg.policy pattern with
  | error => simp [RelationModel.parse, checked] at read
  | ok tree =>
    have req : request = .single (.source pattern tree.expr) := by
      simpa [RelationModel.parse, checked] using read.symm
    subst request
    unfold prepare at prepared
    obtain ⟨a, compiled, finished⟩ := Option.bind_eq_some_iff.mp prepared
    have graph : buildOne rs tree = some ⟨.single a.nfa, a.side⟩ := by
      simp [buildOne, model_compile_operand (tree := tree) compiled]
    exact ⟨tree, (model_parse_operand _ _ _).mpr checked, graph.trans finished⟩

theorem analyzePrepared_evaluate (cfg : NativeConfig) (built : Prepared) (clock : ObservationSupply)
    (positive : 0 < cfg.cap.toNat)
    (counterRoom : cfg.cap.toNat * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax) :
    analyzePrepared built cfg.cap.toNat cfg.deadline.toNat clock =
      some (RelationModel.evaluate built cfg.cap.toNat cfg.deadline.toNat clock) := by
  obtain ⟨raw, ran, _⟩ := RustSearchDriver.run_admitted built.profile cfg.cap.toNat cfg.deadline.toNat
    (RustSearchResources.fanout built.query) MatchRelG3CliEndpoint.wordMax clock positive counterRoom
    (RustSearchResources.outgoing_bound built.query)
  simp [analyzePrepared_exact built _ _ _ clock positive counterRoom, RelationModel.evaluate, ran]

theorem analyzeBinary_evaluate {mir : String} {route : Route} {cfg : NativeConfig} {rs : Resources}
    {kind : ProductQuery} {left right : String} {request : QueryInput} {built : Prepared}
    (pin : Pin.check mir = true) (admitted : route.admitted cfg)
    (read : RelationModel.parse cfg.policy (.pair kind left right) = .ok request)
    (prepared : prepare rs request = some built)
    (clock : ObservationSupply)
    (counterRoom : cfg.cap.toNat * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax) :
    analyzeBinary mir route cfg kind left right rs rs clock =
      some (.success (RelationModel.evaluate built cfg.cap.toNat cfg.deadline.toNat clock)) := by
  obtain ⟨trees, parsed, compiled⟩ := model_prepare_binary read prepared
  have ran := analyzePrepared_evaluate cfg built clock admitted.2.2 counterRoom
  simp [analyzeBinary, (gate_exact _ _ _).mpr ⟨pin, admitted⟩, parsed, compiled,
    finish_accepted _ _ _ _ ran]

theorem analyzeEmpty_evaluate {mir : String} {route : Route} {cfg : NativeConfig} {rs : Resources}
    {pattern : String} {request : QueryInput} {built : Prepared}
    (pin : Pin.check mir = true) (admitted : route.admitted cfg)
    (read : RelationModel.parse cfg.policy (.empty pattern) = .ok request)
    (prepared : prepare rs request = some built)
    (clock : ObservationSupply)
    (counterRoom : cfg.cap.toNat * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax) :
    analyzeEmpty mir route cfg pattern rs clock =
      some (.success (RelationModel.evaluate built cfg.cap.toNat cfg.deadline.toNat clock)) := by
  obtain ⟨tree, parsed, compiled⟩ := model_prepare_empty read prepared
  have ran := analyzePrepared_evaluate cfg built clock admitted.2.2 counterRoom
  simp [analyzeEmpty, (gate_exact _ _ _).mpr ⟨pin, admitted⟩, parsed, compiled,
    finish_accepted _ _ _ _ ran]

end RegexRel.SourceRelation
