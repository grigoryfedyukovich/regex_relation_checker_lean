module

public import RegexRel.SourceMatch.Trust.BudgetedMatch

/-! A successful tree receipt has one budget for both quoted phases.
The bound for individual compiler cuts uses the same selected source
graph, including the old buffer during relocation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MatchPhaseLimits

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PackedArena (Graph)
open RustParserRecursive (Parsed)
open MaterializedLabel (Receiver)
open Resource.FrontendLifetime
open MatchRelG3Lift (Wire)
open PublicMatchExecution (Result Analysis)
open BudgetedMatch
set_option maxRecDepth 16384

private theorem covered (a b k : Nat) {cuts : List Cut}
    (eq : cuts = [.build a, .receiver b]) (x : a ≤ k) (y : b ≤ k) :
    ∀ c ∈ cuts, c.bytes ≤ k := by
  subst cuts
  intro c mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact x
  · exact y

theorem both (limits : Limits) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) (tree : Parsed) (drops : List (Nat × Nat))
    (events : List RecursiveCleanup.Event) (build : Unit → Option Graph)
    (analyze : Receiver → Option Analysis) (close : Receiver → Analysis → Wire)
    {result : Result} {cuts : List Cut}
    (ok : runTree limits rs cfg pattern tree drops events build analyze close =
      some ⟨.ok result,cuts⟩) :
    ∀ c ∈ cuts, c.bytes ≤ limits.heap := by
  unfold runTree at ok
  cases room : ArenaPlan.space rs tree with
  | false => simp [room] at ok
  | true =>
    cases fits : buildFits limits cfg rs pattern tree with
    | false => simp [room,fits] at ok
    | true =>
      simp only [room,fits,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
      obtain ⟨g,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ready : ReservedLabel.prepare limits.layout (retained limits cfg pattern) limits.heap g with
      | none => rw [ready] at ok; cases ok
      | some receiver =>
        rw [ready] at ok
        obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨output,_,eq⟩ := Option.bind_eq_some_iff.mp ok
        have trace := (congrArg Inner.arena (Option.some.inj eq)).symm
        exact covered (buildBytes limits cfg rs pattern tree)
          (ReservedLabel.live limits.layout (retained limits cfg pattern) g) limits.heap
          trace ((build_fits_iff ..).mp fits).2 ((ReservedLabel.prepare_exact ..).mp ready).2.1

theorem successful (c : LabelPublicMatch.Certificate files) (limits : Limits)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (tree : Parsed) (drops : List (Nat × Nat)) (events : List RecursiveCleanup.Event)
    {result : Result} {cuts : List Cut}
    (ok : matchTree c limits rs time cfg pattern input tree drops events = some ⟨.ok result,cuts⟩) :
    ∀ cut ∈ cuts, cut.bytes ≤ limits.heap :=
  both limits rs cfg pattern tree drops events
    (fun _ => ArrayPublicMatch.build c.base rs tree)
    (fun r => MaterializedMatch.analyze c rs time cfg r input)
    (fun r a => finishReceiver c.base.base.analyzerExit tree r a.report a.validation) ok


private theorem build_le (a b k : Nat) {cuts : List Cut}
    (eq : cuts = [.build a, .receiver b])
    (bound : ∀ c ∈ cuts, c.bytes ≤ k) : a ≤ k := by
  subst cuts
  exact bound (.build a) (List.Mem.head _)

theorem relocation (c : LabelPublicMatch.Certificate files) (limits : Limits)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (tree : Parsed) (drops : List (Nat × Nat)) (events : List RecursiveCleanup.Event)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    {result : Result} {cuts : List Cut}
    (ok : matchTree c limits rs time cfg pattern input tree drops events = some ⟨.ok result,cuts⟩) :
    ∃ graph : Graph, ArrayPublicMatch.build c.base rs tree = some graph ∧
      ∃ f : MatchRelC2Compile.Trace.Fragment rs,
        ArenaPlan.Plan .left rs tree graph.unpack f ∧
        ArenaPlan.During f (retained limits cfg pattern) limits.heap := by
  obtain ⟨graph,room,built,_,trace,_⟩ :=
    tree_returned c limits rs time cfg pattern input tree drops events ok
  have quote := build_le _ _ _ trace (successful c limits rs time cfg pattern input tree drops events ok)
  obtain ⟨machine,space⟩ := (ArenaPlan.space_iff ..).mp room
  obtain ⟨real,actual,_,_,_,evidence⟩ := from_expr_source_graph machine parsed space
  have same := built
  rw [ArrayPublicMatch.build_exact,PackedPublicMatch.build_exact,actual,Option.map_some] at same
  have identity : graph.unpack = real := by rw [← Option.some.inj same, Graph.unpack_pack]
  obtain ⟨f,plan⟩ := ArenaPlan.plan_of_evidence .left space evidence
  refine ⟨graph,built,f,?_,plan.during quote⟩
  rw [identity]
  exact plan

end RegexRel.SourceMatch.Trust.MatchPhaseLimits
