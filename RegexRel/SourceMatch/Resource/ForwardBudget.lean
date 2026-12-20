module

public import RegexRel.SourceMatch.PublicProof
public import RegexRel.SourceMatch.BuildOrder
public import RegexRel.SourceMatch.NfaReserveLayout

/-! The parser runs before the Thompson reserve is chosen. Repeat arithmetic in
the plan is over natural numbers, so an overflowing target allocation cannot
silently become a smaller reserve. The worker reserve uses the available cap
and the scalar count before constructing any subset. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustParserRecursive (Parsed)
open RustAstAdapter (Expr)
open RustNfaArena (Resources edgeCount)
open RustNfaCompile (Plan plan)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input resources wordMax)
open MatchRelC1NfaResource (PlanLayouts FitsLayout FitsWord requestCeiling word_product)
open MatchRelC1ReverseSeed (stateBytes transitionBytes intervalBytes)
open MatchRelB2MirSyntaxBudget (treeSize)

def scalarSlots (pattern : String) : Nat := pattern.toList.length

theorem scalar_slots_le_bytes (s : String) : scalarSlots s ≤ s.utf8ByteSize := by
  rw [scalarSlots, String.length_toList, ← MatchSubjectIdentity.source_length]
  exact MatchRelA3Counters.scalar_count_le_utf8_bytes s

def planFor (tree : Parsed) : Plan := plan wordMax tree.expr

/-- Use the independent exact plan for both logical arenas. -/
def graphResources (tree : Parsed) : Resources :=
  resources (planFor tree).states (planFor tree).edges

theorem graphSpace {tree : Parsed} (word : (planFor tree).states ≤ wordMax)
    (layout : PlanLayouts (planFor tree).states (planFor tree).edges) :
    Build.Space (graphResources tree) tree :=
  ⟨⟨le_rfl, word, le_rfl⟩, layout⟩

theorem graph_layout {tree : Parsed} (states : (planFor tree).states ≤ 2^24)
    (edges : (planFor tree).edges ≤ 2^32) :
    PlanLayouts (planFor tree).states (planFor tree).edges := by
  constructor <;>
    simp only [FitsLayout, requestCeiling, stateBytes, transitionBytes] <;> omega

def workerKeys (cfg : NativeConfig) (subject : String) : Nat :=
  min (max 1 cfg.cap.toNat) (scalarSlots subject + 1)

def workerBytes (cfg : NativeConfig) (subject : String) (states : Nat) : Nat :=
  NfaReserve.scratch states + NfaReserve.cache states (workerKeys cfg subject) +
    subject.utf8ByteSize + 11

def builderBytes (tree : Parsed) : Nat := Build.peakBytes (graphResources tree) tree

/-- Separate native grammar failure from insufficiency of the input and
post-parse resource guards. A failure here is a preflight result, not a
new Rust error return. -/
inductive Refusal where
  | parserWidth
  | grammar (error : ParserSites.Fault)
  | graphWidth
  | subjectWidth

def parserGuard (pattern : String) : Bool :=
  decide (pattern.utf8ByteSize ≤ MatchRelB2MirSafety.sliceLimit ∧
    scalarSlots pattern ≤ (2^63 - 1) / 96 - 1)

theorem parserGuard_iff {s : String} : parserGuard s = true ↔ Parse.Ready s := by
  rw [parserGuard, decide_eq_true_eq, Parse.ready_iff]
  rfl

def graphGuard (tree : Parsed) : Bool :=
  decide ((planFor tree).states ≤ 2^24 ∧ (planFor tree).edges ≤ 2^32)

def prepare (cfg : NativeConfig) (pattern subject : String) : Except Refusal Parsed :=
  if parserGuard pattern then
    match ParserSites.parse cfg.policy pattern with
    | .error error => .error (.grammar error)
    | .ok tree =>
      if graphGuard tree then
        if subject.utf8ByteSize ≤ 2^30 then .ok tree else .error .subjectWidth
      else .error .graphWidth
  else .error .parserWidth

theorem prepare_ok {cfg : NativeConfig} {pattern subject : String} {tree : Parsed} :
    prepare cfg pattern subject = .ok tree ↔
      Parse.Ready pattern ∧ ParserSites.parse cfg.policy pattern = .ok tree ∧
        (planFor tree).states ≤ 2^24 ∧ (planFor tree).edges ≤ 2^32 ∧
        subject.utf8ByteSize ≤ 2^30 := by
  unfold prepare
  by_cases ready : parserGuard pattern = true
  · rw [ite_eq_left ready]
    have parser := parserGuard_iff.mp ready
    cases parsed : ParserSites.parse cfg.policy pattern with
    | error => simp
    | ok actual =>
      change (if graphGuard actual = true then
          if subject.utf8ByteSize ≤ 2^30 then Except.ok actual else Except.error Refusal.subjectWidth
        else Except.error Refusal.graphWidth) = Except.ok tree ↔
        Parse.Ready pattern ∧ (Except.ok actual : Except ParserSites.Fault Parsed) = Except.ok tree ∧
          (planFor tree).states ≤ 2^24 ∧
          (planFor tree).edges ≤ 2^32 ∧ subject.utf8ByteSize ≤ 2^30
      simp only [parser, true_and, graphGuard, decide_eq_true_eq, Except.ok.injEq]
      split
      · rename_i fit
        split
        · rename_i size
          rw [Except.ok.injEq]
          exact ⟨fun eq => ⟨eq, eq ▸ fit.1, eq ▸ fit.2, size⟩, And.left⟩
        · rename_i large
          exact ⟨(fun bad => by cases bad), fun h => (large h.2.2.2).elim⟩
      · rename_i large
        exact ⟨(fun bad => by cases bad), fun ⟨rfl, hs, he, _⟩ => (large ⟨hs, he⟩).elim⟩
  · rw [ite_eq_right ready]
    exact ⟨(fun bad => by cases bad), fun h => (ready (parserGuard_iff.mpr h.1)).elim⟩

theorem prepare_grammar {cfg : NativeConfig} {pattern subject : String}
    (ready : Parse.Ready pattern) {error}
    (bad : ParserSites.parse cfg.policy pattern = .error error) :
    prepare cfg pattern subject = .error (.grammar error) := by
  simp [prepare, parserGuard_iff.mpr ready, bad]

theorem prepare_graph_width {cfg : NativeConfig} {pattern subject : String} {tree : Parsed}
    (ready : Parse.Ready pattern) (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (large : graphGuard tree = false) :
    prepare cfg pattern subject = .error .graphWidth := by
  simp [prepare, parserGuard_iff.mpr ready, parsed, large]

theorem prepare_domain {cfg : NativeConfig} {pattern subject : String} {tree : Parsed}
    {t : Public.Time} (prepared : prepare cfg pattern subject = .ok tree)
    (time : t.Valid subject.length) : Public.Domain (graphResources tree) t cfg pattern subject := by
  obtain ⟨ready, parsed, states, edges, bytes⟩ := prepare_ok.mp prepared
  have length := scalar_slots_le_bytes subject
  rw [scalarSlots, String.length_toList] at length
  refine ⟨rfl, ready, by omega, by omega, time, ?_⟩
  intro other seen
  cases Except.ok.inj (parsed.symm.trans seen)
  exact graphSpace (states.trans (by decide)) (graph_layout states edges)

theorem plan_depth {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) :
    (planFor tree).depth ≤ scalarSlots pattern + 2 :=
  (Build.depth_nodes wordMax tree.expr).trans
    (MatchRelC2InputPatternSlots.parsed_tree_measures parsed).1

end RegexRel.SourceMatch.Resource
