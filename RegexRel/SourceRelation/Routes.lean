module

public import RegexRel.SourceMatch.BuildCapacity
public import RegexRel.SourceMatch.ParseClassification
public import RegexRel.RegexAbsenceCertificate

@[expose] public section
namespace RegexRel.SourceRelation

open RustNfaArena (Nfa Resources NfaWF)
open RustNfaBackend (Compiled)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery eNfa)
open SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RegexAbsenceCertificate (Prepared)

inductive Backend where
  | automata | reversal | minimized | derivatives | antimirov
  | abstraction | antichain | hkc | portfolio
  deriving DecidableEq

inductive Inner where
  | automata | minimized | derivatives | antimirov | antichain | hkc
  deriving DecidableEq

inductive Orientation where
  | forward | reversed | auto
  deriving DecidableEq

structure Route where
  backend : Backend
  inner : Inner
  orientation : Orientation
  deriving DecidableEq

def canonical : Route := ⟨.automata, .automata, .forward⟩

def Route.admitted (route : Route) (cfg : NativeConfig) : Prop :=
  route = canonical ∧ cfg.alphabet = .ascii ∧ 0 < cfg.cap.toNat

inductive Side where
  | regex | left | right
  deriving DecidableEq

inductive FrontendFailure where
  | input (side : Side) (error : FrontendError)
  | unsupported (side : Side) (error : FrontendError)

def frontendFailure (side : Side) (error : FrontendError) : FrontendFailure :=
  if error.kind = .unsupported then .unsupported side error else .input side error

def parsePair (cfg : NativeConfig) (left right : String) :
    Except FrontendFailure (Parsed × Parsed) := do
  let first ← (Parse.run cfg left).mapError (frontendFailure .left)
  let second ← (Parse.run cfg right).mapError (frontendFailure .right)
  pure (first, second)

theorem left_failure_precedes (cfg : NativeConfig) (left right : String) (error : FrontendError)
    (failed : Parse.run cfg left = .error error) :
    parsePair cfg left right = .error (frontendFailure .left error) := by
  simp [parsePair, failed, Except.mapError, Bind.bind, Except.bind]

theorem right_failure_follows (cfg : NativeConfig) (left right : String) (tree : Parsed)
    (error : FrontendError) (first : Parse.run cfg left = .ok tree)
    (failed : Parse.run cfg right = .error error) :
    parsePair cfg left right = .error (frontendFailure .right error) := by
  simp [parsePair, first, failed, Except.mapError, Bind.bind, Except.bind]

theorem parse_pair_ok (cfg : NativeConfig) (left right : String) (first second : Parsed) :
    parsePair cfg left right = .ok (first, second) ↔
      Parse.run cfg left = .ok first ∧ Parse.run cfg right = .ok second := by
  cases a : Parse.run cfg left <;> cases b : Parse.run cfg right <;>
    simp [parsePair, a, b, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

def compileSource (rs : Resources) (tree : Parsed) : Option Compiled := do
  let graph ← Build.run rs tree
  if checked : RustNfaArena.checkNfa rs graph = true then
    let good := (RustNfaArena.checkNfa_iff rs graph).mp checked
    some ⟨graph, ⟨rs, rs.stateSlots, good, good.stateSlots⟩⟩
  else none

theorem compileSource_exact (rs : Resources) (tree : Parsed) :
    compileSource rs tree = RustNfaBackend.compile rs (RustParserAnchors.eraseAnchors tree.expr) := by
  unfold compileSource RustNfaBackend.compile
  rw [Build.run_eq]

def buildPair (kind : ProductQuery) (leftReserve rightReserve : Resources)
    (trees : Parsed × Parsed) : Option Prepared := do
  let first ← compileSource leftReserve trees.1
  let second ← compileSource rightReserve trees.2
  pure ⟨.product kind first.nfa second.nfa, (first.side, second.side)⟩

def buildOne (reserve : Resources) (tree : Parsed) : Option Prepared :=
  (compileSource reserve tree).map (fun built => ⟨.single built.nfa, built.side⟩)

/-- Both graphs are simultaneously live at entry to product search. A
conservative joint budget also covers relocation during either build. -/
structure PairReserve (leftReserve rightReserve : Resources) (left right : Parsed)
    (payloadBytes : Nat) : Prop where
  leftRoom : Build.Space leftReserve left
  rightRoom : Build.Space rightReserve right
  combined : Build.peakBytes leftReserve left + Build.peakBytes rightReserve right ≤ payloadBytes

theorem compile_source_graph (cfg : NativeConfig) (pattern : String) (tree : Parsed) (reserve : Resources)
    (machine : reserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : Parse.run cfg pattern = .ok tree) (space : Build.Space reserve tree) :
    ∃ result, compileSource reserve tree = some result ∧
      (eNfa result.nfa result.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList ∧
      Build.Evidence reserve pattern tree result.nfa := by
  obtain ⟨graph, ran, wf, _, meaning, evidence⟩ :=
    SourceMatch.from_expr_source_graph (cfg := cfg) machine ((Parse.run_ok _ _ _).mp parsed) space
  have checked := (RustNfaArena.checkNfa_iff reserve graph).mpr wf
  refine ⟨⟨graph, ⟨reserve, reserve.stateSlots, wf, wf.stateSlots⟩⟩, ?_, meaning, evidence⟩
  simp [compileSource, ran, checked]

/-- Independent graph obligations for both operands of the source worker.
The same effective frontend policy is applied separately to both patterns. -/
theorem binary_graphs (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (first second : Parsed) (leftReserve rightReserve : Resources) (payloadBytes : Nat)
    (firstMachine : leftReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (secondMachine : rightReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : parsePair cfg left right = .ok (first, second))
    (space : PairReserve leftReserve rightReserve first second payloadBytes) :
    ∃ a b : Compiled, buildPair kind leftReserve rightReserve (first, second) =
        some ⟨.product kind a.nfa b.nfa, (a.side, b.side)⟩ ∧
      (eNfa a.nfa a.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      (eNfa b.nfa b.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy right.toList ∧
      Build.Evidence leftReserve left first a.nfa ∧ Build.Evidence rightReserve right second b.nfa := by
  obtain ⟨parsedLeft, parsedRight⟩ := (parse_pair_ok _ _ _ _ _).mp parsed
  obtain ⟨a, builtLeft, leftLanguage, leftEvidence⟩ :=
    compile_source_graph cfg left first leftReserve firstMachine parsedLeft space.leftRoom
  obtain ⟨b, builtRight, rightLanguage, rightEvidence⟩ :=
    compile_source_graph cfg right second rightReserve secondMachine parsedRight space.rightRoom
  exact ⟨a, b, by simp [buildPair, builtLeft, builtRight], leftLanguage, rightLanguage,
    leftEvidence, rightEvidence⟩

end RegexRel.SourceRelation
