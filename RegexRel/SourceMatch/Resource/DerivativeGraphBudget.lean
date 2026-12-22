module

public import RegexRel.SourceMatch.Resource.RouteStorage

/-! The regular-expression tree is already available when the derivative
route is priced. Its Thompson counts determine the compiler and
transpose reserves and the validator's state width. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.DerivativeGraphBudget

open MatchOrient (Mode mode)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open MatchRelC1NfaResource (request_ceiling_mono)
open RegexConfig (Selection)

def graphs (tree : Parsed) : Mode → Nat
  | .forward | .auto => builderBytes tree
  | .reversed => Orient.graphPeak (graphResources tree) tree

def validation (tree : Parsed) (subject : String) : Nat :=
  NfaReserve.scratch (planFor tree).states + subject.utf8ByteSize + 11

def refineAccount (tree : Parsed) (dir : Mode) (subject : String) (a : RouteStorage.Account) :
    RouteStorage.Account :=
  { a with graphs := graphs tree dir, validating := validation tree subject }

/-- Construct the phase account using the prepared tree and routed
subject. The raw-pattern extrapolation appears in the comparison theorem. -/
def account (l : RouteStorage.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) (tree : Parsed) : RouteStorage.Account :=
  ⟨parserBytes pattern,retainedPatternBytes pattern,builderBytes tree,
    graphs tree (mode sel.orientation),reversalBytes subject + 4 * subject.length,
    validation tree subject,RouteStorage.selected l native sel pattern subject tree,
    RouteStorage.body sel json subject,header⟩

theorem account_eq (l : RouteStorage.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) (tree : Parsed) :
    account l native sel pattern subject json header tree =
      refineAccount tree (mode sel.orientation) subject
        (RouteStorage.account l native sel pattern subject json header tree) := rfl

theorem scratch_mono {old next : Nat} (h : old ≤ next) :
    NfaReserve.scratch old ≤ NfaReserve.scratch next := by
  have grow := request_ceiling_mono (minimum := 4) h
  unfold NfaReserve.scratch
  omega

theorem graph_le_input (cfg : NativeConfig) (pattern : String) (tree : Parsed)
    (read : ParserSites.parse cfg.policy pattern = .ok tree) (dir : Mode) :
    graphs tree dir ≤ graphBytes cfg pattern dir := by
  have build : builderBytes tree ≤ Build.inputBytes cfg pattern :=
    Build.input_peak (graphResources tree) read
  cases dir
  case forward | auto => exact build
  case reversed =>
    have planned : Build.plannedBytes (graphResources tree) tree ≤ builderBytes tree := by
      unfold builderBytes Build.peakBytes
      omega
    change Build.plannedBytes (graphResources tree) tree + builderBytes tree ≤
      2 * Build.inputBytes cfg pattern
    omega

theorem validation_le_input (cfg : NativeConfig) (pattern subject : String) (tree : Parsed)
    (read : ParserSites.parse cfg.policy pattern = .ok tree) :
    validation tree subject ≤ NfaReserve.scratch (Build.bound cfg pattern) + subject.utf8ByteSize + 11 := by
  have states : (planFor tree).states ≤ Build.bound cfg pattern :=
    (Build.input_costs read MatchRelG3CliEndpoint.wordMax).1
  unfold validation
  exact Nat.add_le_add_right (Nat.add_le_add_right (scratch_mono states) _) _

set_option maxRecDepth 4000 in
/-- The checked Thompson and subject dimensions already keep these
individual phases inside their signed layout range. -/
theorem widths {native : NativeConfig} {pattern subject : String} {tree : Parsed}
    (ready : prepare native pattern subject = .ok tree) (dir : Mode) :
    graphs tree dir < 2^57 ∧ validation tree subject < 2^32 := by
  obtain ⟨_,_,nodes,edges,bytes⟩ := prepare_ok.mp ready
  have n : RustNfaCompile.stateCost (graphResources tree).wordMax tree.expr ≤ 2^24 := nodes
  have e : RustNfaCompile.edgeCost (graphResources tree).wordMax tree.expr ≤ 2^32 := edges
  have growth := request_ceiling_mono (minimum := 4) n
  have planned : Build.plannedBytes (graphResources tree) tree ≤ Build.byteBound (2^24) (2^32) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ growth) (Nat.mul_le_mul_left _ n))
      (Nat.mul_le_mul_left _ e)
  have maximal : 3 * Build.byteBound (2^24) (2^32) +
      MatchRelC1ReverseSeed.intervalBytes * 0x110000 < 2^57 := by decide
  have validatorMax : NfaReserve.scratch (2^24) + 2^30 + 11 < 2^32 := by decide
  have validatorCharge := Nat.add_le_add_right (Nat.add_le_add (scratch_mono nodes) bytes) 11
  have source := Nat.add_le_add_right (Nat.mul_le_mul_left 2 planned)
    (MatchRelC1ReverseSeed.intervalBytes * 0x110000)
  have both := Nat.add_le_add planned source
  have sum (m : Nat) : m + 2*m = 3*m := by omega
  rw [← Nat.add_assoc,sum] at both
  refine ⟨?_,validatorCharge.trans_lt validatorMax⟩
  have joint : Orient.graphPeak (graphResources tree) tree < 2^57 := by
    unfold Orient.graphPeak Build.peakBytes
    rw [← Nat.add_assoc,sum]
    exact both.trans_lt maximal
  cases dir
  case forward | auto =>
    change builderBytes tree < 2^57
    have first : builderBytes tree ≤ Orient.graphPeak (graphResources tree) tree := Nat.le_add_left _ _
    exact first.trans_lt joint
  case reversed => exact joint

theorem payload {files : BuiltinPin.Files} {fmt : RegexConfig.Error → String}
    {j : MatchConfig.Job} {clock : Public.Time}
    {native : NativeConfig} {sel : Selection} {r : MatchRelG3Domain.Receipt}
    {tree : Parsed} (shared : j.rs = graphResources tree)
    (ready : prepare native j.pattern j.subject = .ok tree)
    (h : Builtin.Detail files fmt j clock native sel r) :
    let dir := mode sel.orientation
    Build.peakBytes j.rs r.analysis.tree ≤ graphs tree dir ∧
    Build.payload r.analysis.graph.states +
      (if dir = .reversed then Build.payload (MatchArena.routedGraph r.analysis.graph dir).states else 0)
      ≤ graphs tree dir ∧
    (dir = .reversed → Orient.graphPeak j.rs r.analysis.tree ≤ graphs tree dir) ∧
    ∀ buffers : NfaReserve.Buffers r.analysis.graph.states.length,
      buffers.bytes + j.subject.utf8ByteSize + 11 ≤ validation tree j.subject := by
  have same := Except.ok.inj (h.ideal.1.symm.trans (prepare_ok.mp ready).2.1)
  subst tree
  dsimp only
  have built := h.oriented.build
  have original := Build.payload_bound h.oriented.valid.toArenaWF built.states.le built.edges.le
  change Build.payload r.analysis.graph.states ≤ Build.plannedBytes j.rs r.analysis.tree at original
  have kept := h.oriented.memory.retained
  have planned : Build.plannedBytes j.rs r.analysis.tree ≤ Build.peakBytes j.rs r.analysis.tree := by
    unfold Build.peakBytes
    omega
  have validates (buffers : NfaReserve.Buffers r.analysis.graph.states.length) :
      buffers.bytes + j.subject.utf8ByteSize + 11 ≤ validation r.analysis.tree j.subject := by
    have states := built.states.le
    rw [shared] at states
    change r.analysis.graph.states.length ≤ (planFor r.analysis.tree).states at states
    unfold validation
    exact Nat.add_le_add_right
      (Nat.add_le_add_right ((NfaReserve.scratch_bound buffers).trans (scratch_mono states)) _) _
  refine ⟨?_,?_,?_,validates⟩
  · rw [shared]
    cases mode sel.orientation
    case forward | auto => exact Nat.le_refl _
    case reversed =>
      change Build.peakBytes (graphResources r.analysis.tree) r.analysis.tree ≤
        Build.plannedBytes (graphResources r.analysis.tree) r.analysis.tree +
        Build.peakBytes (graphResources r.analysis.tree) r.analysis.tree
      exact Nat.le_add_left _ _
  · cases dir : mode sel.orientation
    case forward | auto =>
      simp only [reduceCtorEq, ite_false, Nat.add_zero, graphs]
      unfold builderBytes
      rw [← shared]
      exact original.trans planned
    case reversed =>
      simp only [ite_true, graphs, eq_self, Orient.graphPeak]
      rw [← shared]
      rw [dir] at kept
      omega
  · intro reversed
    rw [reversed,graphs,shared]

end RegexRel.SourceMatch.Resource.DerivativeGraphBudget
