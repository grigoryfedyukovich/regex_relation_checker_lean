module

public import RegexRel.MatchArena
public import RegexRel.MatchRelE3Profile
public import RegexRel.ParserSites

@[expose] public section

namespace RegexRel.MatchRelM3Coverage

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustPublicParsedMatch (sourceWord)
open RustDerivativeSearch (Limits)
open RustPublicMembership (Implementation)
open MatchOrient (Mode send orient receive emit worker)
open MatchReport (Code RawResult)
open MatchSource (Samples clock)
open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustResidualMatch (Model)

def policy (alphabet : Alphabet) : RegexSourceLanguage.Policy :=
  ⟨alphabet, false, 1000, 2 ^ 64 - 1⟩

def resources : Resources := ⟨2, 1, 2 ^ 64 - 1⟩

def pattern : Alphabet → String
  | .ascii => "a"
  | .unicode => "雪"

def otherSubject : Alphabet → String
  | .ascii => "b"
  | .unicode => "a"

def letter : Alphabet → Scalar
  | .ascii => RustDebugChar.ofChar 'a'
  | .unicode => RustDebugChar.ofChar '雪'

def otherLetter : Alphabet → Scalar
  | .ascii => RustDebugChar.ofChar 'b'
  | .unicode => RustDebugChar.ofChar 'a'

def literal (alphabet : Alphabet) : Expr :=
  .literal (letter alphabet) ⟨0, (pattern alphabet).utf8ByteSize⟩

def graph (alphabet : Alphabet) : Nfa :=
  ⟨[⟨[], [⟨⟨[⟨(letter alphabet).val, (letter alphabet).val⟩], by
    simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩, 1⟩]⟩, ⟨[], []⟩], 0, 1⟩

def parsedInvocation (alphabet : Alphabet) (implementation : Implementation) (mode : Mode)
    (limits : Limits) (subject : String) (elapsed : Nat) : Option RawResult := do
  let core ← (ParserSites.parse (policy alphabet) (pattern alphabet)).toOption.map
    (fun parsed => RustParserAnchors.eraseAnchors parsed.expr)
  let compiled ← RustNfaCompile.fromExpr resources core
  MatchArena.invoke resources compiled core implementation mode limits subject elapsed

def sourceInvocation (alphabet : Alphabet) (backend : RegexConfig.Backend) (mode : Mode)
    (limits : Limits) (subject : String) (elapsed : Nat) : Option RawResult :=
  parsedInvocation alphabet (worker backend) mode limits subject elapsed

theorem parser_admits_literal (alphabet : Alphabet) :
    ((ParserSites.parse (policy alphabet) (pattern alphabet)).toOption.map
      (fun parsed => RustParserAnchors.eraseAnchors parsed.expr)) = some (literal alphabet) := by
  let result : RustParserRecursive.Parsed := ⟨literal alphabet, 1⟩
  have whole : RustParserRecursive.wholeRun (policy alphabet) (pattern alphabet) = .ok result := by
    cases alphabet <;> with_unfolding_all rfl
  have accepted : RustParserAnchors.checkedWhole (policy alphabet) (pattern alphabet) = .ok result := by
    simp [RustParserAnchors.checkedWhole, whole, bind, Except.bind, pure, Except.pure,
      result, literal, RustParserAnchors.validateAnchors, RustParserAnchors.nested,
      RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]
  rw [(ParserSites.parse_ok _ _ _).mpr accepted]
  simp [Except.toOption, result, literal, RustParserAnchors.eraseAnchors]

theorem exact_literal_arena (alphabet : Alphabet) :
    RustNfaCompile.fromExpr resources (literal alphabet) = some (graph alphabet) := by
  cases alphabet <;> decide +kernel

theorem source_invocation_eq (alphabet : Alphabet) (backend : RegexConfig.Backend) (mode : Mode)
    (limits : Limits) (subject : String) (elapsed : Nat) :
    sourceInvocation alphabet backend mode limits subject elapsed =
      MatchArena.invoke resources (graph alphabet) (literal alphabet) (worker backend)
        mode limits subject elapsed := by
  unfold sourceInvocation parsedInvocation
  simp [parser_admits_literal, exact_literal_arena]

theorem literal_orientation_fixed (alphabet : Alphabet) (mode : Mode) :
    orient mode (literal alphabet) = literal alphabet ∧
      send mode (pattern alphabet) = pattern alphabet ∧
      send mode (otherSubject alphabet) = otherSubject alphabet := by
  cases mode <;> cases alphabet <;> decide +kernel

private theorem scalar_lists (alphabet : Alphabet) :
    sourceWord (pattern alphabet) = [letter alphabet] ∧
      sourceWord (otherSubject alphabet) = [otherLetter alphabet] := by
  cases alphabet <;> decide +kernel

def subject (alphabet : Alphabet) (accepts : Bool) : String :=
  if accepts then pattern alphabet else otherSubject alphabet

def testedLetter (alphabet : Alphabet) (accepts : Bool) : Scalar :=
  if accepts then letter alphabet else otherLetter alphabet

private theorem subject_scalar_list (alphabet : Alphabet) (accepts : Bool) :
    sourceWord (subject alphabet accepts) = [testedLetter alphabet accepts] := by
  cases accepts <;> simp [subject, testedLetter, (scalar_lists alphabet).1, (scalar_lists alphabet).2]

private def ranges (alphabet : Alphabet) : List Interval :=
  [⟨(letter alphabet).val, (letter alphabet).val⟩]

private theorem label_bit (alphabet : Alphabet) (accepts : Bool) :
    Reg.label (ranges alphabet) (testedLetter alphabet accepts) = accepts := by
  cases alphabet <;> cases accepts <;> decide +kernel

private theorem brz_root (alphabet : Alphabet) : Reg.fromExpr (literal alphabet) = .atom (ranges alphabet) := by
  simp [literal, Reg.fromExpr, Reg.mkAtom, ranges]

private def brzNext (accepts : Bool) : Reg := if accepts then .eps else .null

private theorem brz_step (alphabet : Alphabet) (accepts : Bool) :
    RustResidualMatch.brzozowski.step (Reg.fromExpr (literal alphabet)) (testedLetter alphabet accepts) =
      brzNext accepts := by
  rw [brz_root]
  simp [RustResidualMatch.brzozowski, RustResidualFrontier.derive, RustResidualFrontier.deriveWith,
    brzNext, label_bit]

private theorem brz_accepts (accepts : Bool) :
    RustResidualMatch.brzozowski.accept (brzNext accepts) = accepts := by
  cases accepts <;> simp [RustResidualMatch.brzozowski, brzNext, nullable]

private theorem brz_fresh (alphabet : Alphabet) (accepts : Bool) :
    brzNext accepts ≠ Reg.fromExpr (literal alphabet) := by
  rw [brz_root]
  cases accepts <;> simp [brzNext]

private def amNext (accepts : Bool) : RustAntimirovSearch.NormalForm :=
  if accepts then RustAntimirovSearch.initialForm .eps Reg.Normal.eps
  else RustAntimirovSearch.emptyForm

private theorem am_root (alphabet : Alphabet) :
    (RustAntimirovSearch.sourceForm (literal alphabet)).val = [.atom (ranges alphabet)] := by
  simp [RustAntimirovSearch.sourceForm, RustAntimirovSearch.initialForm, brz_root,
    RustLinearForm.canonical]

private theorem am_step (alphabet : Alphabet) (accepts : Bool) :
    RustResidualMatch.antimirov.step (RustAntimirovSearch.sourceForm (literal alphabet))
      (testedLetter alphabet accepts) = amNext accepts := by
  apply Subtype.ext
  change RustAntimirovSearch.lazyVector _ _ = _
  rw [RustAntimirovSearch.lazyVector_eq, am_root]
  cases accepts <;>
    simp [RustLinearForm.step, RustLinearForm.rawPartial, label_bit, amNext,
      RustAntimirovSearch.emptyForm, RustAntimirovSearch.initialForm, RustLinearForm.canonical]

private theorem am_accepts (accepts : Bool) :
    RustResidualMatch.antimirov.accept (amNext accepts) = accepts := by
  cases accepts <;> simp [RustResidualMatch.antimirov, amNext, RustAntimirovSearch.emptyForm,
    RustAntimirovSearch.initialForm, RustLinearForm.canonical, nullable]

private theorem am_fresh (alphabet : Alphabet) (accepts : Bool) :
    amNext accepts ≠ RustAntimirovSearch.sourceForm (literal alphabet) := by
  intro same
  have vectors := congrArg Subtype.val same
  rw [am_root] at vectors
  cases accepts <;> simp [amNext, RustAntimirovSearch.emptyForm, RustAntimirovSearch.initialForm,
    RustLinearForm.canonical] at vectors

def expected (limits : Limits) (subject : String) (elapsed : Nat) (accepts : Bool) : RawResult :=
  if limits.deadline ≤ limits.clock 0 then emit subject .timeout 1 0 elapsed
  else if limits.maxStates ≤ 1 then emit subject .limit 1 1 elapsed
  else emit subject (MatchOrient.decision accepts) 2 1 elapsed

private theorem residual_singleton_profile [DecidableEq K] (model : Model K) (root next : K)
    (scalar : Scalar) (step : model.step root scalar = next) (fresh : next ≠ root) :
    MatchRelE3.residualProfile model root [scalar] = ⟨2, 1⟩ := by
  have attempted : MatchRelE2.attempted model root [scalar] = [scalar] := by
    simp [MatchRelE2.attempted]
  have distinct : root ∉ ({next} : Finset K) := by simp [Ne.symm fresh]
  simp [MatchRelE3.residualProfile, MatchRelE2.idealKeys, attempted, RustResidualMatch.prefixes,
    step, Finset.card_insert_of_notMem distinct]

private theorem residual_singleton_raw [DecidableEq K] (model : Model K) (root next : K)
    (limits : Limits) (input : String) (elapsed : Nat) (accepts : Bool) (scalar : Scalar)
    (read : sourceWord input = [scalar]) (step : model.step root scalar = next)
    (fresh : next ≠ root) (accepted : model.accept next = accepts) :
    MatchOrient.residual model root limits input elapsed = expected limits input elapsed accepts := by
  open RustResidualMatch in
  have miss : findState [root] next = none := (findState_miss ..).mpr (by simpa using fresh)
  open RustResidualMatch in
  by_cases late : limits.deadline ≤ limits.clock 0
  · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode,
      read, run, walk, seed, expected, late]
  · by_cases full : limits.maxStates ≤ 1
    · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode, read, run, walk,
        seed, expected, late, full, advance, lookup, keyAt, step, intern, miss]
    · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode, read, run, walk,
        seed, expected, late, full, advance, lookup, keyAt, step, intern, miss, finish, accepted]

theorem residual_profiles (alphabet : Alphabet) (mode : Mode) (accepts : Bool) :
    let core := orient mode (literal alphabet)
    let word := sourceWord (send mode (subject alphabet accepts))
    MatchRelE3.residualProfile RustResidualMatch.brzozowski (Reg.fromExpr core) word = ⟨2, 1⟩ ∧
      MatchRelE3.residualProfile RustResidualMatch.antimirov (RustAntimirovSearch.sourceForm core) word = ⟨2, 1⟩ := by
  have fixed := literal_orientation_fixed alphabet mode
  have original : send mode (subject alphabet accepts) = subject alphabet accepts := by
    cases accepts <;> simp [subject, fixed.2.1, fixed.2.2]
  dsimp only
  rw [fixed.1, original, subject_scalar_list]
  exact ⟨residual_singleton_profile _ _ _ _ (brz_step alphabet accepts) (brz_fresh alphabet accepts),
    residual_singleton_profile _ _ _ _ (am_step alphabet accepts) (am_fresh alphabet accepts)⟩

private def nfaInitial (mode : Mode) : RustNfaMatch.Key :=
  if MatchOrient.backwards mode then [1] else [0]

private def nfaNext (mode : Mode) (accepts : Bool) : RustNfaMatch.Key :=
  if accepts then if MatchOrient.backwards mode then [0] else [1] else []

private theorem nfa_keys (alphabet : Alphabet) (mode : Mode) (accepts : Bool) :
    let active := MatchArena.routedGraph (graph alphabet) mode
    RustNfaStep.startSubset active resources.stateSlots = some (nfaInitial mode) ∧
      RustNfaStep.step active resources.stateSlots (nfaInitial mode) (testedLetter alphabet accepts) =
        some (nfaNext mode accepts) ∧
      RustNfaSubset.accepting active (nfaNext mode accepts) = some accepts ∧
      nfaNext mode accepts ≠ nfaInitial mode := by
  cases alphabet <;> cases mode <;> cases accepts <;> decide +kernel

private theorem unchanged_subject (alphabet : Alphabet) (mode : Mode) (accepts : Bool) :
    send mode (subject alphabet accepts) = subject alphabet accepts := by
  have fixed := literal_orientation_fixed alphabet mode
  cases accepts <;> simp [subject, fixed.2.1, fixed.2.2]

theorem nfa_profile (alphabet : Alphabet) (mode : Mode) (accepts : Bool) :
    let active := MatchArena.routedGraph (graph alphabet) mode
    let word := sourceWord (send mode (subject alphabet accepts))
    ∃ start keys, RustNfaStep.startSubset active resources.stateSlots = some start ∧
      RustNfaMatch.Route active resources.stateSlots start word keys ∧
      MatchRelE3.nfaProfile keys word.length = ⟨2, 1⟩ := by
  obtain ⟨started, next, _, fresh⟩ := nfa_keys alphabet mode accepts
  dsimp only
  rw [unchanged_subject, subject_scalar_list]
  refine ⟨nfaInitial mode, [nfaInitial mode, nfaNext mode accepts],
    started, .next next (.done _), ?_⟩
  have missing : nfaInitial mode ∉ ({nfaNext mode accepts} : Finset RustNfaMatch.Key) :=
    by simp [Ne.symm fresh]
  simp [MatchRelE3.nfaProfile, Finset.card_insert_of_notMem missing]

private theorem nfa_singleton_raw (nfa : Nfa) (slots : Nat) (start next : RustNfaMatch.Key)
    (limits : Limits) (input : String) (elapsed : Nat) (accepts : Bool) (scalar : Scalar)
    (read : sourceWord input = [scalar]) (started : RustNfaStep.startSubset nfa slots = some start)
    (stepped : RustNfaStep.step nfa slots start scalar = some next) (fresh : next ≠ start)
    (accepted : RustNfaSubset.accepting nfa next = some accepts) :
    (RustNfaMatch.run nfa slots limits.maxStates limits.deadline limits.clock (sourceWord input)).map
      (MatchOrient.nfaRaw input elapsed) = some (expected limits input elapsed accepts) := by
  open RustNfaMatch in
  by_cases late : limits.deadline ≤ limits.clock 0
  · simp [run, started, read, loop, initial, late, MatchOrient.nfaRaw, expired, MatchOrient.nfaCode,
      expected]
  · by_cases full : limits.maxStates ≤ 1
    · simp [run, started, read, loop, initial, late, fresh, full, stepped, MatchOrient.nfaRaw, atLimit,
        MatchOrient.nfaCode, expected]
    · have missing : next ∉ ({start} : Finset RustNfaMatch.Key) := by simpa using fresh
      simp [run, started, read, loop, initial, late, full, stepped, advance, accepted, MatchOrient.nfaRaw,
        finish, MatchOrient.nfaCode, expected, Finset.card_insert_of_notMem missing]

private theorem receives_expected (mode : Mode) (limits : Limits) (input : String)
    (elapsed : Nat) (accepts : Bool) :
    receive mode (expected limits (send mode input) elapsed accepts) =
      expected limits input elapsed accepts := by
  unfold expected
  split
  · exact MatchOrient.receive_emit ..
  · split <;> exact MatchOrient.receive_emit ..

theorem singleton_invocation (alphabet : Alphabet) (backend : RegexConfig.Backend) (mode : Mode)
    (limits : Limits) (accepts : Bool) (elapsed : Nat) :
    sourceInvocation alphabet backend mode limits (subject alphabet accepts) elapsed =
      some (expected limits (subject alphabet accepts) elapsed accepts) := by
  rw [source_invocation_eq]
  unfold MatchArena.invoke
  have fixed := literal_orientation_fixed alphabet mode
  have read : sourceWord (send mode (subject alphabet accepts)) = [testedLetter alphabet accepts] := by
    rw [unchanged_subject, subject_scalar_list]
  cases chosen : worker backend with
  | nfa =>
    obtain ⟨started, next, accepted, fresh⟩ := nfa_keys alphabet mode accepts
    have native := nfa_singleton_raw _ _ _ _ limits _ elapsed accepts _ read started next fresh accepted
    rw [← receives_expected mode]
    change (MatchArena.nfaScan resources (graph alphabet) mode limits _).map
      (receive mode ∘ MatchOrient.nfaRaw _ elapsed) = _
    rw [← Option.map_map, MatchArena.nfaScan, native]
    rfl
  | derivative =>
    rw [fixed.1, ← receives_expected mode]
    simp only [MatchOrient.derivative]
    rw [residual_singleton_raw _ _ _ limits _ _ accepts _ read (brz_step alphabet accepts)
      (brz_fresh alphabet accepts) (brz_accepts accepts)]
  | antimirov =>
    rw [fixed.1, ← receives_expected mode]
    simp only [MatchOrient.partials]
    rw [residual_singleton_raw _ _ _ limits _ _ accepts _ read (am_step alphabet accepts)
      (am_fresh alphabet accepts) (am_accepts accepts)]

theorem fixture_membership (alphabet : Alphabet) (accepts : Bool) :
    sourceWord (subject alphabet accepts) ∈ (literal alphabet).denote ↔ accepts = true := by
  rw [subject_scalar_list]
  cases accepts with
  | false =>
    have diff : otherLetter alphabet ≠ letter alphabet := by cases alphabet <;> decide +kernel
    simp only [literal, testedLetter, Expr.denote, Bool.false_eq_true, ite_false, iff_false]
    exact fun (same : [otherLetter alphabet] = [letter alphabet]) => diff (List.cons.inj same).1
  | true =>
    simp only [literal, testedLetter, Expr.denote, ite_true, iff_true]
    exact (rfl : [letter alphabet] = [letter alphabet])

def observations (first delta : Nat) : Samples where
  start := 0
  stamps i := first + delta * i
  ordered := fun {_ _} h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  afterStart _ := Nat.zero_le _

def sampledInvocation (alphabet : Alphabet) (backend : RegexConfig.Backend) (mode : Mode)
    (cap deadline : Nat) (samples : Samples) (accepts : Bool) : Option RawResult :=
  sourceInvocation alphabet backend mode (MatchSource.limits cap deadline samples)
    (subject alphabet accepts) (clock samples 1)

def roomySamples := observations 0 2000000
def exactSamples := observations 999999 1
def lateSamples := observations 1000000 1000000

theorem five_outcomes (alphabet : Alphabet) (backend : RegexConfig.Backend) (mode : Mode) :
    sampledInvocation alphabet backend mode 3 2 roomySamples true =
      some (emit (pattern alphabet) .found 2 1 2) ∧
    sampledInvocation alphabet backend mode 3 2 roomySamples false =
      some (emit (otherSubject alphabet) .exhausted 2 1 2) ∧
    sampledInvocation alphabet backend mode 2 1 exactSamples true =
      some (emit (pattern alphabet) .found 2 1 1) ∧
    sampledInvocation alphabet backend mode 1 1 exactSamples true =
      some (emit (pattern alphabet) .limit 1 1 1) ∧
    sampledInvocation alphabet backend mode 2 1 lateSamples true =
      some (emit (pattern alphabet) .timeout 1 0 2) := by
  simp only [sampledInvocation, singleton_invocation]
  simp [MatchSource.limits, expected, subject, MatchOrient.decision, roomySamples, exactSamples, lateSamples, observations,
    MatchSource.clock, MatchSource.nanos, MatchSource.elapsed, MatchSource.millis]

theorem sharp_fixture_bounds :
    let profile : MatchRelE3.Profile := ⟨2, 1⟩
    MatchRelE3.leastDeadline exactSamples profile.attempts = 1 ∧
      profile.Fits exactSamples 2 1 ∧ ¬profile.Fits exactSamples 1 1 ∧
      ¬profile.Fits lateSamples 2 1 := by
  simp [MatchRelE3.Profile.Fits, MatchRelE3.leastDeadline, exactSamples, lateSamples, observations,
    MatchSource.clock, MatchSource.nanos, MatchSource.elapsed, MatchSource.millis, MatchSource.asNanos]

structure Route where
  alphabet : Alphabet
  backend : RegexConfig.Backend
  mode : Mode
  inner : RegexConfig.InnerBackend
  deriving DecidableEq

def nativeRoutes (backends : List RegexConfig.Backend) : List Route :=
  [.ascii, .unicode].flatMap (fun alphabet => backends.flatMap (fun backend =>
    [.forward, .reversed, .auto].map (fun mode => ⟨alphabet, backend, mode, .automata⟩)))

def baseRoutes : List Route := nativeRoutes [.automata, .derivatives, .antimirov]

def delegatedRoutes : List Route := nativeRoutes [.reversal, .minimized, .antichain, .hkc, .portfolio]

def abstractionRoutes : List Route :=
  [.ascii, .unicode].flatMap (fun alphabet =>
    [.automata, .minimized, .derivatives, .antimirov, .antichain, .hkc].flatMap (fun inner =>
      [.forward, .reversed, .auto].map (fun mode => ⟨alphabet, .abstraction, mode, inner⟩)))

def coveredRoutes := baseRoutes ++ delegatedRoutes ++ abstractionRoutes

theorem route_counts : baseRoutes.length = 18 ∧ delegatedRoutes.length = 30 ∧
    abstractionRoutes.length = 36 ∧ coveredRoutes.Nodup := by decide +kernel

theorem delegated_route (route : Route) (direction : RustOrientation.Direction)
    (delegated : route ∈ delegatedRoutes ++ abstractionRoutes) :
    RustPublicRoutes.chooseCall direction
      ⟨.matchHelper, .parsedText, .membership, MatchOrient.select route.backend route.inner, route.mode⟩ =
        .defaultNfaMatch := by
  rw [MatchOrient.route]
  have allNfa : ((delegatedRoutes ++ abstractionRoutes).all
    (fun r => decide (worker r.backend = .nfa))) = true := by decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp allNfa route delegated)]
  rfl

def selectedRun (route : Route) (cap deadline : Nat) (samples : Samples)
    (accepts : Bool) : Option RawResult :=
  parsedInvocation route.alphabet (RustPublicMembership.implementation
    (MatchOrient.select route.backend route.inner)) route.mode (MatchSource.limits cap deadline samples)
    (subject route.alphabet accepts) (clock samples 1)

theorem selected_run_eq (route : Route) (cap deadline : Nat) (samples : Samples) (accepts : Bool) :
    selectedRun route cap deadline samples accepts =
      sampledInvocation route.alphabet route.backend route.mode cap deadline samples accepts := by
  simp [selectedRun, sampledInvocation, sourceInvocation, MatchOrient.selection]

inductive Scenario where
  | yes | no | exactFit | stateLimit | timeout
  deriving DecidableEq

def scenarios : List Scenario := [.yes, .no, .exactFit, .stateLimit, .timeout]

def scenarioRun (route : Route) : Scenario → Option RawResult
  | .yes => selectedRun route 3 2 roomySamples true
  | .no => selectedRun route 3 2 roomySamples false
  | .exactFit => selectedRun route 2 1 exactSamples true
  | .stateLimit => selectedRun route 1 1 exactSamples true
  | .timeout => selectedRun route 2 1 lateSamples true

def scenarioReference (alphabet : Alphabet) : Scenario → RawResult
  | .yes => emit (pattern alphabet) .found 2 1 2
  | .no => emit (otherSubject alphabet) .exhausted 2 1 2
  | .exactFit => emit (pattern alphabet) .found 2 1 1
  | .stateLimit => emit (pattern alphabet) .limit 1 1 1
  | .timeout => emit (pattern alphabet) .timeout 1 0 2

theorem scenario_exact (route : Route) (scenario : Scenario) :
    scenarioRun route scenario = some (scenarioReference route.alphabet scenario) := by
  obtain ⟨yes, no, exactFit, limited, expired⟩ := five_outcomes route.alphabet route.backend route.mode
  cases scenario <;> simp only [scenarioRun, scenarioReference, selected_run_eq]
  · exact yes
  · exact no
  · exact exactFit
  · exact limited
  · exact expired

theorem cross_product_coverage :
    (baseRoutes.product scenarios).length = 90 ∧
      (delegatedRoutes.product scenarios).length = 150 ∧
      (abstractionRoutes.product scenarios).length = 180 ∧
      ∀ row ∈ coveredRoutes.product scenarios,
        scenarioRun row.1 row.2 = some (scenarioReference row.1.alphabet row.2) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun row _ => scenario_exact row.1 row.2⟩

def concreteBackend : Implementation → RegexConfig.Backend
  | .nfa => .automata
  | .derivative => .derivatives
  | .antimirov => .antimirov

def routeIndex (implementation : Implementation) (mode : Mode) : Nat :=
  let workerIndex : Nat := match implementation with
    | .nfa => 0
    | .derivative => 1
    | .antimirov => 2
  let modeIndex : Nat := match mode with
    | .forward => 0
    | .reversed => 1
    | .auto => 2
  3 * workerIndex + modeIndex

def t15Samples (implementation : Implementation) (mode : Mode) : Samples :=
  let index := routeIndex implementation mode
  let first := if implementation = .antimirov ∧ mode = .reversed
    then 1000000 else (index + 1) * 100000
  observations first ((index + 2) * 1000000)

def t15Run (implementation : Implementation) (mode : Mode) (accepts : Bool) : Option RawResult :=
  sampledInvocation .unicode (concreteBackend implementation) mode 2 1 (t15Samples implementation mode) accepts

def t15Reference (implementation : Implementation) (mode : Mode) (accepts : Bool) : RawResult :=
  let original := subject .unicode accepts
  if implementation = .antimirov ∧ mode = .reversed then emit original .timeout 1 0 10
  else emit original (MatchOrient.decision accepts) 2 1 (routeIndex implementation mode + 2)

theorem t15_distinct_polls :
    let routes : List (Implementation × Mode) :=
      ([.nfa, .derivative, .antimirov] : List Implementation).product [.forward, .reversed, .auto]
    (routes.map fun route => (t15Samples route.1 route.2).stamps 0).Nodup := by decide +kernel

theorem t15 (implementation : Implementation) (mode : Mode) (accepts : Bool) :
    t15Run implementation mode accepts = some (t15Reference implementation mode accepts) := by
  simp only [t15Run, sampledInvocation, singleton_invocation]
  cases implementation <;> cases mode <;>
    simp [t15Reference, expected, t15Samples, routeIndex, observations, MatchSource.limits,
      MatchSource.clock, MatchSource.nanos, MatchSource.elapsed, MatchSource.millis]

theorem t15_definitive (implementation : Implementation) (mode : Mode) (accepts : Bool)
    {reported : RawResult} {answer : Bool}
    (ran : t15Run implementation mode accepts = some reported)
    (decided : MatchReport.claim reported.code = some answer) :
    answer = accepts ∧ reported.witness = if accepts then some (subject .unicode accepts) else none := by
  have result := Option.some.inj (ran.symm.trans (t15 implementation mode accepts))
  subst reported
  by_cases late : implementation = .antimirov ∧ mode = .reversed
  · simp [t15Reference, late, emit, MatchReport.claim] at decided
  · simp only [t15Reference, ite_eq_right late] at decided ⊢
    cases accepts <;> simp [emit, MatchOrient.decision, MatchReport.claim] at decided ⊢ <;>
      exact decided

theorem t15_agreement (first second : Implementation) (a b : Mode) (accepts : Bool)
    {firstReport secondReport : RawResult} {firstAnswer secondAnswer : Bool}
    (firstRan : t15Run first a accepts = some firstReport)
    (secondRan : t15Run second b accepts = some secondReport)
    (firstDecision : MatchReport.claim firstReport.code = some firstAnswer)
    (secondDecision : MatchReport.claim secondReport.code = some secondAnswer) :
    firstAnswer = secondAnswer ∧ firstReport.witness = secondReport.witness := by
  obtain ⟨firstAnswerEq, firstWitness⟩ := t15_definitive first a accepts firstRan firstDecision
  obtain ⟨secondAnswerEq, secondWitness⟩ := t15_definitive second b accepts secondRan secondDecision
  exact ⟨firstAnswerEq.trans secondAnswerEq.symm, firstWitness.trans secondWitness.symm⟩

theorem t15_mixed :
    t15Run .antimirov .reversed true = some (emit "雪" .timeout 1 0 10) ∧
      t15Run .nfa .reversed true = some (emit "雪" .found 2 1 3) ∧
      t15Run .derivative .forward true = some (emit "雪" .found 2 1 5) :=
  ⟨t15 .antimirov .reversed true, t15 .nfa .reversed true, t15 .derivative .forward true⟩

end RegexRel.MatchRelM3Coverage
