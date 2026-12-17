module

public import RegexRel.RegexCertificateAdequacy
public import RegexRel.RustOwnedRegionSourceContract
public import RegexRel.RustControllerClock

@[expose] public section

namespace RegexRel.RegexTextContract

open RustAstAdapter (Expr)
open RegexConfig (Config ValidConfig)
open RustNfaArena (Resources)
open RustNfaCompile (BuildEnvelope SourceAdmissible)
open RustOwnedSearchSource (Options checkedSourceRun)
open RustSearchCallbacks (Inputs SearchBudget)
open RustControllerClock (Schedule)

inductive Result (α : Type) where
  | parseRefusal (operand : Nat) (reason : RustParserLeaves.Failure)
  | resourceRefusal
  | returned (report : α)

def classify (report : Option α) : Result α :=
  match report with
  | none => .resourceRefusal
  | some result => .returned result

def read (maximum : Nat) (cfg : Config) (text : String) :
    Except RustParserLeaves.Failure RustParserRecursive.Parsed :=
  RustParserAnchors.checkedWhole (RegexConfig.sourceProfile maximum cfg) text

def language (maximum : Nat) (cfg : Config) (text : String) : Language Scalar :=
  RegexSourceLanguage.PatternLanguage (RegexConfig.sourceProfile maximum cfg) text.toList

def withOne (maximum : Nat) (cfg : Config) (text : String) (backend : Expr → Option α) : Result α :=
  match read maximum cfg text with
  | .error reason => .parseRefusal 0 reason
  | .ok parsed => classify (backend parsed.expr)

def withTwo (maximum : Nat) (cfg : Config) (left right : String) (backend : Expr → Expr → Option α) :
    Result α :=
  match read maximum cfg left with
  | .error reason => .parseRefusal 0 reason
  | .ok first =>
    match read maximum cfg right with
    | .error reason => .parseRefusal 1 reason
    | .ok second => classify (backend first.expr second.expr)

theorem parsed_backend_input (maximum : Nat) (cfg : Config) (text : String) (parsed : RustParserRecursive.Parsed)
    (positive : 1 ≤ maximum) (configured : cfg.maxRepeat ≤ maximum)
    (ran : read maximum cfg text = .ok parsed) :
    SourceAdmissible maximum parsed.expr ∧ parsed.expr.denote = language maximum cfg text := by
  obtain ⟨_, _, admitted, exact⟩ := RustParserSound.parse_sound_and_admissible
    (RegexConfig.sourceProfile maximum cfg) text parsed positive configured ran
  exact ⟨admitted, exact⟩

theorem rejected_operand (maximum : Nat) (cfg : Config) (text : String) (failure : RustParserLeaves.Failure)
    (ran : read maximum cfg text = .error failure) :
    ¬ RegexSourceLanguage.TextAdmission (RegexConfig.sourceProfile maximum cfg) text.toList ∧
      (RustParserComplete.SyntaxFault failure.reason ∨ RustParserComplete.UnsupportedFault failure.reason) := by
  have classified := RustParserComplete.rejection_classification failure.reason
  refine ⟨?_, classified.elim (fun a => .inl a.1) (fun b => .inr b.1)⟩
  intro accepted
  obtain ⟨out, recognized⟩ := (RustParserComplete.admitted_iff_success (RegexConfig.sourceProfile maximum cfg) text).mp accepted
  change read maximum cfg text = .ok out at recognized
  rw [ran] at recognized
  contradiction

theorem programmatic_refusals (maximum : Nat) (cfg : Config) (left right : String)
    (backend : Expr → Expr → Option α) :
    (∀ failure, read maximum cfg left = .error failure →
      withTwo maximum cfg left right backend = .parseRefusal 0 failure) ∧
    (∀ first failure, read maximum cfg left = .ok first → read maximum cfg right = .error failure →
      withTwo maximum cfg left right backend = .parseRefusal 1 failure) ∧
    (∀ first second, read maximum cfg left = .ok first → read maximum cfg right = .ok second →
      backend first.expr second.expr = none → withTwo maximum cfg left right backend = .resourceRefusal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro failure refused
    simp [withTwo, refused]
  · intro first failure entered refused
    simp [withTwo, entered, refused]
  · intro first second leftRead rightRead exhausted
    simp [withTwo, leftRead, rightRead, exhausted, classify]

structure PairStorage (options : Options) (left right : Expr) : Prop where
  elementWidth : 0 < options.elementBytes
  word : max (RustNfaCompile.stateCost options.word left) (RustNfaCompile.stateCost options.word right) ≤ options.word
  leftSort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope options.sortHeap left
  rightSort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope options.sortHeap right

theorem text_callback_input (cfg : Config) (options : Options) (left right : String)
    (first second : RustParserRecursive.Parsed) (positive : 1 ≤ options.word) (repeatFits : cfg.maxRepeat ≤ options.word)
    (parsedLeft : read options.word cfg left = .ok first) (parsedRight : read options.word cfg right = .ok second)
    (storage : PairStorage options first.expr second.expr) :
    Inputs options.word options.elementBytes options.sortHeap first.expr second.expr := by
  exact ⟨storage.elementWidth, storage.word,
    (parsed_backend_input options.word cfg left first positive repeatFits parsedLeft).1,
    (parsed_backend_input options.word cfg right second positive repeatFits parsedRight).1,
    storage.leftSort, storage.rightSort⟩

def forwardCegar (cfg : Config) (options : Options) (schedule : Schedule) (template : SearchBudget)
    (relation : CegarLoop.Relation) (left right : String) : Result (CegarLoop.Report Scalar) :=
  withTwo options.word cfg left right
    (fun a b => checkedSourceRun relation a b (RustControllerClock.clocked options schedule template))

theorem forward_text_verdict_correct (cfg : Config) (options : Options) (schedule : Schedule)
    (template : SearchBudget) (relation : CegarLoop.Relation) (left right : String)
    (first second : RustParserRecursive.Parsed)
    (positive : 1 ≤ options.word) (repeatFits : cfg.maxRepeat ≤ options.word)
    (sameTimeout : schedule.timeoutMs = cfg.timeoutMs) (sameCap : template.stateCap = cfg.maxProductStates)
    (parsedLeft : read options.word cfg left = .ok first) (parsedRight : read options.word cfg right = .ok second)
    (storage : PairStorage options first.expr second.expr) :
    (∃ report, forwardCegar cfg options schedule template relation left right = .returned report ∧
      report.answer.Sound relation (language options.word cfg left) (language options.word cfg right) ∧
      ∀ witness, report.answer = .no witness →
        ∃ word, witness = some word ∧
          ∀ other, CegarLoop.BadWord relation (language options.word cfg left) (language options.word cfg right) other →
            RustSearchOrder.Shortlex word other) ∧
    (∀ index, RustControllerClock.Ordered schedule index →
      (RustControllerClock.budget schedule template index = none ↔
        schedule.queryStart + cfg.timeoutMs * RustControllerClock.nanosPerMillisecond ≤ (schedule.dispatch index).ready) ∧
      ∀ call, RustControllerClock.budget schedule template index = some call → call.stateCap = cfg.maxProductStates ∧
        call.storage = template.storage ∧ ∀ poll, call.clock poll < call.deadline ↔
          (schedule.dispatch index).observations poll <
            schedule.queryStart + cfg.timeoutMs * RustControllerClock.nanosPerMillisecond +
              RustControllerClock.slack schedule index) := by
  have admitted := text_callback_input cfg options left right first second positive repeatFits parsedLeft parsedRight storage
  have firstMeaning := (parsed_backend_input options.word cfg left first positive repeatFits parsedLeft).2
  have secondMeaning := (parsed_backend_input options.word cfg right second positive repeatFits parsedRight).2
  obtain ⟨⟨report, ran, exact⟩, clock⟩ := RustControllerClock.shared_schedule_contract relation first.expr second.expr
    options schedule template admitted
  refine ⟨⟨report, by simp [forwardCegar, withTwo, parsedLeft, parsedRight, ran, classify], ?_, ?_⟩, ?_⟩
  · simpa only [firstMeaning, secondMeaning] using exact.1
  · simpa only [firstMeaning, secondMeaning] using exact.2.1
  · intro index ordered
    simpa only [sameTimeout, sameCap, RustControllerClock.globalDeadline] using clock index ordered

def automataEmpty (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (text : String) : Result RustNfaBackend.BackendReport :=
  withOne resources.wordMax cfg text
    (fun expr => RustNfaBackend.analyzeExpr resources expr cfg.maxProductStates cfg.timeoutMs clock)

def automataOverlap (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (left right : String) : Result RustNfaBackend.BackendReport :=
  withTwo resources.wordMax cfg left right
    (fun first second => RustNfaBackend.analyzePair .overlap resources first second cfg.maxProductStates cfg.timeoutMs clock)

theorem text_empty_correct (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (text : String) (parsed : RustParserRecursive.Parsed) (configured : ValidConfig cfg)
    (positive : 1 ≤ resources.wordMax) (repeatFits : cfg.maxRepeat ≤ resources.wordMax)
    (ran : read resources.wordMax cfg text = .ok parsed) (space : BuildEnvelope resources [] parsed.expr) :
    ∃ report, automataEmpty resources cfg clock text = .returned report ∧
      RustNfaBackend.SoundReport (language resources.wordMax cfg text) false report := by
  obtain ⟨admitted, exact⟩ := parsed_backend_input resources.wordMax cfg text parsed positive repeatFits ran
  obtain ⟨report, analyzed, correct⟩ := RustNfaBackend.analyzeExpr_admitted resources parsed.expr
    cfg.maxProductStates cfg.timeoutMs clock configured.2.1 admitted space
  exact ⟨report, by simp [automataEmpty, withOne, ran, analyzed, classify], exact ▸ correct⟩

theorem text_overlap_correct (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (left right : String) (first second : RustParserRecursive.Parsed) (configured : ValidConfig cfg)
    (positive : 1 ≤ resources.wordMax) (repeatFits : cfg.maxRepeat ≤ resources.wordMax)
    (parsedLeft : read resources.wordMax cfg left = .ok first) (parsedRight : read resources.wordMax cfg right = .ok second)
    (leftSpace : BuildEnvelope resources [] first.expr) (rightSpace : BuildEnvelope resources [] second.expr) :
    ∃ report, automataOverlap resources cfg clock left right = .returned report ∧
      RustNfaBackend.SoundReport (language resources.wordMax cfg left ∩ language resources.wordMax cfg right) true report := by
  obtain ⟨leftOK, leftMeaning⟩ := parsed_backend_input resources.wordMax cfg left first positive repeatFits parsedLeft
  obtain ⟨rightOK, rightMeaning⟩ := parsed_backend_input resources.wordMax cfg right second positive repeatFits parsedRight
  obtain ⟨report, analyzed, correct⟩ := RustNfaBackend.analyzePair_admitted .overlap resources first.expr second.expr
    cfg.maxProductStates cfg.timeoutMs clock configured.2.1 leftOK leftSpace rightOK rightSpace
  refine ⟨report, by simp [automataOverlap, withTwo, parsedLeft, parsedRight, analyzed, classify], ?_⟩
  simpa only [RustNfaBackend.relationLanguage, leftMeaning, rightMeaning] using correct

def matchInput (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (pattern : String) (word : List Scalar) : Result RustNfaMatch.Report :=
  withOne resources.wordMax cfg pattern (fun expr => do
    let built ← RustNfaBackend.compile resources expr
    RustNfaMatch.run built.nfa built.side.capacity cfg.maxProductStates cfg.timeoutMs clock word)

theorem text_match_correct (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (pattern : String) (word : List Scalar) (parsed : RustParserRecursive.Parsed)
    (positive : 1 ≤ resources.wordMax) (repeatFits : cfg.maxRepeat ≤ resources.wordMax)
    (readPattern : read resources.wordMax cfg pattern = .ok parsed)
    (space : BuildEnvelope resources [] parsed.expr) :
    ∃ report, matchInput resources cfg clock pattern word = .returned report ∧
      (∀ answer, report.stop = .decided answer →
        (answer = true ↔ word ∈ language resources.wordMax cfg pattern) ∧
        RustNfaMatch.witness word report = if answer then some word else none) := by
  obtain ⟨admitted, exact⟩ := parsed_backend_input resources.wordMax cfg pattern parsed positive repeatFits readPattern
  obtain ⟨built, compiled, coherent⟩ := RustNfaBackend.compile_admitted resources parsed.expr admitted space
  obtain ⟨report, ran⟩ := RustNfaMatch.run_total (cap := cfg.maxProductStates) (deadline := cfg.timeoutMs)
    (clock := clock) (word := word) built.side.wellFormed built.side.reserved
  obtain ⟨_, _, _, _, _, membership⟩ := RustNfaMatch.match_input_contract built.side.wellFormed built.side.reserved ran
  refine ⟨report, by simp [matchInput, withOne, readPattern, compiled, ran, classify], ?_⟩
  intro answer condition
  obtain ⟨result, witness⟩ := membership answer condition
  exact ⟨result.trans ((coherent word).trans (by rw [exact])), witness⟩

theorem text_match_completes (resources : Resources) (cfg : Config) (clock : RustSearchExpand.ObservationSupply)
    (pattern : String) (word : List Scalar) (parsed : RustParserRecursive.Parsed)
    (positive : 1 ≤ resources.wordMax) (repeatFits : cfg.maxRepeat ≤ resources.wordMax)
    (readPattern : read resources.wordMax cfg pattern = .ok parsed)
    (space : BuildEnvelope resources [] parsed.expr)
    (enough : word.length + 1 ≤ cfg.maxProductStates) (timely : ∀ i < word.length, clock i < cfg.timeoutMs) :
    ∃ report answer, matchInput resources cfg clock pattern word = .returned report ∧
      report.stop = .decided answer ∧ (answer = true ↔ word ∈ language resources.wordMax cfg pattern) := by
  have admitted := (parsed_backend_input resources.wordMax cfg pattern parsed positive repeatFits readPattern).1
  obtain ⟨built, compiled, _⟩ := RustNfaBackend.compile_admitted resources parsed.expr admitted space
  obtain ⟨report, answer, final, decided⟩ := RustNfaMatch.scalar_length_bound
    built.side.wellFormed built.side.reserved enough timely
  have returned : matchInput resources cfg clock pattern word = .returned report := by
    simp [matchInput, withOne, readPattern, compiled, final, classify]
  obtain ⟨actual, checked, exact⟩ := text_match_correct resources cfg clock pattern word parsed positive repeatFits
    readPattern space
  have sameReport := Result.returned.inj (checked.symm.trans returned)
  subst actual
  exact ⟨report, answer, returned, decided, (exact answer decided).1⟩

open RustOwnedRegionSourceContract (OriginalRegion)

def completeCegar (cfg : Config) (options : Options) (relation : CegarLoop.Relation) (left right : String)
    (region : OriginalRegion relation) : Result Bool :=
  withTwo options.word cfg left right
    (fun a b => RustOwnedRegionSourceContract.completeDecision relation a b options region)

theorem text_complete_with_nonexpiring_cover (cfg : Config) (options : Options)
    (relation : CegarLoop.Relation) (left right : String) (first second : RustParserRecursive.Parsed)
    (region : OriginalRegion relation)
    (positive : 1 ≤ options.word) (repeatFits : cfg.maxRepeat ≤ options.word)
    (parsedLeft : read options.word cfg left = .ok first) (parsedRight : read options.word cfg right = .ok second)
    (storage : PairStorage options first.expr second.expr)
    (firstCompiled : RustNfaBackend.compile (RustSearchResourceEnvelope.arenaResources options.word first.expr second.expr)
      first.expr = some region.first)
    (secondCompiled : RustNfaBackend.compile (RustSearchResourceEnvelope.arenaResources options.word first.expr second.expr)
      second.expr = some region.second)
    (closes : RustSearchRegion.checkCover
      (query := .product (RustSearchCallbacks.relationKind relation) region.first.nfa region.second.nfa)
      (region.first.side, region.second.side) region.keys = true)
    (visited : region.keys.length + 1 ≤ options.word)
    (polls : (RustSearchResourceEnvelope.reserve options.word region.keys.length first.expr second.expr).clockObservations ≤ options.word)
    (withinConfig : region.keys.length ≤ cfg.maxProductStates) :
    (∃ answer, completeCegar cfg options relation left right region = .returned answer) ∧
    (completeCegar cfg options relation left right region = .returned true ↔
      CegarLoop.Holds relation (language options.word cfg left) (language options.word cfg right)) ∧
    (completeCegar cfg options relation left right region = .returned false ↔
      ¬ CegarLoop.Holds relation (language options.word cfg left) (language options.word cfg right)) ∧
    (RustOwnedRegionSourceContract.completeBudget options.word first.expr second.expr region).stateCap ≤ cfg.maxProductStates := by
  have inputs := text_callback_input cfg options left right first second positive repeatFits parsedLeft parsedRight storage
  have firstMeaning := (parsed_backend_input options.word cfg left first positive repeatFits parsedLeft).2
  have secondMeaning := (parsed_backend_input options.word cfg right second positive repeatFits parsedRight).2
  have admitted : RustOwnedRegionSourceContract.Fits options first.expr second.expr region :=
    ⟨inputs, firstCompiled, secondCompiled, closes, visited, polls⟩
  obtain ⟨⟨answer, observed⟩, correctYes, correctNo⟩ :=
    RustOwnedRegionSourceContract.admitted_complete_correct relation first.expr second.expr options region admitted
  have returned : completeCegar cfg options relation left right region = .returned answer := by
    simp [completeCegar, withTwo, parsedLeft, parsedRight, observed, classify]
  have exactResult (answer : Bool) :
      completeCegar cfg options relation left right region = .returned answer ↔
        RustOwnedRegionSourceContract.completeDecision relation first.expr second.expr options region = some answer := by
    unfold completeCegar withTwo
    rw [parsedLeft, parsedRight]
    unfold classify
    cases decision : RustOwnedRegionSourceContract.completeDecision relation first.expr second.expr options region <;>
      simp [decision]
  exact ⟨⟨answer, returned⟩, (exactResult true).trans (by simpa only [firstMeaning, secondMeaning] using correctYes),
    (exactResult false).trans (by simpa only [firstMeaning, secondMeaning] using correctNo), withinConfig⟩

theorem resolved_config_valid (maximum : Nat) (file : Except RegexConfig.Error (List (String × RegexConfig.Value)))
    (overrides : RegexConfig.Overrides) (selection : RegexConfig.Selection) (resolved : RegexConfig.Invocation)
    (ran : RegexConfig.invocation maximum file overrides selection = .ok resolved) :
    ValidConfig resolved.config ∧ resolved.wordMax = maximum :=
  ⟨(RegexConfig.effective_contract maximum file overrides selection resolved ran).1,
    (RegexConfig.effective_contract maximum file overrides selection resolved ran).2.2.1⟩

end RegexRel.RegexTextContract
