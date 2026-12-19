module

public import RegexRel.MatchRelG3Integrated
public import RegexRel.MatchRelD2MirConversionSuccess
public import RegexRel.MatchRelD2MirClassBridge
public import RegexRel.MatchRelD1MirInitRefine

@[expose] public section
namespace RegexRel.MatchRelG3Converted

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustResidualMatch (antimirov seed)
open RustAntimirovSearch (sourceForm)
open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Resources)
open MatchRelA3Charset (intervalBox)
open MatchRelD2MirFromExpr (capturedFromExpr captured_success_normal captured_from_expr_exact Reserved
  reservations_from_occurrences)
open MatchRelD1MirInit (brzInitial antiInitial brzozowski_worker_initial_exact antimirov_worker_initial_exact)
open MatchRelB2MirParse (Alt)
open MatchRelG3Measured (Analyzer Hashes assembled)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG3Lift (observe lift)
open MatchRelG3Analyze (run captured)
open MatchRelG3Analyzed (invocation)
open MatchConfig (Job Checked)
open MatchOrient (Run)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchSource (Samples clock nanos)

def derivative (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (hash : MatchRelD2Steps.MemoKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult := do
  let key ← capturedFromExpr address reserve wordMax expression
  let plan := MatchRelD2MirCaptured.captured
  let memo := MatchRelD2MirDerivative.recursiveMemoWithConstructs hash
  (plan.walk memo MatchRelD2MirBackend.derivativeStorage request.cap request.deadline
    (nanos samples) (sourceWord subject) (brzInitial key) [] 0).map
    (plan.raw subject (nanos samples))

def partials (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (hash : MatchRelD3MemoWalk.TermKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult :=
  match converted : capturedFromExpr address reserve wordMax expression with
  | none => none
  | some key =>
    let normalized := captured_success_normal address reserve wordMax expression key converted
    let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap, request.deadline, 2^64 - 1⟩
    let image := MatchRelD3MirAntimirov.captured
    let memo := MatchRelD3MirDag.composedMemo hash
    (MatchRelD3MirAntimirov.walkImage antimirov memo image cfg samples
      (sourceWord subject) (antiInitial key normalized) [] 0).toOption.map (fun out =>
      MatchRelD3MirAntimirov.packRaw image subject (clock samples out.polls) out.report)

theorem derivative_entry_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (wordMax : Nat) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (samples : Samples) (expression : Expr) (subject : String) (request : Request)
    (reserved : Reserved reserve wordMax expression) :
    derivative address reserve wordMax hash samples expression subject request =
      MatchRelD2MirBackend.worker (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash)
        [] request.cap request.deadline (nanos samples) expression subject := by
  simp only [derivative, captured_from_expr_exact address aligned live reserve wordMax expression reserved,
    bind, Option.bind, brzozowski_worker_initial_exact, MatchRelD2MirBackend.worker]
  rfl

theorem partials_entry_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (resources : Resources) (hashes : Hashes)
    (samples : Samples) (expression : Expr) (subject : String) (request : Request)
    (reserved : Reserved reserve resources.wordMax expression) :
    partials address reserve resources.wordMax hashes.partials samples expression subject request =
      (MatchRelG3Integrated.methods hashes resources samples).antimirov expression subject request := by
  have expected := captured_from_expr_exact address aligned live reserve resources.wordMax expression reserved
  unfold partials
  split
  next failed => rw [expected] at failed; cases failed
  next key converted =>
    have same := Option.some.inj (converted.symm.trans expected)
    subst key
    dsimp only
    rw [antimirov_worker_initial_exact]
    rfl

/-- A logical reserve sized to the selected word profile accepts every
    saturated repetition request. No global repeat or expression size
    guess is used to discharge this callback. -/
theorem word_reservations (wordMax : Nat) (expression : Expr) :
    Reserved (fun slots => decide (slots ≤ wordMax)) wordMax expression :=
  reservations_from_occurrences _ _ expression fun _ lower _ _ _ =>
    decide_eq_true (Nat.min_le_left wordMax (lower + 1))

def methods (address : UInt64) (h : Hashes) (resources : Resources)
    (samples : Samples) : WorkerCalls Request :=
  let reserve := fun slots => decide (slots ≤ resources.wordMax)
  {MatchRelG3Integrated.methods h resources samples with
    brzozowski := derivative address reserve resources.wordMax h.derivative samples
    antimirov := partials address reserve resources.wordMax h.partials samples}

theorem methods_eq (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (h : Hashes) (resources : Resources) (samples : Samples) :
    methods address h resources samples = MatchRelG3Integrated.methods h resources samples := by
  have derivativeSame :
      derivative address (fun slots => decide (slots ≤ resources.wordMax)) resources.wordMax h.derivative samples =
        (MatchRelG3Integrated.methods h resources samples).brzozowski := by
    funext expression subject request
    exact derivative_entry_exact address aligned live _ _ _ _ _ _ _ (word_reservations _ _)
  have partialSame :
      partials address (fun slots => decide (slots ≤ resources.wordMax)) resources.wordMax h.partials samples =
        (MatchRelG3Integrated.methods h resources samples).antimirov := by
    funext expression subject request
    exact partials_entry_exact address aligned live _ resources h samples expression subject request
      (word_reservations _ _)
  unfold methods
  dsimp only
  rw [derivativeSame, partialSame]

def base (address : UInt64) (h : Hashes) (resources : Resources) (u : Run) (samples : Samples) : Analyzer :=
  {assembled (methods address h resources samples) resources u with
    parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
    compile := MatchRelG3Execution.compile resources}

def analyze (address : UInt64) (h : Hashes) (job : Job) (config : Checked)
    (selection : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  observe u.t.renderingMs
    (run captured (lift (base address h job.rs u samples) MatchRelD2MirClassBridge.classAlt u.t)
      (invocation job config selection))

theorem analyze_eq (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (h : Hashes) (job : Job) (config : Checked) (selection : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze address h job config selection u samples = MatchRelG3Integrated.analyze h job config selection u samples := by
  simp only [analyze, MatchRelG3Integrated.analyze, base, MatchRelG3Integrated.base,
    methods_eq address aligned live, MatchRelD2MirClassBridge.class_alt_with_set_ops]

/-- An admitted configured release can replace the residual source calls
    and the class-complement path together, preserving its observation
    and precise machine-width gate. -/
theorem configured_release {ext : RegexConfig.Error → String} {job : Job} {selection : RegexConfig.Selection}
    {u : Run} {samples : Samples} {receipt : Receipt}
    (address : UInt64) (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (platform : 100000 ≤ job.rs.wordMax) (typed : MatchConfig.Typed job.rs.wordMax job.flags)
    (target : job.rs.wordMax < 2^64) (subjectBytes : job.subject.utf8ByteSize < 2^64)
    (cert : Certified ext job selection u samples receipt) (h : Hashes) :
    analyze address h job receipt.config selection u samples =
      if receipt.analysis.observation.data.total < 2^128 then
        some (.ok (.normal (receipt.analysis.document job receipt.config u))) else none := by
  rw [analyze_eq address aligned live]
  exact MatchRelG3Integrated.admitted platform typed target subjectBytes cert h

end RegexRel.MatchRelG3Converted
