module

public import RegexRel.MatchRelG3Converted
public import RegexRel.MatchRelD1MirLiveBackend

@[expose] public section
namespace RegexRel.MatchRelG3LiveMaps

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Resources)
open MatchRelD1MirIntern (Callees Laws bucketCallees bucketLaws)
open MatchRelD1MirInit (brzozowskiWithMap antimirovWithMap brzozowski_with_map_exact antimirov_with_map_exact)
open MatchRelD2MirFromExpr (capturedFromExpr captured_success_normal captured_from_expr_exact Reserved)
open MatchRelA3Charset (intervalBox)
open MatchRelG3Measured (Hashes Analyzer assembled)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG3Lift (observe lift)
open MatchRelG3Analyze (run captured)
open MatchRelG3Analyzed (invocation)
open MatchSource (Samples nanos)
open MatchConfig (Job Checked)
open MatchOrient (Mode Run send)
open MatchCLI (Request)
open MatchReport (RawResult)

structure MapSeed (K M : Type) [DecidableEq K] where
  calls : Callees K M
  laws : Laws calls
  empty : M
  absent : ∀ key, calls.get empty key = none

/-- A persistent executable map implementation shares the full-key equality
    contract even when callers deliberately choose a colliding hash. -/
def bucketSeed {K : Type} [DecidableEq K] (hash : K → UInt64) :
    MapSeed K (List (RustResidualCache.Entry K Nat)) :=
  ⟨bucketCallees hash, bucketLaws hash, [], fun _ => rfl⟩

def derivative {M : Type} (store : MapSeed Reg M) (address : UInt64) (reserve : Nat → Bool)
    (wordMax : Nat) (hash : MatchRelD2Steps.MemoKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult := do
  let key ← capturedFromExpr address reserve wordMax expression
  (brzozowskiWithMap store.calls store.empty (fun r => [r]) hash key subject
    ⟨request.cap, request.deadline, 2^64 - 1⟩ samples).toOption

def partials {M : Type} (store : MapSeed NormalForm M) (address : UInt64) (reserve : Nat → Bool)
    (wordMax : Nat) (hash : MatchRelD3MemoWalk.TermKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult :=
  match converted : capturedFromExpr address reserve wordMax expression with
  | none => none
  | some key =>
    let normal := captured_success_normal address reserve wordMax expression key converted
    (antimirovWithMap store.calls store.empty (fun r => [r]) hash key normal subject
      ⟨request.cap, request.deadline, 2^64 - 1⟩ samples).toOption

theorem derivative_entry_exact {M : Type} (store : MapSeed Reg M) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (wordMax : Nat) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (samples : Samples) (expression : Expr) (subject : String) (request : Request)
    (reserved : Reserved reserve wordMax expression) (width : (sourceWord subject).length < 2^64) :
    derivative store address reserve wordMax hash samples expression subject request =
      MatchRelG3Converted.derivative address reserve wordMax hash samples expression subject request := by
  let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap, request.deadline, 2^64 - 1⟩
  have fits : (sourceWord subject).length ≤ cfg.wordMax := by
    change (sourceWord subject).length ≤ 2^64 - 1
    omega
  have liveCall := brzozowski_with_map_exact store.calls store.laws store.empty store.absent
    (fun r => [r]) (fun _ => rfl) hash (Reg.fromExpr expression) subject cfg samples fits
  have memoOk : (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash).Valid [] := by
    intro row missing
    cases missing
  have old := MatchRelD2MirBackend.worker_trace_exact
    (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash) [] request.cap request.deadline
    (nanos samples) expression subject memoOk width
  obtain ⟨trace, stepped, _, _, _, packed, _⟩ := old
  unfold derivative
  rw [captured_from_expr_exact address aligned live reserve wordMax expression reserved]
  change (brzozowskiWithMap store.calls store.empty (fun r => [r]) hash (Reg.fromExpr expression)
    subject cfg samples).toOption = _
  rw [liveCall, MatchRelG3Converted.derivative_entry_exact address aligned live reserve wordMax hash
    samples expression subject request reserved]
  simp only [MatchRelD2MirBackend.worker, stepped, Option.map_some, packed]
  rfl

theorem partials_entry_exact {M : Type} (store : MapSeed NormalForm M) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (resources : Resources) (hashes : Hashes) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request)
    (reserved : Reserved reserve resources.wordMax expression) (width : (sourceWord subject).length < 2^64) :
    partials store address reserve resources.wordMax hashes.partials samples expression subject request =
      MatchRelG3Converted.partials address reserve resources.wordMax hashes.partials
        samples expression subject request := by
  let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap, request.deadline, 2^64 - 1⟩
  have fits : (sourceWord subject).length ≤ cfg.wordMax := by
    change (sourceWord subject).length ≤ 2^64 - 1
    omega
  have expected := captured_from_expr_exact address aligned live reserve resources.wordMax expression reserved
  unfold partials
  split
  next failed => rw [expected] at failed; cases failed
  next key converted =>
    have same := Option.some.inj (converted.symm.trans expected)
    subst key
    dsimp only
    rw [antimirov_with_map_exact store.calls store.laws store.empty store.absent
      (fun r => [r]) (fun _ => rfl) hashes.partials (Reg.fromExpr expression) _
      subject cfg samples fits,
      MatchRelG3Converted.partials_entry_exact address aligned live reserve resources hashes
        samples expression subject request reserved,
      MatchRelG3Integrated.constructor_calls]
    exact (MatchRelG3Recursive.partials_exact hashes.partials samples expression subject request width).symm

/-- The actual loop uses the pinned 64-bit word maximum. The configured
    resource word maximum belongs to conversion and graph admission. -/
theorem oriented_subject_width (mode : Mode) (subject : String)
    (addressable : subject.utf8ByteSize < 2^64) :
    (sourceWord (send mode subject)).length < 2^64 := by
  rw [MatchOrient.send_length]
  have scalarWidth := MatchRelA3Counters.scalar_count_le_utf8_bytes subject
  rw [show (RustSearchWitness.decode subject).length = subject.length from
    MatchOrient.send_length .forward subject] at scalarWidth
  exact scalarWidth.trans_lt addressable

/-- Subjects beyond the pinned machine width use the original logical
    services. For an addressable source input, the selected orientation
    takes the branch that carries the live map. -/
def methods {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (hashes : Hashes) (resources : Resources) (samples : Samples) :
    WorkerCalls Request :=
  let base := MatchRelG3Converted.methods address hashes resources samples
  let reserve := fun slots => decide (slots ≤ resources.wordMax)
  {base with
    brzozowski := fun expression subject request =>
      if (sourceWord subject).length < 2^64 then
        derivative brz address reserve resources.wordMax hashes.derivative samples expression subject request
      else base.brzozowski expression subject request,
    antimirov := fun expression subject request =>
      if (sourceWord subject).length < 2^64 then
        partials anti address reserve resources.wordMax hashes.partials samples expression subject request
      else base.antimirov expression subject request}

theorem methods_eq {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (hashes : Hashes) (resources : Resources) (samples : Samples) :
    methods brz anti address hashes resources samples = MatchRelG3Converted.methods address hashes resources samples := by
  have derivativeSame :
      (methods brz anti address hashes resources samples).brzozowski =
        (MatchRelG3Converted.methods address hashes resources samples).brzozowski := by
    funext expression subject request
    by_cases width : (sourceWord subject).length < 2^64
    · simp only [methods, ite_eq_left width]
      exact derivative_entry_exact brz address aligned live _ _ _ _ _ _ _
        (MatchRelG3Converted.word_reservations _ _) width
    · simp only [methods, ite_eq_right width]
  have partialsSame :
      (methods brz anti address hashes resources samples).antimirov =
        (MatchRelG3Converted.methods address hashes resources samples).antimirov := by
    funext expression subject request
    by_cases width : (sourceWord subject).length < 2^64
    · simp only [methods, ite_eq_left width]
      exact partials_entry_exact anti address aligned live _ resources hashes samples expression subject request
        (MatchRelG3Converted.word_reservations _ _) width
    · simp only [methods, ite_eq_right width]
  cases old : MatchRelG3Converted.methods address hashes resources samples with
  | mk nfa brzozowski antimirov =>
    have nfaSame : (methods brz anti address hashes resources samples).nfa = nfa := by
      unfold methods
      rw [old]
    rw [old] at derivativeSame partialsSame
    cases new : methods brz anti address hashes resources samples with
    | mk nfaLive derivativeLive antiLive =>
      rw [new] at nfaSame derivativeSame partialsSame
      simp only [WorkerCalls.mk.injEq]
      exact ⟨nfaSame, derivativeSame, partialsSame⟩

theorem oriented_entries {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (hashes : Hashes) (resources : Resources) (samples : Samples)
    (mode : Mode) (expression : Expr) (subject : String) (request : Request)
    (addressable : subject.utf8ByteSize < 2^64) :
    let x := MatchOrient.orient mode expression
    let s := send mode subject
    let reserve := fun slots => decide (slots ≤ resources.wordMax)
    let w := methods brz anti address hashes resources samples
    w.brzozowski x s request =
      derivative brz address reserve resources.wordMax hashes.derivative samples x s request ∧
    w.antimirov x s request =
      partials anti address reserve resources.wordMax hashes.partials samples x s request := by
  simp only [methods, ite_eq_left (oriented_subject_width mode subject addressable), true_and]

def base {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (hashes : Hashes) (resources : Resources) (u : Run) (samples : Samples) : Analyzer :=
  {assembled (methods brz anti address hashes resources samples) resources u with
    parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
    compile := MatchRelG3Execution.compile resources}

def analyze {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (hashes : Hashes) (job : Job) (config : Checked)
    (selection : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  observe u.t.renderingMs
    (run captured (lift (base brz anti address hashes job.rs u samples) MatchRelD2MirClassBridge.classAlt u.t)
      (invocation job config selection))

theorem analyze_eq {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (address : UInt64) (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (hashes : Hashes) (job : Job) (config : Checked) (selection : RegexConfig.Selection)
    (u : Run) (samples : Samples) :
    analyze brz anti address hashes job config selection u samples =
      MatchRelG3Converted.analyze address hashes job config selection u samples := by
  simp only [analyze, MatchRelG3Converted.analyze, base, MatchRelG3Converted.base,
    methods_eq brz anti address aligned live]

theorem configured_release {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    {ext : RegexConfig.Error → String} {job : Job} {selection : RegexConfig.Selection}
    {u : Run} {samples : Samples} {receipt : Receipt}
    (address : UInt64) (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (platform : 100000 ≤ job.rs.wordMax) (typed : MatchConfig.Typed job.rs.wordMax job.flags)
    (target : job.rs.wordMax < 2^64) (subjectBytes : job.subject.utf8ByteSize < 2^64)
    (cert : Certified ext job selection u samples receipt) (hashes : Hashes) :
    analyze brz anti address hashes job receipt.config selection u samples =
      if receipt.analysis.observation.data.total < 2^128 then
        some (.ok (.normal (receipt.analysis.document job receipt.config u))) else none := by
  rw [analyze_eq brz anti address aligned live]
  exact MatchRelG3Converted.configured_release address aligned live platform typed target subjectBytes cert hashes

end RegexRel.MatchRelG3LiveMaps
