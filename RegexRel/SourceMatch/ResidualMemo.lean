module

public import RegexRel.SourceMatch.ResidualWrites

/-!
Read and write correspondence for the private caches. The comparator
uses the captured equality on Reg and the scalar field. A shared term
may be reached from another form, so term keys are independent of both
the enclosing form and the state index.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open RustResidualMatch (Model)
open RustResidualCache (Entry lookup)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg NormalForm Plan)
open RustPublicParsedMatch (sourceWord)
open MatchRelD1MirKeys (equal capturedKeys captured_key_eq_exact)
open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs recursive_resolution_with_constructs_exact
  recursive_frame_normal Control)
open MatchRelD2MirDerivativeCaptured (captured)
open MatchRelD3MirRawConstruct (rawRecursiveCalls raw_recursive_frame_exact runRaw)
open MatchRelD1MirCallKeyBudget (Retains derivativeRouteCharge partialRouteCharge)
open MatchSource (Samples)
open ResidualWrites (Adds Unique recursive_writes inspected_writes)

def derivativeKey (word : Reg → UInt64) (hash : MemoKey → UInt64) : Key MemoKey where
  tag := hash
  same a b := equal capturedKeys word a.1 b.1 && decide (a.2.val = b.2.val)
  exact a b := by simp [captured_key_eq_exact,Prod.ext_iff,Subtype.ext_iff]

def termKey (word : Reg → UInt64) (hash : TermKey → UInt64) : Key TermKey where
  tag := hash
  same a b := equal capturedKeys word a.1.val b.1.val && decide (a.2.val = b.2.val)
  exact a b := by simp [captured_key_eq_exact,Prod.ext_iff,Subtype.ext_iff]

variable {K J V : Type}

def Key.scan (k : Key J) (key : J) : Memo J V → Option V
  | [] => none
  | row :: rest =>
    if row.bucket = k.tag key ∧ k.same row.key key = true then some row.value else k.scan key rest

theorem Key.scan_eq [DecidableEq J] (k : Key J) (key : J) (rows : Memo J V) :
    k.scan key rows = lookup k.tag key rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [scan,lookup,k.exact,ih]

theorem derivative_replay (word : Reg → UInt64) (hash : MemoKey → UInt64)
    (key : Reg) (normal : key.Normal) (c : Scalar) (old new : Memo MemoKey Reg) (value : Reg)
    (solved : (derivativeKey word hash).scan (key,c) old = some value)
    (retained : Retains hash old new) :
    (recursiveMemoWithConstructs hash).resolve new key c = (value,new) := by
  rw [Key.scan_eq] at solved
  have hit := retained.2 (key,c) value solved
  rw [recursive_resolution_with_constructs_exact,recursive_frame_normal hash new key c normal]
  simp only [Control.run,hit,captured,ite_true]

theorem term_replay (word : Reg → UInt64) (hash : TermKey → UInt64)
    (key : NormalReg) (c : Scalar) (old new : Memo TermKey Plan) (value : Plan)
    (solved : (termKey word hash).scan (key,c) old = some value)
    (retained : Retains hash old new) :
    (rawRecursiveCalls hash).call new key c = (value,new) := by
  rw [Key.scan_eq] at solved
  have hit := retained.2 (key,c) value solved
  rw [raw_recursive_frame_exact]
  simp only [runRaw,hit]

variable [DecidableEq J] {m : Model K} {inner : Key K} {outer : Key EdgeKey}
  {ops : PrivateMemo m (Memo J V)} {cap : Nat} {s t : State K} {a b : Memo J V}
  {rule : Rule ops} {word : List Scalar} {letter : J → Scalar}

def Writes (rule : Rule ops) (letter : J → Scalar) : Prop :=
  ∀ key, rule.good key → ∀ c memo,
    Adds rule.hash (fun k => letter k = c) memo (ops.resolve memo key c).2

theorem Safe.writes {key next : K} {c : Scalar} (ok : Safe inner outer rule cap s a)
    (writes : Writes rule letter) (found : s.store.states[s.current]? = some key)
    (solved : ops.resolve a key c = (next,b)) :
    Adds rule.hash (fun k => letter k = c) a b := by
  have rows := writes key (ok.keys key (List.mem_of_getElem? found)) c a
  rw [solved] at rows
  exact rows

theorem Action.writes {move : Move K (Memo J V)} {c : Scalar}
    (act : Action inner outer ops cap s a c move) (ok : Safe inner outer rule cap s a)
    (writes : Writes rule letter) :
    Adds rule.hash (fun k => letter k = c) a move.memo := by
  cases act with
  | hit => exact .nil
  | share _ found resolved | fresh _ found resolved | refuse _ found resolved =>
    exact ok.writes writes found resolved

theorem History.writes [DecidableEq K] (hist : History inner outer ops cap s a word t b)
    (ok : Safe inner outer rule cap s a) (writes : Writes rule letter) :
    Adds rule.hash (fun k => letter k ∈ word) a b := by
  induction hist with
  | nil => exact .nil
  | cons step _ ih =>
    have first := step.writes ok writes
    have later := ih (step.safe ok)
    exact (first.weaken (fun _ h => List.mem_cons.mpr (.inl h))).trans
      (later.weaken (fun _ h => List.mem_cons.mpr (.inr h)))

variable [DecidableEq K] {worker : Worker} {start : K} {input : String}
  {cfg : Config} {samples : Samples} {bound : Nat} {out : Result K (Memo J V)}

theorem Certificate.unique (cert : Certificate worker inner outer rule start input cfg samples bound out)
    (writes : Writes rule letter) : Unique rule.hash out.memo :=
  (cert.history.writes cert.initial writes).unique (Unique.empty _)

theorem Certificate.memo_at (cert : Certificate worker inner outer rule start input cfg samples bound out)
    (writes : Writes rule letter) (n : Nat) (charged : n ≤ out.live.generated) :
    ∃ s a, History inner outer ops cfg.cap (seed worker inner start) []
        ((sourceWord input).take n) s a ∧ Unique rule.hash a ∧
      Adds rule.hash (fun k => letter k ∈ (sourceWord input).take n) [] a ∧
      Retains rule.hash a out.memo ∧ a.length ≤ out.memo.length := by
  obtain ⟨s,a,hist,_,_,_,growth,_⟩ := cert.at_prefix n charged
  have inserted := hist.writes cert.initial writes
  exact ⟨s,a,hist,inserted.unique (Unique.empty _),inserted,growth.memo,
    MatchRelD1MirCallKeyBudget.retained_rows_le growth.memo⟩

theorem derivative_writes (hash : MemoKey → UInt64) : Writes (derivativeRule hash) Prod.snd :=
  recursive_writes hash

theorem form_writes (hash : TermKey → UInt64) : Writes (formRule hash) Prod.snd :=
  fun key _ c memo => inspected_writes hash key c memo

theorem brzo_unique (hash : MemoKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    ∃ out, Certificate .brzozowski reg edge (derivativeRule hash) start input cfg samples
      (derivativeRouteCharge start input) out ∧ Unique hash out.memo := by
  obtain ⟨result,cert⟩ := brzo_store hash start normal input cfg samples width
  exact ⟨result,cert,cert.unique (derivative_writes hash)⟩

theorem anti_unique (hash : TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let initial := antimirovInitial start normal
    ∃ out, Certificate .antimirov form edge (formRule hash) initial input cfg samples
      (partialRouteCharge initial input) out ∧ Unique hash out.memo := by
  obtain ⟨result,cert⟩ := anti_store hash start normal input cfg samples width
  exact ⟨result,cert,cert.unique (form_writes hash)⟩

end RegexRel.SourceMatch.Residual
