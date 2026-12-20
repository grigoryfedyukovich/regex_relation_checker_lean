module

public import RegexRel.SourceMatch.AntiMemo
public import RegexRel.SourceMatch.Subject
public import RegexRel.SourceMatch.Clock

/-!
# Antimirov Match on a byte cursor

The outer option distinguishes a bad byte cursor or exhausted recursion
budget from the worker's own exits. A well-formed string requires at most
one extra iterator call after the last Unicode scalar.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelD3MirAntimirov (Config Fault Result captured walkImage attempt done packRaw pollExpired)
open MatchRelG3Execution (frontier)
open RustAntimirovSearch (NormalForm sourceForm)
open RustResidualMatch (State antimirov seed keyAt)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelG3Measured (Hashes)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)
open MatchSource (Samples clock nanos)
open RustParserStream (currentOffset)
open MatchCLI (Request)
open MatchReport (RawResult)
open RustNfaArena (Resources)

open MatchRelD3MirRawConstruct (checkedMemo)
open MatchRelD1MirInit (antiInitial antimirov_worker_initial_exact)
open RustResidualAlgebra (Reg)

def config (q : Request) : Config := ⟨q.cap,q.deadline,2^64-1⟩

/-- Actual Duration comparison for representable calls. Totalize the model
on unrepresentable schedules to keep the worker interface unrestricted. -/
def expired (samples : Samples) (deadline cursor : Nat) : Bool :=
  if nanos samples cursor < 2^64 * 1000000000 ∧ deadline < 2^64 then
    Clock.late (nanos samples cursor) deadline
  else pollExpired captured samples deadline cursor

theorem expired_eq (samples : Samples) (d n : Nat) :
    expired samples d n = pollExpired captured samples d n := by
  unfold expired
  split
  · rename_i h
    rw [(Clock.late_exact h.1 h.2).1]
    change decide (_ ≤ _) = (decide (_ ≤ _) == true)
    simp
  · rfl

def terminal (samples : Samples) (cursor : Nat) : Nat :=
  if nanos samples cursor < 2^64 * 1000000000 then
    Clock.reportMs (Clock.splitNs (nanos samples cursor))
  else clock samples cursor

theorem terminal_eq (samples : Samples) (cursor : Nat) :
    terminal samples cursor = clock samples cursor := by
  unfold terminal
  split
  · rename_i h
    exact (Clock.split_exact h).2.2.1
  · rfl

def byteWalk (hash : TermKey → UInt64) (cfg : Config) (samples : Samples)
    (bytes : ByteArray) : Nat → Nat → State NormalForm → FormMemo → Nat → Option (Except Fault Exit)
  | 0, _, _, _, _ => none
  | fuel+1, off, state, memo, polls =>
    match Subject.read bytes off with
    | none => none
    | some none => some (done antimirov captured state memo polls)
    | some (some (c,finish)) =>
      if expired samples cfg.deadline polls then
        some (.ok ⟨⟨.timeout,state⟩,memo,polls + 1⟩)
      else if state.generated + 1 ≤ cfg.wordMax then
        let charged := {state with generated := state.generated + 1}
        match attempt (checkedMemo hash) cfg.cap charged c memo with
        | .error f => some (.error f)
        | .ok (none,memo') => some (.ok ⟨⟨.stateLimit,charged⟩,memo',polls + 1⟩)
        | .ok (some next,memo') =>
          match keyAt next next.current with
          | none => some (.error .absentState)
          | some key =>
            if antimirov.dead key == captured.deadWhen then
              some (done antimirov captured next memo' (polls + 1))
            else byteWalk hash cfg samples bytes fuel finish next memo' (polls + 1)
      else some (.error .arithmeticOverflow)

theorem byteWalk_exact (hash : TermKey → UInt64) (cfg : Config) (samples : Samples)
    (s : String) (i : Nat) (word : List Scalar) (rest : (sourceWord s).drop i = word)
    (state : State NormalForm) (memo : FormMemo) (polls : Nat) :
    byteWalk hash cfg samples s.toByteArray (word.length+1) (currentOffset s i) state memo polls =
      some (walkImage antimirov (checkedMemo hash) captured cfg samples word state memo polls) := by
  induction word generalizing i state memo polls with
  | nil => rw [List.length_nil, byteWalk, Subject.read_nil rest, walkImage]
  | cons c cs ih =>
    have tail : (sourceWord s).drop (i+1) = cs := by rw [← List.drop_drop, rest]; rfl
    rw [List.length_cons, byteWalk, Subject.read_cons rest, walkImage]
    simp only [expired_eq, show captured.increment = 1 from rfl, Bind.bind, Except.bind]
    split
    · rfl
    · split
      · split <;> rename_i same <;> rw [same] <;> try rfl
        simp only
        split <;> rename_i sameKey <;> rw [sameKey]
        simp only
        split
        · rfl
        · exact ih _ tail _ _ _
      · rfl

def invoke (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :=
  byteWalk h.partials (config q) samples s.toByteArray (s.length+1) 0
    (antiInitial (Reg.fromExpr e) (Reg.fromExpr_normal e)) [] 0

theorem invoke_eq (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    invoke h samples e s q =
      some (walkImage antimirov (checkedMemo h.partials) captured (config q) samples
        (sourceWord s) (seed (sourceForm e)) [] 0) := by
  have same := byteWalk_exact h.partials (config q) samples s 0 (sourceWord s) List.drop_zero
    (seed (sourceForm e)) [] 0
  rw [(MatchRelA3ValidatorCalls.chars_start s).1, MatchSubjectIdentity.source_length] at same
  rw [invoke,antimirov_worker_initial_exact]
  exact same

def run (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) : Option RawResult :=
  (invoke h samples e s q).bind fun result =>
    result.toOption.map fun out => packRaw captured s (terminal samples out.polls) out.report

theorem pack_observe (s : String) (samples : Samples) (x y : Except Fault Exit)
    (eq : observe x = observe y) :
    (x.toOption.map fun out => packRaw captured s (clock samples out.polls) out.report) =
    (y.toOption.map fun out => packRaw captured s (clock samples out.polls) out.report) := by
  have project (z : Except Fault Exit) :
      (z.toOption.map fun out => packRaw captured s (clock samples out.polls) out.report) =
      ((observe z).toOption.map fun out => packRaw captured s (clock samples out.2) out.1) := by
    cases z <;> rfl
  rw [project x,project y,eq]

theorem run_eq (h : Hashes) (rs : Resources) (samples : Samples) (e : Expr) (s : String)
    (q : Request) :
    run h samples e s q = (MatchRelG3Execution.methods h rs samples).antimirov e s q := by
  unfold run
  simp only [invoke_eq, terminal_eq]
  exact pack_observe s samples _ _
    (checked_agree h.partials (config q) samples (sourceWord s) (sourceForm e))

end RegexRel.SourceMatch.Anti
