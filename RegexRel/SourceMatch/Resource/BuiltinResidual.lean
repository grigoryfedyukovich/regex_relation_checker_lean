module

public import RegexRel.SourceMatch.ResidualJournal
public import RegexRel.MatchRelE2Ideal
public import RegexRel.MatchRelD3MirRawInspect
public import RegexRel.SourceMatch.Resource.BuiltinPrimitives
public import RegexRel.SourceMatch.Resource.BuiltinWeights

/-! The attempted scalar sequence is determined by normalization and a
dead-successor test. Private call charges include the attempted transition
that first produces the dead key, even if the interner refuses that key. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustResidualMatch (Model State Good keyAt seed advance advances)
open MatchRelD3MirAntimirov (Image Config Result walkImage attempt_projects pollExpired)
open MatchRelD2MemoWalk (PrivateMemo advanceWith advance_with_exact)
open MatchRelD1MirCallKeyBudget (routeCharge)
open MatchRelE2 (attempted idealKeys)
open MatchSource (Samples)

variable {K M : Type} [DecidableEq K]

/-- Truncation preserves the private memo, charged count, poll index and
result, even if a smaller cap or an earlier deadline interrupts the run. -/
theorem walk_attempted (m : Model K) (ops : PrivateMemo m M) (img : Image)
    (deadTest : img.deadWhen = true) (cfg : Config) (samples : Samples)
    (key : K) (word : List Scalar) (s : State K) (memo : M) (polls : Nat)
    (good : Good m s) (known : keyAt s s.current = some key) (valid : ops.Valid memo) :
    walkImage m ops img cfg samples (attempted m key word) s memo polls =
      walkImage m ops img cfg samples word s memo polls := by
  induction word generalizing key s memo polls with
  | nil => rfl
  | cons c cs ih =>
    rw [attempted, walkImage, walkImage]
    dsimp only
    by_cases timeout : pollExpired img samples cfg.deadline polls = true
    · simp only [timeout, ite_true]
    · simp only [ite_eq_right timeout]
      by_cases fit : s.generated + img.increment ≤ cfg.wordMax
      · simp only [fit, ite_true]
        let charged : State K := {s with generated := s.generated + img.increment}
        have present : keyAt charged charged.current = some key := known
        have projected := attempt_projects ops cfg.cap charged c memo key present
        have exactMove := advance_with_exact ops cfg.cap charged c memo valid
        change (MatchRelD3MirAntimirov.attempt ops cfg.cap charged c memo >>= _) = _
        rw [projected]
        cases moved : advanceWith ops cfg.cap charged c memo with
        | mk next updated =>
          have moveExact : next = advance m cfg.cap charged c ∧ ops.Valid updated := by
            simpa only [moved] using exactMove
          simp only [Bind.bind, Except.bind]
          cases next with
          | none => rfl
          | some t =>
            obtain ⟨safe,atKey,_,_⟩ := (advances m cfg.cap charged key c good present).2
              t moveExact.1.symm
            simp only [atKey, deadTest]
            by_cases dead : m.dead (m.step key c) = true
            · simp only [dead, BEq.refl, ite_true]
            · have off : m.dead (m.step key c) = false := Bool.eq_false_iff.mpr dead
              simp only [off, show (false == true) = false from rfl, Bool.false_eq_true, ite_false]
              exact ih (m.step key c) t updated (polls + 1) safe atKey moveExact.2
      · simp only [ite_eq_right fit]

/-- A cold-cache row ceiling computed from the ideal clipped input.
Outer cache hits and repeated structural keys can only lower occupancy. -/
def memoRows (m : Model K) (weight : K → Nat) (key : K) (word : List Scalar) : Nat :=
  routeCharge m weight key (attempted m key word)

theorem walk_memo_rows (m : Model K) (ops : PrivateMemo m M)
    (amount : M → Nat) (weight : K → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (charge : ∀ memo key c, keyOK key → amount (ops.resolve memo key c).2 ≤ amount memo + weight key)
    (img : Image) (deadTest : img.deadWhen = true) (cfg : Config) (samples : Samples)
    (key : K) (word : List Scalar) (s : State K) (memo : M) (polls : Nat)
    (good : Good m s) (known : keyAt s s.current = some key) (valid : ops.Valid memo)
    (normal : keyOK key) (out : Result K M)
    (ran : walkImage m ops img cfg samples word s memo polls = .ok out) :
    amount out.memo ≤ amount memo + memoRows m weight key word := by
  rw [← walk_attempted m ops img deadTest cfg samples key word s memo polls good known valid] at ran
  exact MatchRelD1MirCallKeyBudget.walk_memo_charge m ops amount weight keyOK preserve charge
    img cfg samples _ s memo polls key out good known normal valid ran

open Residual (Certificate Key Rule Tables Journal)
open MatchRelD1MirInit (Worker EdgeKey TwoResult twoSeed two_seed_projection live_seed_exact
  captured_initialize_rep edge_empty walk_two_preserves)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD1MirCallKeyBudget (checked_derivative_budget checked_partial_budget)
open MatchRelD1MirResidualLayouts (stateStride idStride outerStride memoStride)

private theorem certificate_memo_rows {K J V : Type} [DecidableEq K] [DecidableEq J]
    {m : Model K} {ops : PrivateMemo m (Residual.Memo J V)}
    {worker : Worker} {inner : Key K} {outer : Key EdgeKey} {rule : Rule ops}
    {start : K} {input : String} {cfg : Config} {samples : Samples} {oldBound : Nat}
    {out : Residual.Result K (Residual.Memo J V)}
    (cert : Certificate worker inner outer rule start input cfg samples oldBound out)
    (weight : K → Nat)
    (charge : ∀ memo key c, rule.good key →
      (ops.resolve memo key c).2.length ≤ memo.length + weight key) :
    out.memo.length ≤ memoRows m weight start (sourceWord input) := by
  have innerRep := (captured_initialize_rep worker inner.operations inner.laws #[] inner.empty
    (fun k => [k]) (fun _ => rfl) start).2
  have outerRep := edge_empty outer.operations #[] outer.empty
  obtain ⟨edges,_,_,projected⟩ := walk_two_preserves m worker inner.operations inner.laws
    outer.operations outer.laws ops worker.loopImage cfg samples (sourceWord input)
    (twoSeed worker inner.operations #[] (#[] : Residual.Rows EdgeKey) (fun k => [k]) start)
    [] [] 0 innerRep outerRep out cert.ran
  change walkImage m ops worker.loopImage cfg samples (sourceWord input)
    ((twoSeed worker inner.operations #[] (#[] : Residual.Rows EdgeKey) (fun k => [k]) start).project []).model
    [] 0 = .ok (out.project edges).model at projected
  rw [two_seed_projection, live_seed_exact worker inner.operations #[] (fun k => [k]) (fun _ => rfl) start]
    at projected
  have dead : worker.loopImage.deadWhen = true := by cases worker <;> rfl
  simpa only [List.length_nil, Nat.zero_add, MatchRelD1MirInit.TwoResult.project,
    MatchRelD1MirInit.LiveResult.model] using
    walk_memo_rows m ops List.length weight rule.good rule.preserve charge worker.loopImage dead
      cfg samples start (sourceWord input) (seed start) [] 0 (RustResidualMatch.start_good m start)
      rfl cert.initial.valid (cert.initial.keys start (by rw [Residual.seed_eq]; simp))
      (out.project edges).model projected

/-- Three table ceilings and a vector ceiling. A cache row is one
occupied key/value pair. For a state we count a vector row and ID row
separately, even when the underlying expression is shared. -/
structure Rows where
  states : Nat
  transitions : Nat
  memo : Nat

def rowBudget (m : Model K) (weight : K → Nat) (start : K) (subject : String) (cap : Nat) : Rows :=
  let word := sourceWord subject
  ⟨min (max 1 cap) (word.length + 1), word.length, memoRows m weight start word⟩

def Rows.bytes (r : Rows) (w : Worker) (vec table : Policy) :=
  2 * (vec.one (stateStride w) r.states +
    table.one (idStride w) r.states +
    table.one outerStride r.transitions +
    table.one (memoStride w) r.memo)

/-- Joint old/new requests at the vector and all three tables.
Overlapping relocation is allowed and charged at all four sites. -/
structure Rows.Buffers (r : Rows) (vec table : Policy) where
  state : Request vec r.states × Request vec r.states
  ids : Request table r.states × Request table r.states
  edge : Request table r.transitions × Request table r.transitions
  memo : Request table r.memo × Request table r.memo

def Rows.Buffers.bytes {r : Rows} {vec table : Policy} (b : r.Buffers vec table) (w : Worker) :=
  (b.state.1.bytes (stateStride w) + b.state.2.bytes (stateStride w)) +
  (b.ids.1.bytes (idStride w) + b.ids.2.bytes (idStride w)) +
  (b.edge.1.bytes outerStride + b.edge.2.bytes outerStride) +
  (b.memo.1.bytes (memoStride w) + b.memo.2.bytes (memoStride w))

theorem Rows.Buffers.bound {r : Rows} {vec table : Policy} (b : r.Buffers vec table) (w : Worker) :
    b.bytes w ≤ r.bytes w vec table := by
  have state := relocation_bytes (stateStride w) b.state.1 b.state.2
  have id := relocation_bytes (idStride w) b.ids.1 b.ids.2
  have edge := relocation_bytes outerStride b.edge.1 b.edge.2
  have memo := relocation_bytes (memoStride w) b.memo.1 b.memo.2
  unfold Rows.Buffers.bytes Rows.bytes
  omega

theorem Rows.Buffers.signed {r : Rows} {vec table : Policy}
    (b : r.Buffers vec table) (w : Worker) (fits : r.bytes w vec table < 2^63) :
    b.bytes w < 2^63 := (b.bound w).trans_lt fits

structure Rows.Covers {K J V : Type} (r : Rows) (t : Tables K J V) : Prop where
  state : t.states.length ≤ r.states
  ids : t.ids.size ≤ r.states
  edge : t.transitions.size ≤ r.transitions
  privateMemo : t.memo.length ≤ r.memo

theorem Rows.Covers.occupied {K J V : Type} {r : Rows} {t : Tables K J V} (covers : r.Covers t) :
    t.count ≤ 2 * r.states + r.transitions + r.memo := by
  unfold Tables.count
  have := covers.state
  have := covers.ids
  have := covers.edge
  have := covers.privateMemo
  omega

theorem journal_rows {K J V : Type} [DecidableEq J] {inner : Key K} {outer : Key EdgeKey}
    {hash : J → UInt64} {cap : Nat} {first last : Tables K J V}
    (journal : Journal inner outer hash cap first last) :
    first.states.length ≤ last.states.length ∧ first.ids.size ≤ last.ids.size ∧
    first.transitions.size ≤ last.transitions.size ∧ first.memo.length ≤ last.memo.length := by
  induction journal with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | add _ step ih =>
    obtain ⟨a,b,c,d⟩ := ih
    cases step <;> simp only [Key.size_put, List.length_cons, List.length_append, List.length_nil] <;> omega

theorem Rows.Covers.before {K J V : Type} [DecidableEq J] {inner : Key K} {outer : Key EdgeKey}
    {hash : J → UInt64} {cap : Nat} {first last : Tables K J V} {r : Rows}
    (journal : Journal inner outer hash cap first last) (covers : r.Covers last) : r.Covers first := by
  obtain ⟨a,b,c,d⟩ := journal_rows journal
  exact ⟨a.trans covers.state,b.trans covers.ids,c.trans covers.edge,d.trans covers.privateMemo⟩

/-- Bounds each named collection at the end and therefore at every
intermediate journal point, including during private memo insertion. -/
theorem certificate_rows {K J V : Type} [DecidableEq K] [DecidableEq J]
    {m : Model K} {ops : PrivateMemo m (Residual.Memo J V)}
    {worker : Worker} {inner : Key K} {outer : Key EdgeKey} {rule : Rule ops}
    {start : K} {input : String} {cfg : Config} {samples : Samples} {oldBound : Nat}
    {out : Residual.Result K (Residual.Memo J V)}
    (cert : Certificate worker inner outer rule start input cfg samples oldBound out)
    (weight : K → Nat)
    (charge : ∀ memo key c, rule.good key →
      (ops.resolve memo key c).2.length ≤ memo.length + weight key) :
    (rowBudget m weight start input cfg.cap).Covers (Residual.tables out.live out.memo) := by
  have states := le_min cert.last.bound
    (cert.last.connected.trans (Nat.add_le_add_right (cert.last.cost.trans cert.steps) 1))
  exact ⟨states,cert.last.paired.le.trans states,cert.last.cost.trans cert.steps,
    certificate_memo_rows cert weight charge⟩

def derivativeRows (start : Reg) (subject : String) (cap : Nat) : Rows :=
  rowBudget RustResidualMatch.brzozowski regWeight start subject cap

def partialRows (start : NormalForm) (subject : String) (cap : Nat) : Rows :=
  rowBudget MatchRelD3MirRawConstruct.inspectedModel (fun k => formWeight k.val) start subject cap

theorem derivative_row_certificate (hash : MemoKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    ∃ out, Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      start input cfg samples (MatchRelD1MirCallKeyBudget.derivativeRouteCharge start input) out ∧
      (derivativeRows start input cfg.cap).Covers (Residual.tables out.live out.memo) := by
  obtain ⟨out,cert⟩ := Residual.brzo_store hash start normal input cfg samples width
  exact ⟨out,cert,certificate_rows cert regWeight
    (fun memo key c ok => by simpa only [regWeight_exact] using checked_derivative_budget hash key ok c memo)⟩

theorem partial_row_certificate (hash : TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    let form := MatchRelD1MirInit.antimirovInitial start normal
    ∃ out, Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      form input cfg samples (MatchRelD1MirCallKeyBudget.partialRouteCharge form input) out ∧
      (partialRows form input cfg.cap).Covers (Residual.tables out.live out.memo) := by
  obtain ⟨out,cert⟩ := Residual.anti_store hash start normal input cfg samples width
  exact ⟨out,cert,certificate_rows cert (fun k => formWeight k.val)
    (fun memo key c _ => by simpa only [formWeight_exact, MatchRelD1MirCallKeyBudget.measure] using checked_partial_budget hash key c memo)⟩

end RegexRel.SourceMatch.Resource

