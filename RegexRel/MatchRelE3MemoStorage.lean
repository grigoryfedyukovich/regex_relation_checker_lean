module

public import RegexRel.MatchRelD3MemoWalk
public import RegexRel.MatchRelE3LiveStorage

@[expose] public section

namespace RegexRel.MatchRelE3

open RustResidualMatch
open RustDerivativeSearch (Limits)
open MatchRelD2MemoWalk (PrivateMemo advanceWith advance_with_exact walkWith walk_with_exact)

variable {K Memo V : Type} [DecidableEq K]

/-- The source key for each charged scalar, in order. A capacity refusal
still has a source at the charged attempt. A timeout contributes no source. -/
def chargedSources (m : Model K) (lim : Limits) : List Scalar → State K → List (Option K)
  | [], _ => []
  | c :: cs, s =>
    if lim.deadline ≤ lim.clock s.generated then []
    else
      keyAt s s.current ::
        match advance m lim.maxStates {s with generated := s.generated + 1} c with
        | none => []
        | some t =>
          match keyAt t t.current with
          | none => []
          | some k => if m.dead k then [] else chargedSources m lim cs t

def sourceCost (weight : Option K → Nat) (sources : List (Option K)) : Nat :=
  (sources.map weight).sum

omit [DecidableEq K] in
private theorem source_cost_cons (weight : Option K → Nat) (key : Option K) (keys : List (Option K)) :
    sourceCost weight (key :: keys) = weight key + sourceCost weight keys := rfl

omit [DecidableEq K] in
private theorem finish_keeps_state (m : Model K) (s : State K) : (finish m s).after = s := by
  unfold finish
  split <;> rfl

theorem charged_sources_length {m : Model K} {lim : Limits} {word : List Scalar}
    {s : State K} {k : K} (good : Good m s) (known : keyAt s s.current = some k) :
    (walk m lim word s).after.generated = s.generated + (chargedSources m lim word s).length := by
  induction word generalizing s k with
  | nil => simp [walk, chargedSources, finish_keeps_state]
  | cons c cs ih =>
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [walk, chargedSources, late]
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => simp [walk, chargedSources, late, moved]
    | some t =>
      obtain ⟨wf, found, _, count⟩ :=
        (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
      change t.generated = s.generated + 1 at count
      by_cases dead : m.dead (m.step k c) = true
      · simp [walk, chargedSources, late, moved, found, dead, finish_keeps_state, count]
      · simpa [walk, chargedSources, late, moved, found, dead, count,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih wf found

theorem charged_sources_prefix (m : Model K) (lim : Limits) (pre post : List Scalar) (s : State K) :
    chargedSources m lim pre s <+: chargedSources m lim (pre ++ post) s := by
  induction pre generalizing s with
  | nil => simp [chargedSources]
  | cons c cs ih =>
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [chargedSources, late]
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => simp [chargedSources, late, moved]
    | some t =>
      cases read : keyAt t t.current with
      | none => simp [chargedSources, late, moved, read]
      | some k =>
        by_cases dead : m.dead k = true
        · simp [chargedSources, late, moved, read, dead]
        · obtain ⟨suffix, same⟩ := ih t
          exact ⟨suffix, by simp [chargedSources, late, moved, read, dead, ← same]⟩

private theorem lookup_miss_key_absent (hash : K → UInt64) (compute : K → V)
    (rows : List (RustResidualCache.Entry K V)) (key : K)
    (valid : RustResidualCache.Valid hash compute rows)
    (miss : RustResidualCache.lookup hash key rows = none) :
    key ∉ rows.map RustResidualCache.Entry.key := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    by_cases same : row.key = key
    · have bucket : row.bucket = hash key :=
        (valid row List.mem_cons_self).1.trans (congrArg hash same)
      simp [RustResidualCache.lookup, same, bucket] at miss
    · have tailMiss : RustResidualCache.lookup hash key rows = none := by
        simpa [RustResidualCache.lookup, same] using miss
      exact List.not_mem_cons_of_ne_of_not_mem (Ne.symm same)
        (ih (fun e he => valid e (List.mem_cons_of_mem _ he)) tailMiss)

theorem memo_row_growth (hash : K → UInt64) (compute : K → V) (key : K)
    (rows : List (RustResidualCache.Entry K V))
    (valid : RustResidualCache.Valid hash compute rows)
    (unique : (rows.map RustResidualCache.Entry.key).Nodup) :
    let next := (RustResidualCache.memo hash compute key rows).2
    RustResidualCache.Valid hash compute next ∧
      (next.map RustResidualCache.Entry.key).Nodup ∧
      rows.length ≤ next.length ∧ next.length ≤ rows.length + 1 := by
  refine ⟨(RustResidualCache.cache_transparency hash compute key rows valid).2, ?_⟩
  cases hit : RustResidualCache.lookup hash key rows with
  | some value => simp [RustResidualCache.memo, hit, unique]
  | none =>
    have fresh := lookup_miss_key_absent hash compute rows key valid hit
    simp [RustResidualCache.memo, hit, fresh, unique]

/-- A logical row count and its invariant. Each resolver invocation can
keep existing rows and add at most the weight of its input key. -/
structure MemoRows (m : Model K) (ops : PrivateMemo m Memo) where
  count : Memo → Nat
  GoodRows : Memo → Prop
  valid : ∀ memo, GoodRows memo → ops.Valid memo
  weight : Option K → Nat
  resolve_rows : ∀ memo key c, GoodRows memo →
    let next := (ops.resolve memo key c).2
    GoodRows next ∧ count memo ≤ count next ∧ count next ≤ count memo + weight (some key)

theorem MemoRows.advance_rows {m : Model K} {ops : PrivateMemo m Memo}
    (measure : MemoRows m ops) (cap : Nat) (s : State K) (c : Scalar) (memo : Memo)
    (good : measure.GoodRows memo) :
    let next := (advanceWith ops cap s c memo).2
    measure.GoodRows next ∧ measure.count memo ≤ measure.count next ∧
      measure.count next ≤ measure.count memo + measure.weight (keyAt s s.current) := by
  cases hit : lookup s.current c s.cache with
  | some id => simp [advanceWith, hit, good]
  | none =>
    cases read : keyAt s s.current with
    | none => simp [advanceWith, hit, read, good]
    | some key =>
      simpa [advanceWith, hit, read] using measure.resolve_rows memo key c good

/-- A timely interner refusal includes the final source in the budget
and retains the resolved memo, even though the state table cannot grow. -/
theorem refused_memo_source {m : Model K} {ops : PrivateMemo m Memo}
    (lim : Limits) (s : State K) (c : Scalar) (tail : List Scalar) (memo : Memo)
    (key : K) (valid : ops.Valid memo) (timely : lim.clock s.generated < lim.deadline)
    (miss : lookup s.current c s.cache = none) (read : keyAt s s.current = some key)
    (refused : intern s.states (ops.resolve memo key c).1 lim.maxStates = none) :
    let charged := {s with generated := s.generated + 1}
    chargedSources m lim (c :: tail) s = [some key] ∧
      walkWith ops lim (c :: tail) s memo = (⟨.stateLimit, charged⟩, (ops.resolve memo key c).2) := by
  let charged := {s with generated := s.generated + 1}
  have denied : advanceWith ops lim.maxStates charged c memo = (none, (ops.resolve memo key c).2) :=
    MatchRelD2MemoWalk.refused_candidate_retains_memo ops lim.maxStates charged c memo key miss read refused
  have step : advance m lim.maxStates charged c = none := by
    simpa only [denied] using
      (advance_with_exact ops lim.maxStates charged c memo valid).1.symm
  have late := Nat.not_le_of_lt timely
  change advance m lim.maxStates {s with generated := s.generated + 1} c = none at step
  change advanceWith ops lim.maxStates {s with generated := s.generated + 1} c memo = _ at denied
  simp [chargedSources, walkWith, late, read, step, denied]

theorem MemoRows.walk_rows {m : Model K} {ops : PrivateMemo m Memo}
    (measure : MemoRows m ops) (lim : Limits) (word : List Scalar) (s : State K)
    (memo : Memo) (good : measure.GoodRows memo) :
    let next := (walkWith ops lim word s memo).2
    measure.GoodRows next ∧ measure.count memo ≤ measure.count next ∧
      measure.count next ≤ measure.count memo +
        sourceCost measure.weight (chargedSources m lim word s) := by
  induction word generalizing s memo with
  | nil => simp [walkWith, chargedSources, sourceCost, good]
  | cons c cs ih =>
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [walkWith, chargedSources, sourceCost, late, good]
    let charged := {s with generated := s.generated + 1}
    have same := (advance_with_exact ops lim.maxStates charged c memo (measure.valid memo good)).1
    have bounds := measure.advance_rows lim.maxStates charged c memo good
    cases ran : advanceWith ops lim.maxStates charged c memo with
    | mk attempt memoNext =>
      have stepExact : advance m lim.maxStates charged c = attempt := by
        simpa only [ran] using same.symm
      have bounds' : measure.GoodRows memoNext ∧ measure.count memo ≤ measure.count memoNext ∧
          measure.count memoNext ≤ measure.count memo + measure.weight (keyAt s s.current) := by
        simpa only [ran, charged, keyAt] using bounds
      cases attempt with
      | none =>
        have stepExact' : advance m lim.maxStates {s with generated := s.generated + 1} c = none :=
          stepExact
        have ran' : advanceWith ops lim.maxStates {s with generated := s.generated + 1} c memo =
            (none, memoNext) := ran
        simpa [walkWith, chargedSources, sourceCost, late, ran', stepExact'] using bounds'
      | some t =>
        have stepExact' : advance m lim.maxStates {s with generated := s.generated + 1} c = some t :=
          stepExact
        have ran' : advanceWith ops lim.maxStates {s with generated := s.generated + 1} c memo =
            (some t, memoNext) := ran
        cases read : keyAt t t.current with
        | none => simpa [walkWith, chargedSources, sourceCost, late, ran', stepExact', read] using bounds'
        | some k =>
          by_cases dead : m.dead k = true
          · simpa [walkWith, chargedSources, sourceCost, late, ran', stepExact', read, dead] using bounds'
          · obtain ⟨nextGood, grows, fits⟩ := ih t memoNext bounds'.1
            simp only [walkWith, chargedSources, late, ite_false, ran', stepExact', read, dead,
              Bool.false_eq_true, source_cost_cons]
            exact ⟨nextGood, bounds'.2.1.trans grows, by omega⟩


theorem MemoRows.prefix_rows {m : Model K} {ops : PrivateMemo m Memo}
    (measure : MemoRows m ops) (lim : Limits) (pre post : List Scalar) (s : State K)
    (memo : Memo) (good : measure.GoodRows memo) :
    measure.count (walkWith ops lim pre s memo).2 ≤
      measure.count (walkWith ops lim (pre ++ post) s memo).2 := by
  induction pre generalizing s memo with
  | nil => exact (measure.walk_rows lim post s memo good).2.1
  | cons c cs ih =>
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [walkWith, late]
    have rows := measure.advance_rows lim.maxStates {s with generated := s.generated + 1} c memo good
    cases ran : advanceWith ops lim.maxStates {s with generated := s.generated + 1} c memo with
    | mk attempt memoNext =>
      have goodNext : measure.GoodRows memoNext := by
        simpa only [ran] using rows.1
      cases attempt with
      | none => simp [walkWith, late, ran]
      | some t =>
        cases read : keyAt t t.current with
        | none => simp [walkWith, late, ran, read]
        | some k =>
          by_cases dead : m.dead k = true
          · simp [walkWith, late, ran, read, dead]
          · simpa [walkWith, late, ran, read, dead] using ih t memoNext goodNext

omit [DecidableEq K] in
theorem unit_source_cost (sources : List (Option K)) :
    sourceCost (fun _ => 1) sources = sources.length := by
  induction sources <;> simp_all [sourceCost, Nat.add_comm]

open MatchRelD2Steps (MemoKey compute)

def derivativeRows (hash : MemoKey → UInt64) :
    MemoRows brzozowski (MatchRelD2MemoWalk.brzozowskiMemo hash) where
  count := List.length
  GoodRows rows := RustResidualCache.Valid hash compute rows ∧
    (rows.map RustResidualCache.Entry.key).Nodup
  valid _ good := good.1
  weight _ := 1
  resolve_rows memo key c good := by
    obtain ⟨valid, unique, lower, upper⟩ := memo_row_growth hash compute (key, c) memo good.1 good.2
    exact ⟨⟨valid, unique⟩, lower, upper⟩

/-- From an empty memo, every Brzozowski row has a unique structural
key and is covered by the charged scalar count. -/
theorem derivative_memo_rows (hash : MemoKey → UInt64) (lim : Limits) (word : List Scalar)
    (start : RustResidualAlgebra.Reg) :
    let out := walkWith (MatchRelD2MemoWalk.brzozowskiMemo hash) lim word (seed start) []
    (out.2.map RustResidualCache.Entry.key).Nodup ∧ out.2.length ≤ out.1.after.generated := by
  let measure := derivativeRows hash
  have good : measure.GoodRows [] := ⟨by simp [RustResidualCache.Valid], List.nodup_nil⟩
  have bounds := measure.walk_rows lim word (seed start) [] good
  have lengthEq :=
    charged_sources_length (m := brzozowski) (lim := lim) (word := word) (start_good _ start) rfl
  have same := (walk_with_exact _ lim word (seed start) [] (measure.valid _ good)).1
  refine ⟨bounds.1.2, ?_⟩
  change (walkWith _ lim word (seed start) []).2.length ≤ (walkWith _ lim word (seed start) []).1.after.generated
  rw [same, lengthEq]
  simpa [measure, derivativeRows, seed, unit_source_cost] using bounds.2.2

open MatchRelD3MemoWalk (TermKey FormMemo computePlan memoPlans resolve antimirovMemo)
open RustResidualAlgebra (Reg)

theorem memo_plans_row_growth (hash : TermKey → UInt64) (c : Scalar)
    (rs : List Reg) (normal : ∀ r ∈ rs, r.Normal) (memo : FormMemo)
    (valid : RustResidualCache.Valid hash computePlan memo)
    (unique : (memo.map RustResidualCache.Entry.key).Nodup) :
    let next := (memoPlans hash c rs normal memo).2
    RustResidualCache.Valid hash computePlan next ∧
      (next.map RustResidualCache.Entry.key).Nodup ∧
      memo.length ≤ next.length ∧ next.length ≤ memo.length + rs.length := by
  induction rs generalizing memo with
  | nil => exact ⟨valid, unique, Nat.le_refl _, Nat.le_refl _⟩
  | cons r rs ih =>
    let key : TermKey := (⟨r, normal r List.mem_cons_self⟩, c)
    let tailNormal (t : Reg) (ht : t ∈ rs) := normal t (List.mem_cons_of_mem _ ht)
    obtain ⟨headValid, headUnique, headLower, headUpper⟩ :=
      memo_row_growth hash computePlan key memo valid unique
    obtain ⟨tailValid, tailUnique, tailLower, tailUpper⟩ :=
      ih tailNormal (RustResidualCache.memo hash computePlan key memo).2 headValid headUnique
    let next := (memoPlans hash c rs tailNormal (RustResidualCache.memo hash computePlan key memo).2).2
    change RustResidualCache.Valid hash computePlan next ∧
      (next.map RustResidualCache.Entry.key).Nodup ∧
      memo.length ≤ next.length ∧ next.length ≤ memo.length + (r :: rs).length
    refine ⟨tailValid, tailUnique, headLower.trans tailLower, ?_⟩
    apply tailUpper.trans
    have total := Nat.add_le_add_right headUpper rs.length
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using total

/-- Weight a charged source by the number of its normalized terms. -/
def formWeight (form : Option RustAntimirovSearch.NormalForm) : Nat :=
  form.elim 0 (fun f => f.val.length)

def antimirovRows (hash : TermKey → UInt64) :
    MemoRows antimirov (antimirovMemo hash) where
  count := List.length
  GoodRows rows := RustResidualCache.Valid hash computePlan rows ∧
    (rows.map RustResidualCache.Entry.key).Nodup
  valid _ good := good.1
  weight := formWeight
  resolve_rows memo form c good := by
    obtain ⟨valid, unique, lower, upper⟩ :=
      memo_plans_row_growth hash c form.val form.property memo good.1 good.2
    exact ⟨⟨valid, unique⟩, lower, upper⟩

/-- The Antimirov plan memo has one row per distinct normalized term
and scalar key. Its budget sums the reached source form lengths. -/
theorem antimirov_memo_rows (hash : TermKey → UInt64) (lim : Limits) (word : List Scalar)
    (start : RustAntimirovSearch.NormalForm) :
    let out := walkWith (antimirovMemo hash) lim word (seed start) []
    (out.2.map RustResidualCache.Entry.key).Nodup ∧
      out.2.length ≤ sourceCost formWeight (chargedSources antimirov lim word (seed start)) := by
  let measure := antimirovRows hash
  have good : measure.GoodRows [] := ⟨by simp [RustResidualCache.Valid], List.nodup_nil⟩
  have bounds := measure.walk_rows lim word (seed start) [] good
  exact ⟨bounds.1.2, by simpa [measure, antimirovRows] using bounds.2.2⟩

/-- A reached snapshot can use different logical sizes for state slots,
ID edges and private memo rows. Shared input identities are counted once. -/
theorem memo_prefix_worker_slots {Id : Type} [DecidableEq Id] {m : Model K}
    {ops : PrivateMemo m Memo} (measure : MemoRows m ops) (lim : Limits) (start : K)
    (pre post : List Scalar) (initial : Memo) (good : measure.GoodRows initial)
    (shared worker : Finset Id) (perState perEdge perMemo scratch : Nat)
    (occupancy :
      let reached := walkWith ops lim pre (seed start) initial
      (worker \ shared).card ≤ reached.1.after.states.length * perState +
        reached.1.after.cache.length * perEdge + measure.count reached.2 * perMemo + scratch) :
    (shared ∪ worker).card ≤ shared.card +
      (max 1 lim.maxStates * perState +
        (walk m lim (pre ++ post) (seed start)).after.generated * perEdge +
        (measure.count initial + sourceCost measure.weight
          (chargedSources m lim (pre ++ post) (seed start))) * perMemo + scratch) := by
  have origin : keyAt (seed start) (seed start).current = some start := rfl
  obtain ⟨stateBound, edgeBound⟩ :=
    residual_walk_storage (lim := lim) (w := pre) (start_good m start) origin
  have exactReport := (walk_with_exact ops lim pre (seed start) initial (measure.valid _ good)).1
  have memoBound := (measure.prefix_rows lim pre post (seed start) initial good).trans
    (measure.walk_rows lim (pre ++ post) (seed start) initial good).2.2
  have uniqueShared : (shared ∪ worker).card = shared.card + (worker \ shared).card := by
    simpa [LiveStorage.peak] using
      (LiveStorage.peak_exact (Id := Id) ⟨shared, worker, worker, worker, worker⟩)
  have states : (walk m lim pre (seed start)).after.states.length ≤ max 1 lim.maxStates := by
    simpa [seed] using stateBound
  have charges : (walk m lim pre (seed start)).after.generated ≤
      (walk m lim (pre ++ post) (seed start)).after.generated := by
    rw [charged_sources_length (start_good m start) origin,
      charged_sources_length (start_good m start) origin]
    exact Nat.add_le_add_left (charged_sources_prefix m lim pre post (seed start)).length_le _
  have edges : (walk m lim pre (seed start)).after.cache.length ≤
      (walk m lim (pre ++ post) (seed start)).after.generated :=
    (by simpa [seed] using edgeBound
      : (walk m lim pre (seed start)).after.cache.length ≤
        (walk m lim pre (seed start)).after.generated).trans charges
  dsimp only at occupancy
  rw [exactReport] at occupancy
  rw [uniqueShared]
  exact Nat.add_le_add_left (occupancy.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ states)
      (Nat.mul_le_mul_right _ edges)) (Nat.mul_le_mul_right _ memoBound)) _)) _

theorem memo_phase_peak {Id : Type} [DecidableEq Id] {m : Model K}
    {ops : PrivateMemo m Memo} (measure : MemoRows m ops) (lim : Limits) (start : K)
    (pre post : List Scalar) (initial : Memo) (good : measure.GoodRows initial)
    (storage : LiveStorage Id) (perState perEdge perMemo scratch setup validation rendering : Nat)
    (occupancy :
      let reached := walkWith ops lim pre (seed start) initial
      (storage.worker \ storage.shared).card ≤ reached.1.after.states.length * perState +
        reached.1.after.cache.length * perEdge + measure.count reached.2 * perMemo + scratch)
    (setupFit : (storage.setup \ storage.shared).card ≤ setup)
    (validationFit : (storage.validation \ storage.shared).card ≤ validation)
    (renderingFit : (storage.rendering \ storage.shared).card ≤ rendering) :
    let workerBound := max 1 lim.maxStates * perState +
      (walk m lim (pre ++ post) (seed start)).after.generated * perEdge +
      (measure.count initial + sourceCost measure.weight
        (chargedSources m lim (pre ++ post) (seed start))) * perMemo + scratch
    storage.peak ≤ storage.shared.card + max setup (max workerBound (max validation rendering)) := by
  let snapshot : LiveStorage Id :=
    ⟨storage.shared, storage.worker, storage.worker, storage.worker, storage.worker⟩
  have sharedOnce : (storage.shared ∪ storage.worker).card =
      storage.shared.card + (storage.worker \ storage.shared).card := by
    simpa [snapshot, LiveStorage.peak] using snapshot.peak_exact
  have bound := memo_prefix_worker_slots measure lim start pre post initial good
    storage.shared storage.worker perState perEdge perMemo scratch occupancy
  rw [sharedOnce] at bound
  exact storage.peak_bound (Nat.le_refl _) setupFit
    (Nat.le_of_add_le_add_left bound) validationFit renderingFit


end RegexRel.MatchRelE3
