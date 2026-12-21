module

public import RegexRel.SourceMatch.Resource.BuiltinResidual
public import RegexRel.SourceMatch.Resource.BuiltinPayload
public import RegexRel.SourceRelation.Checked.LiveStorage

/-! Accounting for owned payloads. The shared schedule below separates
retained storage from transient copies. The residual worker charges
structural key words, including nested constructor fields. The forward
relation consumer uses a byte instance of the same overlap rule. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ResourcePlan

/-- Maximum of an earlier phase and a later one with retained owners. -/
def peak (earlier retained scratch : Nat) := max earlier (retained + scratch)

theorem covers {earlier retained scratch budget : Nat} :
    peak earlier retained scratch ≤ budget ↔
      earlier ≤ budget ∧ retained ≤ budget ∧ scratch ≤ budget - retained := by
  unfold peak
  omega

theorem two_phases {early keep later used first second budget : Nat}
    (ok : peak early keep later ≤ budget)
    (a : used ≤ early) (b : first ≤ keep) (c : second ≤ later) :
    used ≤ budget ∧ first + second ≤ budget := by
  unfold peak at ok
  omega

theorem missing_overlap (retained scratch : Nat) (hr : 0 < retained) (hs : 0 < scratch) :
    max retained scratch < peak retained retained scratch := by
  unfold peak
  omega

end RegexRel.SourceRelation.Checked.ResourcePlan

namespace RegexRel.SourceMatch.Resource.Deep

open RustResidualAlgebra (Reg)
open RustResidualFrontier (derive nullable)
open RustResidualMatch (brzozowski)
open RustAntimirovSearch (NormalForm nextForm)
open MatchRelD2Steps (Memo MemoKey compute)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD2MirDerivative (Control collect callKeys recursiveMemo recursiveMemoWithConstructs
  recursive_frame_normal normal_call_smaller recursive_resolution_with_constructs_exact)
open MatchRelD2MirDerivativeCaptured (captured)

/-- The constructor-order representation uses one word for every tag,
length or interval endpoint. Endpoint magnitude does not affect storage. -/
def words (r : Reg) := r.orderKey.length
def payload (xs : List Reg) := (xs.map words).sum

theorem payload_cons (r : Reg) (rs : List Reg) :
    payload (r :: rs) = words r + payload rs := by simp [payload]

theorem payload_append (a b : List Reg) :
    payload (a ++ b) = payload a + payload b := by simp [payload]

theorem payload_reverse (a : List Reg) : payload a.reverse = payload a := by
  simp [payload]

theorem ranges (rs : List Interval) : words (.atom rs) = 2 + 2 * rs.length := by
  unfold words
  rw [Reg.orderKey]
  induction rs with
  | nil => rfl
  | cons r tail ih => simp at ih ⊢; omega

theorem branch_words (rs : List Reg) :
    words (.concat rs) = 2 + payload rs ∧ words (.alt rs) = 2 + payload rs := by
  have sum : (rs.flatMap Reg.orderKey).length = payload rs := by
    induction rs with
    | nil => rfl
    | cons r tail ih => rw [List.flatMap_cons, List.length_append, ih, payload_cons]; rfl
  simp only [words, Reg.orderKey, List.length_cons, sum]
  omega

theorem member_words {r : Reg} {rs : List Reg} (h : r ∈ rs) : words r ≤ payload rs := by
  induction rs with
  | nil => contradiction
  | cons s ss ih =>
    rw [payload_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · omega
    · have := ih tail; omega

theorem sublist {a b : List Reg} (h : a.Sublist b) : payload a ≤ payload b := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [payload_cons]; omega
  | cons_cons _ _ ih => rw [payload_cons,payload_cons]; omega

theorem canonical (rs : List Reg) : payload (RustLinearForm.canonical rs) ≤ payload rs := by
  let filtered := rs.filter (fun r => decide (r ≠ Reg.null))
  have h := ((List.mergeSort_perm filtered.dedup Reg.ordered).map words).sum_eq
  exact h.le.trans (sublist ((List.dedup_sublist filtered).trans (List.filter_sublist)))

theorem flatten_alt (rs : List Reg) : payload (Reg.flattenAlt rs) ≤ payload rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    cases r <;> simp only [Reg.flattenAlt,payload_cons] <;>
      first | omega |
        (rw [payload_append,(branch_words _).2]; omega)

theorem canonical_alt (rs : List Reg) : payload (Reg.canonicalAlt rs) ≤ payload rs := by
  have h := ((List.mergeSort_perm (Reg.flattenAlt rs).dedup Reg.ordered).map words).sum_eq
  exact h.le.trans ((sublist (List.dedup_sublist _)).trans (flatten_alt rs))

theorem flatten_concat {rs out : List Reg} (ok : Reg.flattenConcat rs = some out) :
    payload out ≤ payload rs := by
  induction rs generalizing out with
  | nil => cases ok; exact le_rfl
  | cons r rs ih =>
    rw [payload_cons]
    cases r <;> simp only [Reg.flattenConcat] at ok
    · cases ok
    · have := ih ok; omega
    all_goals
      obtain ⟨tail,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      have := ih h
      first | (rw [payload_cons]; omega) | (rw [payload_append,(branch_words _).1]; omega)

theorem mk_alt (rs : List Reg) : words (Reg.mkAlt rs) ≤ 2 + payload rs := by
  have h := canonical_alt rs
  unfold Reg.mkAlt
  split
  · simp [words,Reg.orderKey]; omega
  · rename_i r eq
    rw [eq,payload_cons] at h
    omega
  · rename_i a b rest eq
    rw [eq] at h
    rw [(branch_words _).2]
    omega

theorem mk_concat (rs : List Reg) : words (Reg.mkConcat rs) ≤ 2 + payload rs := by
  unfold Reg.mkConcat
  split
  · simp [words,Reg.orderKey]; omega
  · simp [words,Reg.orderKey]; omega
  · rename_i r eq
    have bound := flatten_concat eq
    rw [payload_cons] at bound
    omega
  · rename_i a b rest eq
    have bound := flatten_concat eq
    rw [(branch_words _).1]
    omega

/-- Raw partial terms, normalized terms and both full comparison keys
may coexist. Borrowing either key can only lower this modeled charge. -/
theorem normalization (form : NormalForm) (c : Scalar) :
    let raw := form.val.flatMap (RustLinearForm.rawPartial c)
    let normalized := (nextForm c form).val
    payload normalized ≤ payload raw ∧
    ∀ a ∈ normalized, ∀ b ∈ normalized,
      payload raw + payload normalized + words a + words b ≤ 4 * payload raw := by
  dsimp only
  change payload (RustAntimirovSearch.lazyVector c form) ≤ _ ∧ _
  have h : payload (nextForm c form).val ≤ payload (form.val.flatMap (RustLinearForm.rawPartial c)) := by
    change payload (RustAntimirovSearch.lazyVector c form) ≤ _
    rw [RustAntimirovSearch.lazyVector_eq]
    exact canonical _
  refine ⟨h,fun a ha b hb => ?_⟩
  have ma := member_words ha
  have mb := member_words hb
  omega

/-- One scalar and hash word in addition to the key and result. Header,
table alignment, load factor and the allocator require separate policies. -/
def owned : Memo → Nat
  | [] => 0
  | e :: rest => 2 + words e.key.1 + words e.value + owned rest

def localCharge (c : Scalar) (key : Reg) := 2 + words key + words (derive c key)

def tree (c : Scalar) : Nat → Reg → Nat
  | 0, _ => 0
  | fuel+1, key => localCharge c key + ((callKeys key).map (tree c fuel)).sum

def charge (c : Scalar) (key : Reg) := tree c (regWeight key) key

private theorem collect_charge (calls : PrivateMemo brzozowski Memo) (weight : Reg → Nat)
    (keys : List Reg) (c : Scalar) (memo : Memo) (valid : calls.Valid memo)
    (bound : ∀ child ∈ keys, ∀ t, calls.Valid t →
      owned (calls.resolve t child c).2 ≤ owned t + weight child) :
    owned (collect calls c keys memo).2 ≤ owned memo + (keys.map weight).sum := by
  induction keys generalizing memo with
  | nil => exact le_refl _
  | cons head tail ih =>
    have first := bound head List.mem_cons_self memo valid
    have rest := ih _ (calls.exact memo head c valid).2
      (fun k h => bound k (List.mem_cons_of_mem _ h))
    simp only [collect,List.map_cons,List.sum_cons]
    omega

theorem miss_charge (calls : PrivateMemo brzozowski Memo) (weight : Reg → Nat)
    (key : Reg) (c : Scalar) (memo : Memo) (valid : calls.Valid memo)
    (bound : ∀ child ∈ callKeys key, ∀ t, calls.Valid t →
      owned (calls.resolve t child c).2 ≤ owned t + weight child) :
    owned (captured.computeMiss calls memo key c).2 ≤ owned memo + ((callKeys key).map weight).sum := by
  cases key with
  | null | eps | atom => exact le_refl _
  | star r => simpa [callKeys, Control.computeMiss] using bound r (by simp [callKeys]) memo valid
  | alt parts => exact collect_charge calls weight parts c memo valid bound
  | concat parts =>
    cases parts with
    | nil => exact le_refl _
    | cons head rest =>
      have first := bound head (by simp [callKeys]) memo valid
      by_cases h : nullable head = true
      · have tail := bound (Reg.mkConcat rest) (by simp [callKeys,h]) _
          (calls.exact memo head c valid).2
        simp only [Control.computeMiss,callKeys,h,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · simpa [Control.computeMiss,callKeys,h] using first

theorem recursive_bound (hash : MemoKey → UInt64) (key : Reg) (c : Scalar)
    (memo : Memo) (fuel : Nat) (normal : key.Normal) (valid : RustResidualCache.Valid hash compute memo)
    (enough : sizeOf key ≤ fuel) :
    owned ((recursiveMemo hash).resolve memo key c).2 ≤ owned memo + tree c fuel key := by
  induction fuel generalizing memo key with
  | zero => cases key <;> simp at enough
  | succ n ih =>
    have children := miss_charge (recursiveMemo hash) (tree c n) key c memo valid
      (fun child present t ht =>
        ih child t (normal_call_smaller normal present).1 ht
          (by have := (normal_call_smaller normal present).2; omega))
    have exactValue : (captured.computeMiss (recursiveMemo hash) memo key c).1 = derive c key :=
      (MatchRelD2MirDerivative.miss_exact (recursiveMemo hash) memo key c normal valid).1
    rw [recursive_frame_normal hash memo key c normal, tree]
    cases hit : RustResidualCache.lookup hash (key,c) memo with
    | none =>
      simp only [Control.run,hit,owned,exactValue,localCharge]
      omega
    | some value =>
      simp only [Control.run,hit,captured,ite_true]
      omega

theorem checked_memo (hash : MemoKey → UInt64) (key : Reg) (c : Scalar)
    (memo : Memo) (normal : key.Normal) (valid : RustResidualCache.Valid hash compute memo) :
    let out := (recursiveMemoWithConstructs hash).resolve memo key c
    owned out.2 ≤ owned memo + charge c key ∧
    out.2.length ≤ memo.length + regWeight key := by
  dsimp only
  constructor
  · rw [recursive_resolution_with_constructs_exact]
    exact recursive_bound hash key c memo _ normal valid (regWeight_exact key).symm.le
  · rw [regWeight_exact]
    exact MatchRelD1MirCallKeyBudget.checked_derivative_budget hash key normal c memo


open RustResidualMatch (Model State Good advance advances keyAt seed)
open MatchRelD2MemoWalk (advanceWith advance_with_exact)
open MatchRelD3MirAntimirov (Image Config Result walkImage attempt pollExpired attempt_projects)
open MatchSource (Samples)
open MatchRelD1MirCallKeyBudget (attempt_memo_charge done_memo_eq)
open MatchRelE2 (attempted)

/-- The charge can depend on the actual scalar, including the payload
of the result returned to the caller. It need only hold on valid memos. -/
def prefixCost (m : Model K) (cost : Scalar → K → Nat) (start : K) : List Scalar → Nat
  | [] => 0
  | c :: rest => cost c start + prefixCost m cost (m.step start c) rest

theorem walk_deep {K T : Type} [DecidableEq K] (m : Model K) (ops : PrivateMemo m T)
    (amount : T → Nat) (weight : Scalar → K → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (charge : ∀ memo key c, keyOK key → ops.Valid memo → amount (ops.resolve memo key c).2 ≤ amount memo + weight c key)
    (image : Image) (cfg : Config) (samples : Samples) (word : List Scalar)
    (s : State K) (memo : T) (polls : Nat) (current : K) (out : Result K T)
    (good : Good m s) (present : keyAt s s.current = some current)
    (normal : keyOK current) (valid : ops.Valid memo)
    (ran : walkImage m ops image cfg samples word s memo polls = .ok out) :
    amount out.memo ≤ amount memo + prefixCost m weight current word := by
  induction word generalizing s memo polls current with
  | nil =>
    rw [walkImage] at ran
    simp only [done_memo_eq m image s memo polls out ran,prefixCost,Nat.add_zero,le_refl]
  | cons c rest ih =>
    rw [walkImage] at ran
    simp only [prefixCost]
    by_cases expired : pollExpired image samples cfg.deadline polls = true
    · simp only [expired,ite_true,Except.ok.injEq] at ran
      subst out
      simp only
      omega
    · simp only [ite_eq_right expired] at ran
      by_cases fit : s.generated + image.increment ≤ cfg.wordMax
      · simp only [fit,ite_true] at ran
        let charged := {s with generated := s.generated + image.increment}
        have known : keyAt charged charged.current = some current := present
        have attempted := attempt_projects ops cfg.cap charged c memo current known
        have exactMove := advance_with_exact ops cfg.cap charged c memo valid
        cases moved : advanceWith ops cfg.cap charged c memo with
        | mk next updated =>
          have observed := attempted.trans (congrArg Except.ok moved)
          have transition : next = advance m cfg.cap charged c ∧ ops.Valid updated := by
            simpa only [moved] using exactMove
          have within := attempt_memo_charge ops amount (weight c) cfg charged current c memo known
            (charge memo current c normal valid) next updated observed
          change ((attempt ops cfg.cap charged c memo) >>= _) = .ok out at ran
          rw [observed] at ran
          simp only [Bind.bind,Except.bind] at ran
          cases next with
          | none =>
            simp only [Pure.pure,Except.pure,Except.ok.injEq] at ran
            subst out
            simp only
            omega
          | some target =>
            have ⟨targetGood,targetKnown,_,_⟩ := (advances m cfg.cap charged current c good known).2 target
              transition.1.symm
            simp only [targetKnown] at ran
            by_cases dead : (m.dead (m.step current c) == image.deadWhen) = true
            · simp only [dead,ite_true] at ran
              rw [done_memo_eq m image target updated (polls + 1) out ran]
              omega
            · simp only [ite_eq_right dead] at ran
              have restBound := ih target updated (polls + 1) (m.step current c) targetGood targetKnown
                (preserve current c normal) transition.2 ran
              omega
      · simp [fit] at ran

open Residual (Certificate Key Rule Tables Journal)
open MatchRelD1MirInit (Worker EdgeKey TwoResult twoSeed two_seed_projection live_seed_exact
  captured_initialize_rep edge_empty walk_two_preserves)
open RustPublicParsedMatch (sourceWord)
theorem certificate_payload {K J V : Type} [DecidableEq K] [DecidableEq J]
    {m : Model K} {ops : PrivateMemo m (Residual.Memo J V)}
    {worker : Worker} {inner : Key K} {outer : Key EdgeKey} {rule : Rule ops}
    {start : K} {input : String} {cfg : Config} {samples : Samples} {oldBound : Nat}
    {out : Residual.Result K (Residual.Memo J V)}
    (cert : Certificate worker inner outer rule start input cfg samples oldBound out)
    (amount : Residual.Memo J V → Nat) (empty : amount [] = 0)
    (weight : Scalar → K → Nat)
    (bound : ∀ memo key c, rule.good key → ops.Valid memo →
      amount (ops.resolve memo key c).2 ≤ amount memo + weight c key) :
    amount out.memo ≤ prefixCost m weight start (attempted m start (sourceWord input)) := by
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
  rw [← walk_attempted m ops worker.loopImage dead cfg samples start (sourceWord input)
    (seed start) [] 0 (RustResidualMatch.start_good m start) rfl cert.initial.valid] at projected
  simpa only [empty, Nat.zero_add, MatchRelD1MirInit.TwoResult.project,
    MatchRelD1MirInit.LiveResult.model] using
    walk_deep m ops amount weight rule.good rule.preserve bound worker.loopImage
      cfg samples (attempted m start (sourceWord input)) (seed start) [] 0 start (out.project edges).model (RustResidualMatch.start_good m start)
      rfl (cert.initial.keys start (by rw [Residual.seed_eq]; simp)) cert.initial.valid
      projected


/-- Memo payload for the scalar sequence up to and including the first
dead successor. Earlier resource stops may reduce the actual usage. -/
def inputCharge (start : Reg) (input : String) : Nat :=
  prefixCost brzozowski charge start (attempted brzozowski start (sourceWord input))

theorem derivative_payload (hash : MemoKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    ∃ out, Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      start input cfg samples (MatchRelD1MirCallKeyBudget.derivativeRouteCharge start input) out ∧
      (derivativeRows start input cfg.cap).Covers (Residual.tables out.live out.memo) ∧
      owned out.memo ≤ inputCharge start input := by
  obtain ⟨out,cert,rows⟩ := derivative_row_certificate hash start normal input cfg samples width
  refine ⟨out,cert,rows,certificate_payload cert owned rfl charge ?_⟩
  intro memo key c good valid
  exact (checked_memo hash key c memo good valid).1

theorem dead_cut (key : Reg) (c : Scalar) (rest : List Scalar)
    (dead : derive c key = .null) :
    prefixCost brzozowski charge key (attempted brzozowski key (c :: rest)) = charge c key := by
  have bad : brzozowski.dead (brzozowski.step key c) = true := by
    change decide (derive c key = Reg.null) = true
    exact decide_eq_true dead
  simp [attempted,bad,prefixCost]


namespace Partial

open RustAntimirovSearch (NormalReg Plan norm_concat_children)
open MatchRelD2MirDerivative (normalCheck normalCheck_iff)
open MatchRelD3MemoWalk (FormMemo TermKey computePlan)
open MatchRelD3MirPartial (RecursiveCalls normalizedSuffix concat_suffix_exact pinnedControl)
open MatchRelD3MirRawConstruct (computeRaw runRaw rawRecursiveCalls raw_recursive_frame_exact
  inspectedMemo inspectedModel)
open MatchRelD2MirRegLeaves (captured_nullable_exact)

mutual
  /-- Charge each occurrence before sharing, including the complete
  residual held by a leaf and the suffix stored under thenAll. -/
  def planWords : Plan → Nat
    | .empty => 1
    | .leaf r => 1 + words r.val
    | .union a b => 1 + planWords a + planWords b
    | .many ps => 2 + listWords ps
    | .thenAll p tail => 1 + planWords p + words tail.val
  termination_by p => sizeOf p
  decreasing_by all_goals simp_wf
                all_goals omega

  def listWords : List Plan → Nat
    | [] => 0
    | p :: ps => planWords p + listWords ps
  termination_by ps => sizeOf ps
  decreasing_by all_goals simp_wf
                omega
end

theorem records_le (p : Plan) : planRecords p ≤ planWords p := by
  induction p using Plan.rec (motive_2 := fun ps => planListRecords ps ≤ listWords ps) with
  | empty | leaf | union | many | thenAll | nil | cons =>
    simp only [planRecords,planWords,planListRecords,listWords]
    omega

/-- A memo row is charged for its deep key and every distinct
normalized term represented by its plan. Semantic validity fixes this
quantity even when extensionally equal plans share different DAGs.
The concrete plan allocation count is a separate measure. -/
def entryCost (c : Scalar) (r : Reg) : Nat :=
  2 + words r + payload (RustLinearForm.canonical (RustLinearForm.rawPartial c r))

noncomputable def footprint : FormMemo → Nat
  | [] => 0
  | e :: rest => 2 + words e.key.1.val + e.value.terms.sum words + footprint rest

def potential : FormMemo → Nat
  | [] => 0
  | e :: rest => entryCost e.key.2 e.key.1.val + potential rest

theorem term_sum (rs : List Reg) :
    (RustAntimirovSearch.termSet rs).sum words = payload (RustLinearForm.canonical rs) := by
  have same : RustAntimirovSearch.termSet rs = (RustLinearForm.canonical rs).toFinset := by
    ext r
    rw [RustAntimirovSearch.termSet_mem,List.mem_toFinset,RustLinearForm.mem_canonical]
    tauto
  rw [same,List.sum_toFinset _ (RustLinearForm.canonical_form _).1]
  rfl

theorem potential_exact {hash : TermKey → UInt64} {memo : FormMemo}
    (valid : MatchRelD3MirPartial.Valid hash memo) :
    footprint memo = potential memo := by
  induction memo with
  | nil => rfl
  | cons e rest ih =>
    rw [footprint,potential,entryCost,(valid e List.mem_cons_self).2,
      MatchRelD3MirPartial.meaning,term_sum,ih (fun x h => valid x (List.mem_cons_of_mem _ h))]

def treeCost (c : Scalar) : Nat → Reg → Nat
  | 0, _ => 0
  | fuel + 1, key => entryCost c key + ((callKeys key).map (treeCost c fuel)).sum

def formCost (c : Scalar) (form : NormalForm) : Nat :=
  (form.val.map (fun r => treeCost c (regWeight r) r)).sum

theorem collect_bound (calls : RecursiveCalls FormMemo) (cost : Reg → Nat) (keys : List Reg) (c : Scalar)
    (normal : ∀ key ∈ keys, key.Normal) (memo : FormMemo)
    (budget : ∀ child : NormalReg, child.val ∈ keys → ∀ table : FormMemo,
      potential (calls.call table child c).2 ≤ potential table + cost child.val) :
    potential (MatchRelD3MirPartial.collect calls c keys normal memo).2 ≤ potential memo + (keys.map cost).sum := by
  induction keys generalizing memo with
  | nil => exact le_rfl
  | cons head rest ih =>
    let key : NormalReg := ⟨head,normal head List.mem_cons_self⟩
    have first := budget key List.mem_cons_self memo
    have next := ih (fun child present => normal child (List.mem_cons_of_mem _ present))
      (calls.call memo key c).2 (fun child present => budget child (List.mem_cons_of_mem _ present))
    simp only [MatchRelD3MirPartial.collect,List.map_cons,List.sum_cons]
    change potential (MatchRelD3MirPartial.collect calls c rest _ (calls.call memo key c).2).2 ≤ _
    change potential (calls.call memo key c).2 ≤ potential memo + cost head at first
    omega

theorem partial_miss (control : MatchRelD3MirPartial.Control) (calls : RecursiveCalls FormMemo) (cost : Reg → Nat)
    (key : NormalReg) (c : Scalar) (memo : FormMemo)
    (budget : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table : FormMemo,
      potential (calls.call table child c).2 ≤ potential table + cost child.val) :
    potential (computeRaw control calls memo key c).2 ≤ potential memo + ((callKeys key.val).map cost).sum := by
  obtain ⟨key,normal⟩ := key
  cases key with
  | null | eps | atom => exact le_rfl
  | star inner =>
    simpa [computeRaw,callKeys] using
      budget ⟨inner,RustAntimirovSearch.norm_star_body _ normal⟩ (by simp [callKeys]) memo
  | alt parts => exact collect_bound calls cost parts c _ memo budget
  | concat parts =>
    cases parts with
    | nil => exact le_rfl
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let firstKey : NormalReg := ⟨head,children head List.mem_cons_self⟩
      let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
      have tailKey : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      have first := budget firstKey (by simp [callKeys,firstKey]) memo
      change potential (calls.call memo firstKey c).2 ≤ potential memo + cost head at first
      by_cases branch : nullable head = true
      · have next := budget tail (by simp [callKeys,branch,tailKey]) (calls.call memo firstKey c).2
        rw [tailKey] at next
        simp only [computeRaw,captured_nullable_exact,callKeys,branch,ite_true,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        change potential (calls.call (calls.call memo firstKey c).2 tail c).2 ≤ _
        omega
      · have inactive := Bool.eq_false_iff.mpr branch
        simpa only [computeRaw,captured_nullable_exact,callKeys,inactive,Bool.false_eq_true,ite_false,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using first


theorem term_bound (hash : TermKey → UInt64) (key : NormalReg) (c : Scalar) (memo : FormMemo)
    (fuel : Nat) (enough : sizeOf key.val ≤ fuel) :
    potential ((rawRecursiveCalls hash).call memo key c).2 ≤
      potential memo + treeCost c fuel key.val := by
  induction fuel generalizing key memo with
  | zero => obtain ⟨r,_⟩ := key; change sizeOf r ≤ 0 at enough; cases r <;> simp at enough
  | succ n ih =>
    rw [raw_recursive_frame_exact]
    cases hit : RustResidualCache.lookup hash (key,c) memo with
    | some found => simp [runRaw,hit]
    | none =>
      have computed := partial_miss pinnedControl (rawRecursiveCalls hash) (treeCost c n) key c memo
        (fun child present table =>
          ih child table (by have := (normal_call_smaller key.property present).2; omega))
      simp only [runRaw,hit,potential,treeCost]
      omega

theorem form_bound (hash : TermKey → UInt64) (form : NormalForm) (c : Scalar) (memo : FormMemo) :
    potential ((inspectedMemo hash).resolve memo form c).2 ≤ potential memo + formCost c form := by
  exact collect_bound (rawRecursiveCalls hash) (fun r => treeCost c (regWeight r) r) form.val c
    form.property memo (fun child _ table =>
      term_bound hash child c table _ (regWeight_exact child.val).symm.le)

def inputCost (form : NormalForm) (input : String) : Nat :=
  prefixCost inspectedModel formCost form (attempted inspectedModel form (sourceWord input))

theorem partial_payload (hash : TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    let form := MatchRelD1MirInit.antimirovInitial start normal
    ∃ out, Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      form input cfg samples (MatchRelD1MirCallKeyBudget.partialRouteCharge form input) out ∧
      (partialRows form input cfg.cap).Covers (Residual.tables out.live out.memo) ∧
      footprint out.memo ≤ inputCost form input := by
  obtain ⟨out,cert,rows⟩ := partial_row_certificate hash start normal input cfg samples width
  refine ⟨out,cert,rows,?_⟩
  rw [potential_exact (hash := hash) cert.last.valid]
  exact certificate_payload cert potential rfl formCost (fun memo key c _ _ => form_bound hash key c memo)

end Partial
end RegexRel.SourceMatch.Resource.Deep
