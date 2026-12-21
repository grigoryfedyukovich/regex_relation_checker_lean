module

public import RegexRel.SourceMatch.Resource.RouteStorage
public import RegexRel.SourceRelation.Checked.NativeTarget

/-! Project the two residual workers' checked writes onto a concrete
allocation model. The state vector starts with the exact singleton
allocation made by `vec![start]`. The ID map starts with one insertion
and the other maps start empty. After initialization the state vector
grows by push and each map grows by insertion of fresh keys. The
projection uses the append-only bucket growth law and charges old and new
arrays together only at the site that is growing. The write journal
carries a miss at every map insertion, including a private memo
insertion after its recursive calls. The DAG visitor sets attempt
insertion directly and require a separate request history.

This is a model of the selected collection operations. The layout
constants price the selected target, with one control byte per bucket,
a 16-byte control group and up to 15 bytes of padding. The growth law,
allocator behavior, and representation costs of cloned values are
distinct from the checked first-party writes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualLifetime

open SourceRelation.Checked.NativeTarget (History Buckets capacity bucketLimit grow grow_bounds after
  all_steps usable Sample)
open MatchRelD1MirInit (Worker EdgeKey)
open MatchRelD1MirResidualLayouts (outerStride stateStride idStride memoStride)
open RustResidualMatch (Model)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config)
open MatchSource (Samples)
open Residual (Key Tables Write Journal Certificate Rule)
open ResidentScratch (Budget duplicate liveWords)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)

inductive Site where
  | state
  | id
  | transition
  | memo
  deriving DecidableEq, Repr

def Site.stride (s : Site) (w : Worker) : Nat :=
  match s with
  | .state => stateStride w
  | .id => idStride w
  | .transition => outerStride
  | .memo => memoStride w

def Site.water (s : Site) (r : Rows) : Nat :=
  match s with
  | .state | .id => r.states
  | .transition => r.transitions
  | .memo => r.memo

def Site.rows (s : Site) (t : Tables K J V) : Nat :=
  match s with
  | .state => t.states.length
  | .id => t.ids.size
  | .transition => t.transitions.size
  | .memo => t.memo.length

/-- Singleton construction and later pushes have different reserve rules. -/
def stateSlots : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => grow (stateSlots (n+1)) (n+2) 4

theorem state_history (rows : Nat) : History rows (stateSlots rows) := by
  induction rows with
  | zero => exact .exact 0 (Nat.zero_le _)
  | succ n previous =>
    cases n with
    | zero => exact .exact 1 (Nat.le_refl _)
    | succ n =>
      exact .reserve (previous.lift (Nat.le_succ _)) (n+2) 4 (Nat.le_refl _) (by decide)

theorem state_occupied (rows : Nat) : rows ≤ stateSlots rows := by
  match rows with
  | 0 | 1 => exact Nat.le_refl _
  | n+2 =>
    have previous : History (n+2) (stateSlots (n+1)) :=
      (state_history (n+1)).lift (Nat.le_succ _)
    exact (grow_bounds previous.fits (Nat.le_refl (n+2)) (show 4 ≤ 8 by decide)).2.1

def bucketSlots (rows : Nat) := (after rows).buckets

theorem bucket_history (rows : Nat) : Buckets rows (bucketSlots rows) := by
  obtain ⟨eq,_,_,_,prior,_⟩ := all_steps rows
  unfold bucketSlots
  simpa only [eq] using prior

theorem bucket_occupied (rows : Nat) : rows ≤ usable (bucketSlots rows) := by
  induction rows with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let k := bucketSlots n
    have water := (all_steps n).1
    change n ≤ usable k at ih
    have previous := (bucket_history n).shape
    simp only [bucketSlots,after,Sample.step,water]
    change n+1 ≤ usable (if usable k < n+1 then SourceRelation.Checked.NativeTarget.insert k else k)
    split
    · rcases previous with empty | full
      · change k = 0 at empty
        simp [empty,SourceRelation.Checked.NativeTarget.insert,usable] at ih ⊢
        omega
      · change 4 ≤ k at full
        have enough : n ≤ k := Nat.le_trans ih (Nat.sub_le ..)
        unfold SourceRelation.Checked.NativeTarget.insert
        rw [ite_eq_right (by omega : k ≠ 0)]
        unfold usable
        omega
    · omega

def Site.slots (s : Site) (r : Nat) :=
  match s with
  | .state => stateSlots r
  | _ => bucketSlots r

def Site.slotLimit (s : Site) (r : Nat) :=
  match s with
  | .state => capacity r
  | _ => bucketLimit r

theorem Site.slots_bound (s : Site) {rows water : Nat} (h : rows ≤ water) :
    s.slots rows ≤ s.slotLimit water := by
  cases s with
  | state => exact ((state_history rows).lift h).fits
  | id | transition | memo => exact ((bucket_history rows).lift h).fits

/-- The empty table owns no backing array. The fixed term prices the
16-byte control group and at most 15 bytes of alignment padding. -/
def tableBytes (stride buckets : Nat) :=
  if buckets = 0 then 0 else (stride+1)*buckets + 31

theorem table_bytes_mono (stride : Nat) {left right : Nat} (le : left ≤ right) :
    tableBytes stride left ≤ tableBytes stride right := by
  unfold tableBytes
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _

def Site.bytes (s : Site) (w : Worker) (slots : Nat) :=
  match s with
  | .state => s.stride w * slots
  | _ => tableBytes (s.stride w) slots

theorem Site.bytes_mono (s : Site) (w : Worker) {a b : Nat} (h : a ≤ b) :
    s.bytes w a ≤ s.bytes w b := by
  cases s with
  | state => exact Nat.mul_le_mul_left _ h
  | id | transition | memo => exact table_bytes_mono _ h

theorem Site.bytes_zero (s : Site) (w : Worker) : s.bytes w 0 = 0 := by
  cases s <;> simp [Site.bytes,tableBytes]

def Site.allocated (s : Site) (w : Worker) (t : Tables K J V) :=
  s.bytes w (s.slots (s.rows t))

def Site.allowance (s : Site) (w : Worker) (r : Rows) :=
  s.bytes w (s.slotLimit (s.water r))

def Site.prior (s : Site) (w : Worker) (a b : Tables K J V) : Nat :=
  if s.slots (s.rows a) = s.slots (s.rows b) then 0 else s.allocated w a

def total (f : Site → Nat) := f .state + f .id + f .transition + f .memo

def resident (w : Worker) (t : Tables K J V) := total (fun s => s.allocated w t)

def relocation (w : Worker) (a b : Tables K J V) :=
  resident w b + total (fun s => s.prior w a b)

def extra (w : Worker) (r : Rows) :=
  max (max (Site.state.allowance w r) (Site.id.allowance w r))
    (max (Site.transition.allowance w r) (Site.memo.allowance w r))

def ceiling (w : Worker) (r : Rows) :=
  total (fun s => s.allowance w r) + extra w r

theorem seed_allocated (w : Worker) (inner : Key K) (start : K) :
    resident w (Residual.tables (Residual.seed w inner start) ([] : Residual.Memo J V)) =
      stateStride w + Site.id.bytes w 4 := by
  rw [Residual.seed_eq]
  simp only [resident,total,Site.allocated,Site.rows,Residual.tables,Key.size_put,
    Array.size_empty,List.length_cons,List.length_nil,Nat.zero_add]
  change stateStride w * 1 + Site.id.bytes w 4 + Site.transition.bytes w 0 +
    Site.memo.bytes w 0 = _
  simp only [Site.bytes_zero,Nat.mul_one,Nat.add_zero]

variable {K J V : Type}

theorem Site.rows_bound (s : Site) {r : Rows} {t : Tables K J V}
    (h : r.Covers t) : s.rows t ≤ s.water r := by
  cases s
  · exact h.state
  · exact h.ids
  · exact h.edge
  · exact h.privateMemo

theorem Site.allocated_bound (s : Site) (w : Worker) {r : Rows} {t : Tables K J V}
    (h : r.Covers t) : s.allocated w t ≤ s.allowance w r :=
  s.bytes_mono w (s.slots_bound (s.rows_bound h))

theorem total_mono {a b : Site → Nat} (h : ∀ s, a s ≤ b s) : total a ≤ total b :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

theorem resident_bound (w : Worker) {r : Rows} {t : Tables K J V}
    (h : r.Covers t) : resident w t ≤ total (fun s => s.allowance w r) :=
  total_mono (fun s => s.allocated_bound w h)

theorem allowance_extra (s : Site) (w : Worker) (r : Rows) : s.allowance w r ≤ extra w r := by
  unfold extra
  cases s
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

variable [DecidableEq J] {inner : Key K} {outer : Key EdgeKey}
  {hash : J → UInt64} {cap : Nat} {a b stop : Tables K J V}

/-- Each certified write adds one row at a single site. In particular the
state vector and ID table have separate write and relocation points. -/
theorem write_site (write : Write inner outer hash cap a b) :
    ∃ site : Site, site.rows b = site.rows a + 1 ∧
      ∀ other, other ≠ site → other.rows a = other.rows b := by
  cases write with
  | cache =>
    refine ⟨.memo,rfl,?_⟩
    intro other h
    cases other <;> first | rfl | contradiction
  | push =>
    refine ⟨.state,by simp [Site.rows],?_⟩
    intro other h
    cases other <;> first | rfl | contradiction
  | bind =>
    refine ⟨.id,by simp only [Site.rows,Key.size_put],?_⟩
    intro other h
    cases other <;> first | rfl | contradiction
  | publish =>
    refine ⟨.transition,by simp only [Site.rows,Key.size_put],?_⟩
    intro other h
    cases other <;> first | rfl | contradiction

omit [DecidableEq J] in
private theorem single_prior (w : Worker) (site : Site)
    (unchanged : ∀ s, s ≠ site → s.rows a = s.rows b) :
    total (fun s => s.prior w a b) = site.prior w a b := by
  have projected : (fun s => s.prior w a b) = fun s =>
      if s = site then site.prior w a b else 0 := by
    funext s
    split
    · next h => subst s; rfl
    · next h => simp [Site.prior,unchanged s h]
  rw [projected]
  cases site <;> simp [total]

/-- The projection includes the prior allocation only if the chosen
site's capacity changes. A write in unused capacity contributes no
additional backing array. -/
theorem relocation_site (w : Worker) (write : Write inner outer hash cap a b) :
    ∃ site : Site, site.rows b = site.rows a + 1 ∧
      relocation w a b = resident w b + site.prior w a b := by
  obtain ⟨site,grows,unchanged⟩ := write_site write
  exact ⟨site,grows,congrArg (resident w b + ·) (single_prior w site unchanged)⟩

theorem relocation_bound (w : Worker) {r : Rows} (write : Write inner outer hash cap a b)
    (old : r.Covers a) (new : r.Covers b) : relocation w a b ≤ ceiling w r := by
  obtain ⟨site,_,priced⟩ := relocation_site w write
  rw [priced]
  apply Nat.add_le_add (resident_bound w new)
  unfold Site.prior
  split
  · exact Nat.zero_le _
  · exact (site.allocated_bound w old).trans (allowance_extra site w r)

def payload (w : Worker) (budget : Budget) (rate : Nat) (copyIDs copyMove : Bool) :=
  ceiling w budget.rows + rate *
    (duplicate copyMove (duplicate copyIDs (budget.rows.states * budget.key) + budget.memo) +
      budget.scratch)

variable [DecidableEq K] {m : Model K} {ops : PrivateMemo m (Residual.Memo J V)}
  {worker : Worker} {rule : Rule ops} {start : K} {input : String} {cfg : Config}
  {samples : Samples} {limit : Nat} {out : Residual.Result K (Residual.Memo J V)}

private theorem deep_at {measure : K → Nat} {amount : Residual.Memo J V → Nat}
    {budget : Budget}
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (tail : Journal inner outer rule.hash cfg.cap a (Residual.tables out.live out.memo))
    (rows : budget.rows.Covers a)
    (keys : keyMaximum m measure start (sourceWord input) ≤ budget.key)
    (memo : amount out.memo ≤ budget.memo)
    (mono : ∀ {x y}, x.Sublist y → amount x ≤ amount y)
    (copyIDs copyMove : Bool) {scratch : Nat} (small : scratch ≤ budget.scratch) :
    duplicate copyMove (liveWords copyIDs measure amount a) + scratch ≤
    duplicate copyMove (duplicate copyIDs (budget.rows.states * budget.key) + budget.memo) +
      budget.scratch := by
  obtain ⟨state,ids,sub⟩ := ResidentScratch.writes_keep tail
  obtain ⟨allStates,allIDs⟩ := ResidentScratch.resident_keys cert measure
  have states := ResidentScratch.list_budget measure a.states budget.key budget.rows.states
    (fun key member => (allStates key (state.subset member)).trans keys) rows.state
  have names := ResidentScratch.list_budget (fun e => measure e.key) a.ids.toList budget.key budget.rows.states
    (fun e member => (allIDs e (ids.subset member)).trans keys) (by simpa using rows.ids)
  apply Nat.add_le_add _ small
  apply ResidentScratch.duplicate_mono
  apply Nat.add_le_add _ ((mono sub).trans memo)
  unfold duplicate
  split <;> omega

omit [DecidableEq K] in
theorem write_at (journal : Journal inner outer hash cap a stop) (n : Nat)
    (lo : a.count < n) (hi : n ≤ stop.count) :
    ∃ pre post, Journal inner outer hash cap a pre ∧ Write inner outer hash cap pre post ∧
      post.count = n ∧ Journal inner outer hash cap post stop := by
  induction journal with
  | nil => omega
  | @add pre post first write ih =>
    by_cases h : post.count = n
    · exact ⟨pre,post,first,write,h,.nil⟩
    · have small : n ≤ pre.count := by have := write.count; omega
      obtain ⟨before,after,beginning,step,eq,tail⟩ := ih small
      exact ⟨before,after,beginning,step,eq,tail.add write⟩

/-- The actual ordered write journal fixes the allocation projections.
A cut can be taken between a new state's vector push and its ID binding,
or during one of the recursive private memo insertions. -/
structure Covered (worker : Worker) (inner : Key K) (outer : Key EdgeKey) (hash : J → UInt64)
    (cap : Nat) (first last : Tables K J V) (measure : K → Nat)
    (amount : Residual.Memo J V → Nat) (budget : Budget) : Prop where
  journal : Journal inner outer hash cap first last
  atCount : ∀ n, first.count ≤ n → n ≤ last.count →
    ∃ cut, Journal inner outer hash cap first cut ∧ cut.count = n ∧
      Journal inner outer hash cap cut last
  atWrite : ∀ n, first.count < n → n ≤ last.count →
    ∃ before after, Journal inner outer hash cap first before ∧
      Write inner outer hash cap before after ∧ after.count = n ∧
      Journal inner outer hash cap after last
  stable : ∀ cut, Journal inner outer hash cap cut last →
    ∀ rate copyIDs copyMove scratch, scratch ≤ budget.scratch →
      resident worker cut + rate *
        (duplicate copyMove (liveWords copyIDs measure amount cut) + scratch) ≤
        payload worker budget rate copyIDs copyMove
  moving : ∀ before after, Write inner outer hash cap before after →
    Journal inner outer hash cap after last →
    ∀ rate copyIDs copyMove scratch, scratch ≤ budget.scratch →
      relocation worker before after + rate *
        (duplicate copyMove (liveWords copyIDs measure amount after) + scratch) ≤
        payload worker budget rate copyIDs copyMove

theorem allocations {letter : J → Scalar} {measure : K → Nat}
    {amount : Residual.Memo J V → Nat} {budget : Budget}
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (writes : Residual.Writes rule letter)
    (rows : budget.rows.Covers (Residual.tables out.live out.memo))
    (keys : keyMaximum m measure start (sourceWord input) ≤ budget.key)
    (memo : amount out.memo ≤ budget.memo)
    (mono : ∀ {x y}, x.Sublist y → amount x ≤ amount y) :
    Covered worker inner outer rule.hash cfg.cap
      (Residual.tables (Residual.seed worker inner start) [])
      (Residual.tables out.live out.memo) measure amount budget := by
  have journal := cert.history.journal cert.initial writes
  refine ⟨journal,fun n lo hi => journal.at_count n lo hi,write_at journal,?_,?_⟩
  · intro cut tail rate copyIDs copyMove scratch h
    have current := rows.before tail
    exact Nat.add_le_add ((resident_bound worker current).trans (Nat.le_add_right ..))
      (Nat.mul_le_mul_left rate (deep_at cert tail current keys memo mono copyIDs copyMove h))
  · intro before after step tail rate copyIDs copyMove scratch h
    have new := rows.before tail
    have old := new.before (Journal.add .nil step)
    exact Nat.add_le_add (relocation_bound worker step old new)
      (Nat.mul_le_mul_left rate (deep_at cert tail new keys memo mono copyIDs copyMove h))

open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)
open RustPublicParsedMatch (sourceWord)
open ResidentScratch (derivative antimirov size copied)

theorem derivative_allocations {hash : MemoKey → UInt64} {r : Reg}
    {result : Residual.Result Reg MatchRelD2Steps.Memo}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (rows : (derivativeRows r input cfg.cap).Covers (Residual.tables result.live result.memo)) :
    Covered .brzozowski Residual.reg Residual.edge hash cfg.cap
      (Residual.tables (Residual.seed .brzozowski Residual.reg r) [])
      (Residual.tables result.live result.memo) Deep.words Deep.owned (derivative r input cfg.cap) :=
  allocations cert (Residual.derivative_writes hash) rows le_rfl
    (Deep.certificate_payload cert Deep.owned rfl Deep.charge
      (fun a k c h v => (Deep.checked_memo hash k c a h v).1)) ResidentScratch.owned_mono

theorem partial_allocations {hash : TermKey → UInt64} {f : NormalForm}
    {result : Residual.Result NormalForm MatchRelD3MemoWalk.FormMemo}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (rows : (partialRows f input cfg.cap).Covers (Residual.tables result.live result.memo)) :
    Covered .antimirov Residual.form Residual.edge hash cfg.cap
      (Residual.tables (Residual.seed .antimirov Residual.form f) [])
      (Residual.tables result.live result.memo) size copied (antimirov f input cfg.cap) := by
  have small : Deep.Partial.potential result.memo ≤ Deep.Partial.inputCost f input :=
    Deep.certificate_payload cert Deep.Partial.potential rfl Deep.Partial.formCost
      (fun a k c _ _ => Deep.Partial.form_bound hash k c a)
  exact allocations cert (Residual.form_writes hash) rows le_rfl
    ((ResidentScratch.plan_charge _ _ (ResidentScratch.certificate_shaped cert) small).trans
      (Nat.mul_le_mul_left _ small)) ResidentScratch.copied_mono

theorem derivative_worker (hash : MemoKey → UInt64) (r : Reg) (normal : r.Normal)
    (s : String) (cfg : Config) (samples : Samples) (width : (sourceWord s).length ≤ cfg.wordMax) :
    ∃ result, Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r s cfg samples (derivativeRouteCharge r s) result ∧
      Covered .brzozowski Residual.reg Residual.edge hash cfg.cap
        (Residual.tables (Residual.seed .brzozowski Residual.reg r) [])
        (Residual.tables result.live result.memo) Deep.words Deep.owned (derivative r s cfg.cap) := by
  obtain ⟨result,cert,rows⟩ := derivative_row_certificate hash r normal s cfg samples width
  exact ⟨result,cert,derivative_allocations cert rows⟩

theorem partial_worker (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal)
    (s : String) (cfg : Config) (samples : Samples) (width : (sourceWord s).length ≤ cfg.wordMax) :
    let f := antimirovInitial r normal
    ∃ result, Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f s cfg samples (partialRouteCharge f s) result ∧
      Covered .antimirov Residual.form Residual.edge hash cfg.cap
        (Residual.tables (Residual.seed .antimirov Residual.form f) [])
        (Residual.tables result.live result.memo) size copied (antimirov f s cfg.cap) := by
  obtain ⟨result,cert,rows⟩ := partial_row_certificate hash r normal s cfg samples width
  exact ⟨result,cert,partial_allocations cert rows⟩

/-- Price one concrete derivative constructor call at a legal table cut.
The scratch charge uses the resolved key including a private memo hit. -/
theorem derivative_call {hash : MemoKey → UInt64} {r k : Reg}
    {result : Residual.Result Reg MatchRelD2Steps.Memo} {cut : Tables Reg MemoKey Reg}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (rows : (derivativeRows r input cfg.cap).Covers (Residual.tables result.live result.memo))
    (tail : Journal Residual.reg Residual.edge hash cfg.cap cut (Residual.tables result.live result.memo))
    (present : k ∈ cut.states) (c : Scalar) (rate : Nat) (copyIDs copyMove : Bool) :
    resident .brzozowski cut + rate *
      (duplicate copyMove (liveWords copyIDs Deep.words Deep.owned cut) +
        ResidentScratch.executedDerivative hash cut.memo k c)
      ≤ payload .brzozowski (derivative r input cfg.cap) rate copyIDs copyMove := by
  have active := (ResidentScratch.derivative_resolve cert tail present c).1
  exact (derivative_allocations cert rows).stable cut tail _ _ _ _
    (ResidentScratch.derivative_stack (ResidentScratch.state_reachable cert tail present) active)

/-- Price a partial resolver's actual grouped plan and output at a legal
table cut. This covers the top-level retained plan, raw children and the
returned form. Active recursive frames and visitor sets use separate charges. -/
theorem partial_call {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar}
    {result : Residual.Result NormalForm MatchRelD3MemoWalk.FormMemo}
    {cut : Tables NormalForm TermKey RustAntimirovSearch.Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (rows : (partialRows f input cfg.cap).Covers (Residual.tables result.live result.memo))
    (tail : Journal Residual.form Residual.edge hash cfg.cap cut (Residual.tables result.live result.memo))
    (present : g ∈ cut.states) (made : c ∈ (sourceWord input).take result.live.generated)
    (rate : Nat) (copyIDs copyMove : Bool) :
    let plan := ResidentScratch.grouped hash c g cut.memo
    let pair := (MatchRelD3MirRawConstruct.inspectedMemo hash).resolve cut.memo g c
    resident .antimirov cut + rate *
      (duplicate copyMove (liveWords copyIDs size copied cut) +
        (Deep.Partial.planWords plan + ResidentScratch.built plan +
          Deep.Partial.listWords (MatchRelD3MirPartial.collect
            (MatchRelD3MirRawConstruct.rawRecursiveCalls hash) c g.val g.property cut.memo).1 +
          (3 * ResidentScratch.raw g c + Deep.payload pair.1.val)))
      ≤ payload .antimirov (antimirov f input cfg.cap) rate copyIDs copyMove := by
  simpa only [Nat.zero_add] using
    (partial_allocations cert rows).stable cut tail rate copyIDs copyMove _
      (ResidentScratch.partial_resolve (n := 0) cert tail present made (.inl rfl)).2.2.2

def accepts (w : Worker) (budget : Budget) (rate : Nat) (copyIDs copyMove : Bool) (available : Nat) :=
  decide (payload w budget rate copyIDs copyMove ≤ available ∧
    payload w budget rate copyIDs copyMove < 2^63)

theorem accepts_iff (w : Worker) (budget : Budget) (rate : Nat) (copyIDs copyMove : Bool)
    (available : Nat) :
    accepts w budget rate copyIDs copyMove available = true ↔
      payload w budget rate copyIDs copyMove ≤ available ∧
      payload w budget rate copyIDs copyMove < 2^63 := by
  simp [accepts]

omit [DecidableEq K] in
/-- Once the input-derived preflight passes, every write index of the
certified run admits a modeled old/new allocation snapshot in bounds. -/
theorem checked_event {first last : Tables K J V} {measure : K → Nat}
    {amount : Residual.Memo J V → Nat} {budget : Budget}
    (account : Covered worker inner outer hash cap first last measure amount budget)
    (n : Nat) (lo : first.count < n) (hi : n ≤ last.count)
    (rate : Nat) (copyIDs copyMove : Bool) (available : Nat)
    (check : accepts worker budget rate copyIDs copyMove available = true)
    (scratch : Nat) (space : scratch ≤ budget.scratch) :
    ∃ before after, Journal inner outer hash cap first before ∧
      Write inner outer hash cap before after ∧ after.count = n ∧
      Journal inner outer hash cap after last ∧
      let demand := relocation worker before after + rate *
        (duplicate copyMove (liveWords copyIDs measure amount after) + scratch)
      demand ≤ available ∧ demand < 2^63 := by
  obtain ⟨before,after,init,step,count,suffix⟩ := account.atWrite n lo hi
  have bound := account.moving before after step suffix rate copyIDs copyMove scratch space
  obtain ⟨room,signed⟩ := (accepts_iff ..).mp check
  exact ⟨before,after,init,step,count,suffix,bound.trans room,bound.trans_lt signed⟩

open MatchOrient (mode orient send)
open MatchRelG3Domain (Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchConfig (Job)
open Public (Time)
open RegexConfig (Selection)

variable {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
  {j : Job} {r : Receipt} {t : Time} {native : NativeConfig} {sel : Selection}

theorem routed_derivative (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .derivative) :
    let direction := mode sel.orientation
    let s := send direction j.subject
    let e := orient direction r.analysis.tree.expr
    let key := Reg.fromExpr e
    let q := native.request j.pattern j.subject
    let config := Anti.config q
    ∃ result, Certificate .brzozowski Residual.reg Residual.edge
      (Residual.derivativeRule Builtin.hashes.derivative) key s config t.worker
      (derivativeRouteCharge key s) result ∧
      Covered .brzozowski Residual.reg Residual.edge Builtin.hashes.derivative config.cap
        (Residual.tables (Residual.seed .brzozowski Residual.reg key) [])
        (Residual.tables result.live result.memo) Deep.words Deep.owned
        (derivative key s config.cap) ∧
      MatchOrient.receive direction (Brzo.answer t.worker e s q) = r.analysis.raw := by
  obtain ⟨result,cert,rows,answer⟩ := routed_derivative_rows detail domain selected
  exact ⟨result,cert,derivative_allocations cert rows,answer⟩

theorem routed_partial (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .antimirov) :
    let direction := mode sel.orientation
    let s := send direction j.subject
    let e := orient direction r.analysis.tree.expr
    let f := antimirovInitial (Reg.fromExpr e) (Reg.fromExpr_normal e)
    let q := native.request j.pattern j.subject
    let config := Anti.config q
    ∃ result, Certificate .antimirov Residual.form Residual.edge
      (Residual.formRule Builtin.hashes.partials) f s config t.worker
      (partialRouteCharge f s) result ∧
      Covered .antimirov Residual.form Residual.edge Builtin.hashes.partials config.cap
        (Residual.tables (Residual.seed .antimirov Residual.form f) [])
        (Residual.tables result.live result.memo) size copied (antimirov f s config.cap) ∧
      MatchOrient.receive direction (Anti.raw t.worker e s q) = r.analysis.raw := by
  obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain selected
  exact ⟨result,cert,partial_allocations cert rows,answer⟩

/-! The three DAG visitor sets always call insertion at a visited
edge or surviving leaf. A duplicate may trigger a reservation at
usable capacity. The trace therefore counts attempts, including
duplicates, before it uses the logical Finset insertion result. -/
namespace DagVisitor

open MatchRelD3MirDag (Address State Image tag empty entered execute capturedWalk)
open RustPartialDag (Dag)
open RouteStorage (weight count visitPlan)
open Deep.Partial (planWords)
open MatchRelD1MirResidualLayouts (usizeStride tailedStride regStride)

structure Buffers where
  epsilon : Nat
  tailed : Nat
  survivors : Nat

def zero : Buffers := ⟨0,0,0⟩

def reserve (used buckets : Nat) :=
  if usable buckets < used+1 then SourceRelation.Checked.NativeTarget.insert buckets else buckets

/-- Price one address, an address and a Reg handle, and one Reg handle
at the three independently allocated visitor tables. -/
def allocated (b : Buffers) :=
  tableBytes usizeStride b.epsilon + tableBytes tailedStride b.tailed + tableBytes regStride b.survivors

def ceiling (water : Nat) :=
  allocated ⟨bucketLimit water,bucketLimit water,bucketLimit water⟩

def Buffers.epsilonReserve (b : Buffers) (s : State) :=
  {b with epsilon := reserve s.epsilon.card b.epsilon}

def Buffers.tailedReserve (b : Buffers) (s : State) :=
  {b with tailed := reserve s.tailed.card b.tailed}

def Buffers.survivorReserve (b : Buffers) (s : State) :=
  {b with survivors := reserve s.seen.card b.survivors}

def retired (stride old next : Nat) :=
  if old = next then 0 else tableBytes stride old

/-- Each leaf below represents one actual call to insertion. A capacity
change can hold the old and new arrays for that site simultaneously.
Sequential subcalls share the allocation allowance. -/
inductive Walk : State → Buffers → State → Buffers → Nat → Nat → Prop where
  | nil (s b) : Walk s b s b 0 (allocated b)
  | epsilon (s b) (key : Address) :
      Walk s b {s with epsilon := insert key s.epsilon} (b.epsilonReserve s) 1
        (allocated (b.epsilonReserve s) + retired usizeStride b.epsilon (b.epsilonReserve s).epsilon)
  | tailed (s b) (key : Address × Reg) :
      Walk s b {s with tailed := insert key s.tailed} (b.tailedReserve s) 1
        (allocated (b.tailedReserve s) + retired tailedStride b.tailed (b.tailedReserve s).tailed)
  | survivor (s b) (key : Reg) :
      Walk s b {s with seen := insert key s.seen} (b.survivorReserve s) 1
        (allocated (b.survivorReserve s) + retired regStride b.survivors (b.survivorReserve s).survivors)
  | thenDo {s t u old mid new n k p q} (first : Walk s old t mid n p)
      (later : Walk t mid u new k q) : Walk s old u new (n+k) (max p q)

def Replays (s : State) (b : Buffers) (t : State) (limit : Nat) : Prop :=
  ∃ new n peak, Walk s b t new n peak ∧ n ≤ limit

theorem Replays.weaken {s t : State} {b : Buffers} {n m : Nat}
    (work : Replays s b t n) (bound : n ≤ m) : Replays s b t m := by
  obtain ⟨new,k,p,trace,le⟩ := work
  exact ⟨new,k,p,trace,le.trans bound⟩

theorem Replays.sequence {s t u : State} {b : Buffers} {n k : Nat}
    (first : Replays s b t n) (later : ∀ mid, Replays t mid u k) :
    Replays s b u (n+k) := by
  obtain ⟨mid,n,p,first,left⟩ := first
  obtain ⟨last,k,q,next,right⟩ := later mid
  exact ⟨last,_,_,.thenDo first next,Nat.add_le_add left right⟩

private theorem follow {s t : State} {b : Buffers} (fresh : Bool) (expected : Bool)
    (body : State → State) (limit : Nat) (first : Replays s b t 1)
    (later : ∀ mid, Replays t mid (body t) limit) :
    Replays s b (if fresh = expected then body t else t) (1+limit) := by
  split
  · exact first.sequence later
  · exact first.weaken (Nat.le_add_right ..)

private theorem entered_replay (img : Image) (expected : Bool) (key : Address) (tail : Reg)
    (s : State) (b : Buffers) (body : State → State) (limit : Nat)
    (later : ∀ marked mid, Replays marked mid (body marked) limit) :
    Replays s b (entered img expected key tail s body) (1+limit) := by
  by_cases isEps : tag tail = img.memoEpsTag
  · simp only [entered,MatchRelD3MirDag.visit,isEps,ite_true]
    exact follow _ _ body limit ⟨_,_,_,.epsilon s b key,le_rfl⟩ (later _)
  · simp only [entered,MatchRelD3MirDag.visit,isEps,ite_false]
    exact follow _ _ body limit ⟨_,_,_,.tailed s b (key,tail),le_rfl⟩ (later _)

private theorem many_replay (g : Dag) (img : Image) (combine : Reg → Reg → Reg)
    (tail : Reg) {i : Nat} (js : List (Fin i)) (s : State) (b : Buffers)
    (run : ∀ (j : Fin i) st budget,
      Replays st budget (execute img combine g j tail st) (2 * weight g j)) :
    Replays s b (js.foldl (fun st j => execute img combine g j.val tail st) s)
      (2 * (js.map (fun j => weight g j.val)).sum) := by
  induction js generalizing s b with
  | nil => exact ⟨_,_,_,.nil s b,le_rfl⟩
  | cons j js ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    exact (run j s b).sequence (fun mid => ih _ mid)

theorem execute_attempts (g : Dag) (img : Image) (combine : Reg → Reg → Reg)
    (i : Nat) (tail : Reg) (s : State) (b : Buffers) :
    Replays s b (execute img combine g i tail s) (2 * weight g i) := by
  induction i using Nat.strong_induction_on generalizing tail s b with
  | ind i ih =>
    rw [execute,weight]
    cases shape : g i <;> dsimp only
    · exact ⟨_,_,_,.nil s b,Nat.zero_le _⟩
    · rename_i r _
      let applied := if tag tail = img.leafEpsTag then r else combine r tail
      change Replays s b (if tag applied = img.discardTag then s
        else {s with seen := insert applied s.seen}) (2 * (1 + Deep.words r))
      split
      · exact ⟨_,_,_,.nil s b,Nat.zero_le _⟩
      · exact ⟨_,_,_,.survivor s b applied,by omega⟩
    · rename_i left right
      have first := entered_replay img img.leftFresh (.node left.val) tail s b
        (execute img combine g left.val tail) (2 * weight g left)
        (fun st slots => ih left left.isLt tail st slots)
      have second (st : State) (slots : Buffers) := entered_replay img img.rightFresh (.node right.val) tail st slots
        (execute img combine g right.val tail) (2 * weight g right)
        (fun next cap => ih right right.isLt tail next cap)
      exact (first.sequence (second _)).weaken (by omega)
    · rename_i js
      exact (entered_replay img img.groupFresh (.group i) tail s b
        (fun marked => js.foldl (fun st j => execute img combine g j.val tail st) marked)
        (2 * (js.map (fun j => weight g j.val)).sum)
        (fun st slots => many_replay g img combine tail js st slots
          (fun j st slots => ih j j.isLt tail st slots))).weaken (by omega)
    · rename_i j suffix _
      let next := if tag tail = img.composeEpsTag then suffix else combine suffix tail
      exact (entered_replay img img.thenFresh (.node j.val) next s b
        (execute img combine g j.val next) (2 * weight g j)
        (fun st slots => ih j j.isLt next st slots)).weaken (by omega)

def Valid (w : Nat) (b : Buffers) :=
  Buckets w b.epsilon ∧ Buckets w b.tailed ∧ Buckets w b.survivors

theorem buckets_after_attempt {water used k : Nat} (past : Buckets water k) (room : used+1 ≤ water) :
    Buckets water (reserve used k) := by
  unfold reserve
  split
  · exact .full past (Nat.lt_of_lt_of_le ‹_› room)
  · exact past

theorem allocation_bound {w : Nat} {b : Buffers} (checked : Valid w b) :
    allocated b ≤ ceiling w :=
  Nat.add_le_add (Nat.add_le_add (table_bytes_mono _ checked.1.fits) (table_bytes_mono _ checked.2.1.fits))
    (table_bytes_mono _ checked.2.2.fits)

private theorem both {w : Nat} {a b : Buffers} {old : Nat}
    (before : Valid w a) (after : Valid w b) (past : old ≤ allocated a) :
    allocated b + old ≤ 2 * ceiling w := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (allocation_bound after) (past.trans (allocation_bound before))

/-- The attempted-write budget is sufficient even if the logical set
rejects a duplicate and the raw table grows at that insertion. -/
theorem Walk.bounded {s t : State} {prior last : Buffers} {n peak w : Nat}
    (run : Walk s prior t last n peak) (start : Valid w prior) (room : count s+n ≤ w) :
    Valid w last ∧ count t ≤ count s+n ∧ peak ≤ 2 * ceiling w := by
  induction run with
  | nil =>
    exact ⟨start,le_rfl,(allocation_bound start).trans (by rw [Nat.two_mul]; exact Nat.le_add_right ..)⟩
  | epsilon s b key =>
    have fits : s.epsilon.card+1 ≤ w := by unfold count at room; omega
    have done : Valid w {b with epsilon := reserve s.epsilon.card b.epsilon} :=
      ⟨buckets_after_attempt start.1 fits,start.2⟩
    have grows := Finset.card_insert_le key s.epsilon
    refine ⟨done,by simp only [count]; omega,both start done ?_⟩
    unfold retired allocated
    split <;> omega
  | tailed s b key =>
    have fits : s.tailed.card+1 ≤ w := by unfold count at room; omega
    have done : Valid w {b with tailed := reserve s.tailed.card b.tailed} :=
      ⟨start.1,buckets_after_attempt start.2.1 fits,start.2.2⟩
    have grows := Finset.card_insert_le key s.tailed
    refine ⟨done,by simp only [count]; omega,both start done ?_⟩
    unfold retired allocated
    split <;> omega
  | survivor s b key =>
    have fits : s.seen.card+1 ≤ w := by unfold count at room; omega
    have done : Valid w {b with survivors := reserve s.seen.card b.survivors} :=
      ⟨start.1,start.2.1,buckets_after_attempt start.2.2 fits⟩
    have grows := Finset.card_insert_le key s.seen
    refine ⟨done,by simp only [count]; omega,both start done ?_⟩
    unfold retired allocated
    split <;> omega
  | thenDo first later left right =>
    obtain ⟨mid,growth,a⟩ := left start (by omega)
    obtain ⟨last,finished,b⟩ := right mid (by omega)
    exact ⟨last,by omega,max_le a b⟩

open RustAntimirovSearch (Plan compile emptyCursor)
open MatchRelD1MirConstruct (thenImage capturedConstruct captured_then_exact)
open RustDerivativeCarrier (thenReg)

theorem plan_attempts (p : Plan) {w : Nat} (fits : planWords p ≤ w) :
    ∃ last n peak, Walk empty zero (visitPlan p) last n peak ∧
      n ≤ 2*w ∧ peak ≤ 2 * ceiling (2*w) := by
  let b := compile p emptyCursor
  have same : thenImage capturedConstruct = thenReg :=
    funext fun x => funext fun y => captured_then_exact x y
  have tries := execute_attempts b.after.graph capturedWalk thenReg b.root .eps empty zero
  have weightRoot : weight b.after.graph b.root = planWords p := RouteStorage.compile_weight p _
  rw [weightRoot] at tries
  obtain ⟨last,n,peak,actual,h⟩ := tries
  have bound := h.trans (Nat.mul_le_mul_left _ fits)
  have good : Valid (2*w) zero := ⟨.empty,.empty,.empty⟩
  have room : count empty + n ≤ 2*w := by
    simpa only [count,empty,Finset.card_empty,Nat.add_zero,Nat.zero_add] using bound
  refine ⟨last,n,peak,?_,bound,(actual.bounded good room).2.2⟩
  unfold visitPlan
  rw [same]
  exact actual

theorem grouped_attempts {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar}
    {result : Residual.Result NormalForm MatchRelD3MemoWalk.FormMemo}
    {cut : Tables NormalForm TermKey RustAntimirovSearch.Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (tail : Journal Residual.form Residual.edge hash cfg.cap cut (Residual.tables result.live result.memo))
    (present : g ∈ cut.states) :
    let w := RouteStorage.plans (antimirov f input cfg.cap)
    ∃ last n peak, Walk empty zero (visitPlan (ResidentScratch.grouped hash c g cut.memo)) last n peak ∧
      n ≤ 2*w ∧ peak ≤ 2 * ceiling (2*w) :=
  plan_attempts (ResidentScratch.grouped hash c g cut.memo)
    (RouteStorage.grouped_bound (c := c) cert tail present)

end DagVisitor

end RegexRel.SourceMatch.Resource.ResidualLifetime
