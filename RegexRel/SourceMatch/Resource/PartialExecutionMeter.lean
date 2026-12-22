module

public import RegexRel.SourceMatch.Resource.PartialResolverMeter
public import RegexRel.SourceMatch.Resource.PartialSurvey

/-! The capped survey uses the same transition and survivor observations
as the captured two-map worker. It can now refuse inside a recursive
memo probe or before an interner insertion. The two row vectors are the
finite witnesses from ResidualMap. -/

public section
namespace RegexRel.SourceMatch.Resource.PartialExecutionMeter

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open MatchRelD1MirInit (Worker advanceTwoMaps findBucket)
open MatchRelD1MirIntern (Store Control pinnedControl Slot)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD3MirRawConstruct (inspectedMemo)
open MatchRelD3MirAntimirov (Fault)
open Residual (State Move Key charge edge form seed)
open PartialMissBudget (round missAt following sweep heapExtra stackPeak padding sortCost)
open PartialSortProfile (height depth_eq peak_perm)
open DerivativePathBudget (peak)
open PartialWork (Stage Meter Cut HasCost Room)

private def probeBack (k : Key K) (a : K) (rows : Residual.Rows K)
    (attempt : Nat) (rowStage equalStage : Stage) :
    (n : Nat) → n ≤ rows.size → Meter (Option Nat)
  | 0, _ => pure none
  | i + 1, room => do
    PartialWork.charge attempt rowStage
    let row := rows[i]'(by omega)
    if row.bucket = k.tag a then
      PartialWork.charge attempt equalStage
      if k.same row.key a then return some row.value
    probeBack k a rows attempt rowStage equalStage i (by omega)

private theorem probe_back_cost (k : Key K) (a : K) (rows : Residual.Rows K)
    (attempt : Nat) (rowStage equalStage : Stage) (n : Nat) (room : n ≤ rows.size) :
    ∃ cost, HasCost (probeBack k a rows attempt rowStage equalStage n room)
      (findBucket k.same k.tag a (rows.toList.take n).reverse) cost := by
  induction n with
  | zero => exact ⟨0,HasCost.pure none⟩
  | succ i ih =>
    have available : i < rows.size := by omega
    have length : i < rows.toList.length := by simpa using available
    rw [probeBack,List.take_succ_eq_append_getElem length,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Array.getElem_toList,
      findBucket]
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    by_cases bucket : rows[i].bucket = k.tag a
    · simp only [bucket,true_and,ite_true]
      apply HasCost.then ⟨1,HasCost.charge _ _⟩
      cases eq : k.same rows[i].key a with
      | false => simpa only [eq,Bool.false_eq_true,ite_false] using ih (Nat.le_of_lt available)
      | true =>
        simp only [ite_true]
        exact ⟨0,HasCost.pure _⟩
    · simpa only [bucket,false_and,ite_false] using ih (Nat.le_of_lt available)

private def get (k : Key K) (a : K) (rows : Residual.Rows K) (attempt : Nat)
    (dispatch row eq : Stage) : Meter (Option Nat) := do
  PartialWork.charge attempt dispatch
  probeBack k a rows attempt row eq rows.size le_rfl

private theorem get_cost (k : Key K) (a : K) (rows : Residual.Rows K) (attempt : Nat)
    (dispatch row eq : Stage) :
    ∃ n, HasCost (get k a rows attempt dispatch row eq) (k.get rows a) n := by
  apply HasCost.then ⟨1,HasCost.charge _ _⟩
  simpa only [Key.get,← Array.length_toList,List.take_length] using
    probe_back_cost k a rows attempt row eq rows.size le_rfl

private def storeSlots (store : Store NormalForm (Residual.Rows NormalForm)) : Nat :=
  store.ids.size + store.states.length

/-- Occupied row slots at the interner cut. A fresh insert charges the
old witness alongside the extended row and state vectors. -/
def internerSlots (old : Store NormalForm (Residual.Rows NormalForm)) (fresh : Bool) : Nat :=
  let live := storeSlots old
  if fresh then live + (live + 2) else live

/-- The live-row count read from the actual stores before and after
admission. Hit and refusal cuts hold one store. -/
def internerOverlap (old next : Store NormalForm (Residual.Rows NormalForm)) : Nat :=
  if old.states.length < next.states.length then storeSlots old + storeSlots next
  else storeSlots old

private theorem insert_overlap (old : Store NormalForm (Residual.Rows NormalForm)) (key : NormalForm) :
    internerOverlap old ⟨form.operations.insert old.ids key old.states.length,
      form.operations.push old.states (form.operations.cloneKey key)⟩ = internerSlots old true := by
  have rows : (form.operations.insert old.ids key old.states.length).size = old.ids.size + 1 := by
    simp [Key.operations,Key.put]
  have states : (form.operations.push old.states (form.operations.cloneKey key)).length =
      old.states.length + 1 := by simp [form.laws.pushed]
  simp only [internerOverlap,internerSlots,storeSlots,rows,states,Nat.lt_succ_self,ite_true]
  omega

def intern (attempt cap : Nat) (old : Store NormalForm (Residual.Rows NormalForm))
    (key : NormalForm) : Meter ((Option Nat × Store NormalForm (Residual.Rows NormalForm)) × Nat) := do
  let hit ← get form key old.ids attempt .intern .internProbe .internEquality
  match hit with
  | some id => return ((some id,old),internerSlots old false)
  | none =>
    let length := old.states.length
    if cap ≤ length then return ((none,old),internerSlots old false)
    else
      PartialWork.charge attempt .internInsert
      let states := form.operations.push old.states (form.operations.cloneKey key)
      let ids := form.operations.insert old.ids key length
      return ((some length,⟨ids,states⟩),internerSlots old true)

theorem intern_cost (attempt cap : Nat) (old : Store NormalForm (Residual.Rows NormalForm))
    (key : NormalForm) :
    let replay := Worker.antimirov.internControl.run form.operations old key cap
    ∃ n, HasCost (intern attempt cap old key) (replay,internerOverlap old replay.2) n := by
  dsimp only
  unfold intern
  obtain ⟨n,lookup⟩ := get_cost form key old.ids attempt .intern .internProbe .internEquality
  rw [Worker.intern_control_exact,Control.run]
  simp only [show form.operations.get = form.get from rfl]
  cases found : form.get old.ids key with
  | none =>
    simp only [pinnedControl,ite_true,decide_eq_true_eq,Slot.pick]
    by_cases full : cap ≤ old.states.length
    · apply HasCost.then ⟨n,lookup⟩
      simp only [found,full,ite_true,internerOverlap,internerSlots,Nat.lt_irrefl,ite_false]
      exact ⟨0,HasCost.pure _⟩
    · apply HasCost.then ⟨n,lookup⟩
      simp only [found,full,ite_false,insert_overlap]
      apply HasCost.then ⟨1,HasCost.charge _ _⟩
      exact ⟨0,HasCost.pure _⟩
  | some id =>
    apply HasCost.then ⟨n,lookup⟩
    simp only [found,pinnedControl,ite_true,internerOverlap,internerSlots,Nat.lt_irrefl,ite_false]
    exact ⟨0,HasCost.pure _⟩

private def profile (attempt : Nat) : List Reg → Nat → Nat → Meter (Nat × Nat)
  | [], n, deepest => pure (n,deepest)
  | owner :: rest, n, deepest => do
    PartialWork.charge attempt .ownerProfile
    profile attempt rest (n + 1) (max deepest (height owner))

private theorem profile_cost (attempt : Nat) (owners : List Reg) (n deepest : Nat) :
    ∃ cost, HasCost (profile attempt owners n deepest)
      (n + owners.length,max deepest (peak owners height)) cost := by
  induction owners generalizing n deepest with
  | nil => simpa [profile,peak] using ⟨0,HasCost.pure (n,deepest)⟩
  | cons owner rest ih =>
    rw [profile]
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    have reassoc : n + 1 + rest.length = n + (owner :: rest).length := by simp; omega
    simpa only [reassoc,peak,List.map_cons,List.foldr_cons,max_assoc] using
      ih (n + 1) (max deepest (height owner))

structure Summary where
  padding : Nat := 0
  sorting : Nat := 0
  slots : Nat := 0
  deriving DecidableEq, Repr

private def Summary.record (r : ResidualCheck.Rates) (p : Summary)
    (width deepest held : Nat) : Summary :=
  ⟨max p.padding (PartialMissBudget.padding width),max p.sorting (ResidualWorkspace.sortStack r width deepest),
   max p.slots held⟩

def step (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap attempt : Nat)
    (p : Summary) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    Meter (Summary × Option (Move NormalForm FormMemo)) := do
  let seen ← get edge (s.current,c) s.outer attempt .outerLookup .outerProbe .outerEquality
  match seen with
  | some id => return (p,some ⟨true,{charge s with current := id},memo⟩)
  | none =>
    PartialWork.charge attempt .stateRead
    match s.store.states[s.current]? with
    | none => return (p,none)
    | some key =>
      let (next,memo') ← PartialResolverMeter.resolve hash attempt memo key c
      let (width,deepest) ← profile attempt next.val 0 0
      let ((target,store'),held) ← intern attempt cap s.store next
      let q := p.record r width deepest held
      match target with
      | none => return (q,some ⟨false,{charge s with store := store'},memo'⟩)
      | some id =>
        PartialWork.charge attempt .edgeInsert
        return (q,some ⟨true,⟨store',id,edge.operations.insert s.outer (s.current,c) id,
          (charge s).generated⟩,memo'⟩)

private theorem owners_perm (hash : TermKey → UInt64) (key : NormalForm)
    (c : Scalar) (memo : FormMemo) :
    ((inspectedMemo hash).resolve memo key c).1.val.Perm
      (ResidualBudget.collected (ResidentScratch.grouped hash c key memo)) := by
  rw [ResidentScratch.grouped_output hash memo key c,ResidualBudget.flatten_sort]
  exact List.mergeSort_perm _ _

theorem step_cost (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap attempt : Nat)
    (p : Summary) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    ∃ q cost, HasCost (step r hash cap attempt p s memo c) (q,(round hash cap s memo c).toOption) cost ∧
      q.padding = max p.padding (heapExtra (missAt hash s memo c)) ∧
      q.sorting = max p.sorting (stackPeak r (missAt hash s memo c)) := by
  have outer : (charge s).outer = s.outer := rfl
  have current : (charge s).current = s.current := rfl
  have store : (charge s).store = s.store := rfl
  let lookup := get_cost edge (s.current,c) s.outer attempt .outerLookup .outerProbe .outerEquality
  cases hit : edge.get s.outer (s.current,c) with
  | some id =>
    have exactRound : (round hash cap s memo c).toOption =
        some ⟨true,{charge s with current := id},memo⟩ := by
      simp only [round,advanceTwoMaps,show edge.operations.get = edge.get from rfl,outer,current,hit,
        Except.toOption]
    have priced : ∃ n, HasCost (step r hash cap attempt p s memo c)
        (p,(round hash cap s memo c).toOption) n := by
      rw [step,exactRound]
      apply HasCost.then lookup
      rw [hit]
      exact ⟨0,HasCost.pure _⟩
    obtain ⟨n,paid⟩ := priced
    exact ⟨p,n,paid,by simp [missAt,hit,heapExtra,peak],by simp [missAt,hit,stackPeak,peak]⟩
  | none =>
    cases found : s.store.states[s.current]? with
    | none =>
      have exactRound : (round hash cap s memo c).toOption = none := by
        simp only [round,advanceTwoMaps,show edge.operations.get = edge.get from rfl,outer,current,store,
          hit,found,Except.toOption]
      have priced : ∃ n, HasCost (step r hash cap attempt p s memo c) (p,none) n := by
        rw [step]
        apply HasCost.then lookup
        simp only [hit]
        apply HasCost.then ⟨1,HasCost.charge _ _⟩
        rw [found]
        exact ⟨0,HasCost.pure _⟩
      obtain ⟨n,paid⟩ := priced
      exact ⟨p,n,exactRound ▸ paid,by simp [missAt,hit,found,heapExtra,peak],
        by simp [missAt,hit,found,stackPeak,peak]⟩
    | some key =>
      let next := ((inspectedMemo hash).resolve memo key c).1
      let owners := next.val
      let held := internerOverlap s.store (Worker.antimirov.internControl.run form.operations s.store next cap).2
      obtain ⟨n,interned⟩ := intern_cost attempt cap s.store next
      let q := p.record r owners.length (peak owners height) held
      have sized := owners_perm hash key c memo
      have pad : q.padding = max p.padding (heapExtra (missAt hash s memo c)) := by
        simp [q,Summary.record,owners,next,missAt,hit,found,heapExtra,peak,sized.length_eq]
      have sort : q.sorting = max p.sorting (stackPeak r (missAt hash s memo c)) := by
        simp only [q,Summary.record,owners,next,sized.length_eq,peak_perm sized height,
          missAt,hit,found,Option.map_some,Option.toList_some,stackPeak]
        rw [show ∀ (owners : List Reg), peak [owners] (sortCost r) = sortCost r owners from
          fun owners => by simp [peak],sortCost,depth_eq]
      have priced : ∃ cost, HasCost (step r hash cap attempt p s memo c)
          (q,(round hash cap s memo c).toOption) cost := by
        rw [step]
        apply HasCost.then lookup
        simp only [hit]
        apply HasCost.then ⟨1,HasCost.charge _ _⟩
        simp only [found]
        apply HasCost.then (PartialResolverMeter.resolve_cost hash attempt memo key c)
        have prof := profile_cost attempt owners 0 0
        simp only [Nat.zero_add,Nat.zero_max] at prof
        apply HasCost.then prof
        apply HasCost.then ⟨n,interned⟩
        simp only [round,advanceTwoMaps,show edge.operations.get = edge.get from rfl,outer,current,store,
          hit,found]
        cases target : (Worker.antimirov.internControl.run form.operations s.store next cap).1 with
        | none => simpa only [show ((inspectedMemo hash).resolve memo key c).1 = next from rfl,target,Except.toOption] using (show ∃ n, HasCost (pure _) _ n from ⟨0,HasCost.pure _⟩)
        | some id =>
          simp only [show ((inspectedMemo hash).resolve memo key c).1 = next from rfl,Except.toOption]
          apply HasCost.then ⟨1,HasCost.charge _ _⟩
          exact ⟨0,HasCost.pure _⟩
      obtain ⟨cost,paid⟩ := priced
      exact ⟨q,cost,paid,pad,sort⟩

private def scan (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat) :
    List Scalar → Nat → Summary → State NormalForm → FormMemo → Meter Summary
  | [], _, p, _, _ => pure p
  | c :: tail, attempt, p, s, memo => do
    let (q,move) ← step r hash cap attempt p s memo c
    match move with
    | some m =>
      if following m then scan r hash cap tail (attempt + 1) q m.after m.memo else pure q
    | none => pure q

private theorem peak_append (a b : List α) (price : α → Nat) :
    peak (a ++ b) price = max (peak a price) (peak b price) := by
  induction a with
  | nil => simp [peak]
  | cons x xs ih =>
    simp only [List.cons_append,peak,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih,max_assoc]

private theorem scan_cost (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (word : List Scalar) (attempt : Nat) (p : Summary) (s : State NormalForm) (memo : FormMemo) :
    ∃ q cost, HasCost (scan r hash cap word attempt p s memo) q cost ∧
      q.padding = max p.padding (heapExtra (sweep hash cap word s memo)) ∧
      q.sorting = max p.sorting (stackPeak r (sweep hash cap word s memo)) := by
  induction word generalizing attempt p s memo with
  | nil => exact ⟨p,0,HasCost.pure p,by simp [sweep,heapExtra,peak],by simp [sweep,stackPeak,peak]⟩
  | cons c cs ih =>
    obtain ⟨mid,paid,stepped,pad,sort⟩ := step_cost r hash cap attempt p s memo c
    rw [scan,sweep]
    cases next : round hash cap s memo c with
    | error =>
      simp only [next,Except.toOption] at stepped
      refine ⟨mid,paid + 0,stepped.bind (HasCost.pure _),?_,?_⟩
      · simpa using pad
      · simpa using sort
    | ok move =>
      simp only [next,Except.toOption] at stepped
      by_cases live : following move = true
      · obtain ⟨q,cost,ran,qp,qs⟩ := ih (attempt + 1) mid move.after move.memo
        simp only [live,ite_true]
        refine ⟨q,paid + cost,stepped.bind ?_,?_,?_⟩
        · change HasCost (if following move then _ else _) q cost
          rw [ite_eq_left live]
          exact ran
        · simp only [qp,pad,heapExtra,peak_append,max_assoc]
        · simp only [qs,sort,stackPeak,peak_append,max_assoc]
      · simp only [live]
        refine ⟨mid,paid + 0,stepped.bind ?_,by simpa using pad,by simpa using sort⟩
        change HasCost (if following move then _ else _) mid 0
        rw [ite_eq_right live]
        exact HasCost.pure _

def run (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (first : NormalForm) (input : String) (limit : Option Nat) : Except Cut (Summary × Nat) :=
  scan r hash cap (sourceWord input) 1 {} (seed .antimirov form first) [] limit 0

theorem exact (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (first : NormalForm) (input : String) :
    ∃ q cost, (∀ limit result, run r hash cap first input limit = .ok result ↔
      result = (q,cost) ∧ Room limit cost) ∧
      q.padding = heapExtra (PartialMissBudget.misses hash cap first input) ∧
      q.sorting = stackPeak r (PartialMissBudget.misses hash cap first input) := by
  obtain ⟨q,cost,ran,pad,sort⟩ := scan_cost r hash cap (sourceWord input) 1 {}
    (seed .antimirov form first) []
  exact ⟨q,cost,ran.run_iff,by simpa [PartialMissBudget.misses] using pad,
    by simpa [PartialMissBudget.misses] using sort⟩

theorem bounded_iff {r : ResidualCheck.Rates} {hash : TermKey → UInt64} {cap : Nat}
    {first : NormalForm} {input : String} {summary : Summary} {paid available : Nat} :
    run r hash cap first input (some available) = .ok (summary,paid) ↔
      run r hash cap first input none = .ok (summary,paid) ∧ paid ≤ available := by
  obtain ⟨q,cost,ran,_,_⟩ := exact r hash cap first input
  rw [ran,ran]
  simp only [Room,and_true]
  constructor
  · rintro ⟨h,room⟩
    exact ⟨h,(Prod.mk.inj h).2.symm ▸ room⟩
  · rintro ⟨h,room⟩
    exact ⟨h,(Prod.mk.inj h).2 ▸ room⟩

end RegexRel.SourceMatch.Resource.PartialExecutionMeter
