module

public import RegexRel.RustHkcSearch
public import RegexRel.RustNfaOutgoing
public import RegexRel.RustAlphabetPartition

@[expose] public section

namespace RegexRel.RustDeterminize

open RustResidualAlgebra (Reg)
open Machine (accepts)
open RustAlphabetPartition (windows)

structure Cell where
  rep : Scalar
  stop : Nat

def Cell.Hits (cell : Cell) (c : Scalar) : Prop :=
  cell.rep.val ≤ c.val ∧ c.val < cell.stop

instance (cell : Cell) (c : Scalar) : Decidable (cell.Hits c) := by
  unfold Cell.Hits
  infer_instance

def Boundaries (sets : List (List Interval)) : List Nat :=
  (RustIntervals.boundaries sets).sort (· ≤ ·)

def cells (sets : List (List Interval)) : List Cell :=
  (windows (Boundaries sets)).filterMap (fun (a,b) => do
    if valid : IsScalar a then
      let r : Scalar := ⟨a,valid⟩
      if sets.any (fun label => Reg.label label r) then some ⟨r,b⟩ else none
    else none)

theorem cell_source (sets : List (List Interval)) (cell : Cell) :
    cell ∈ cells sets ↔ (cell.rep.val,cell.stop) ∈ windows (Boundaries sets) ∧
      ∃ label ∈ sets, Reg.label label cell.rep = true := by
  unfold cells
  constructor
  · intro listed
    obtain ⟨⟨a,b⟩,window,selected⟩ := List.mem_filterMap.mp listed
    dsimp only at selected
    split at selected
    next h =>
      split at selected
      next live =>
        obtain rfl := Option.some.inj selected
        exact ⟨window,List.any_eq_true.mp live⟩
      next => cases selected
    next => cases selected
  · rintro ⟨window,live⟩
    exact List.mem_filterMap.mpr ⟨(cell.rep.val,cell.stop),window,by
      simp [cell.rep.property,List.any_eq_true.mpr live]⟩

theorem window_representative (sets : List (List Interval)) (lo hi : Nat) (c : Scalar)
    (source : (lo,hi) ∈ windows (Boundaries sets)) (found : lo ≤ c.val ∧ c.val < hi) :
    RustIntervals.representativeRaw sets c.val = some lo := by
  have sorted : (Boundaries sets).Pairwise (· < ·) :=
    (Finset.sortedLT_sort (RustIntervals.boundaries sets)).pairwise
  have spec := RustAlphabetPartition.windows_sound _ sorted _ source
  have start := (Finset.mem_sort _).mp spec.start
  have nonempty : (RustIntervals.eligible sets c.val).Nonempty :=
    ⟨lo,Finset.mem_filter.mpr ⟨start,found.1⟩⟩
  cases selected : RustIntervals.representativeRaw sets c.val with
  | none => simp [RustIntervals.representativeRaw,nonempty] at selected
  | some rep =>
    have ⟨inside,below,largest⟩ := RustIntervals.representativeRaw_spec selected
    have above := largest lo start found.1
    have noCut : ¬ (lo < rep ∧ rep < hi) := spec.interior rep ((Finset.mem_sort _).mpr inside)
    congr
    omega

theorem window_uniform (sets : List (List Interval)) (cell : Cell) (c : Scalar)
    (source : (cell.rep.val,cell.stop) ∈ windows (Boundaries sets)) (within : cell.Hits c) :
    ∀ label ∈ sets, Reg.label label cell.rep = Reg.label label c := by
  have rep := window_representative sets cell.rep.val cell.stop c source within
  intro label member
  apply Bool.eq_iff_iff.mpr
  simp only [Reg.label,List.any_eq_true,Interval.contains_iff]
  constructor <;> rintro ⟨i,hi,h⟩
  · exact ⟨i,hi,(RustIntervals.representative_preserves_interval member hi rep).mp h⟩
  · exact ⟨i,hi,(RustIntervals.representative_preserves_interval member hi rep).mpr h⟩

theorem cells_cover (sets : List (List Interval)) (c : Scalar)
    (active : ∃ label ∈ sets, Reg.label label c = true) : ∃ cell ∈ cells sets, cell.Hits c := by
  obtain ⟨label,member,matched⟩ := active
  obtain ⟨i,hi,inside⟩ := List.any_eq_true.mp matched
  obtain ⟨⟨lo,up⟩,listed,lower,upper⟩ := RustAlphabetPartition.locate (Boundaries sets)
    (Finset.sortedLT_sort (RustIntervals.boundaries sets)).pairwise c.val
      ⟨i.lo,(Finset.mem_sort _).mpr (RustIntervals.interval_start_mem member hi),
        ((Interval.contains_iff i c).mp inside).1⟩
      ⟨i.hi+1,(Finset.mem_sort _).mpr (RustIntervals.interval_end_succ_mem member hi),
        by have h := ((Interval.contains_iff i c).mp inside).2; omega⟩
  have rep := window_representative sets lo up c listed ⟨lower,upper⟩
  let cell : Cell := ⟨⟨lo,RustIntervals.representativeRaw_isScalar c.property rep⟩,up⟩
  have all := window_uniform sets cell c listed ⟨lower,upper⟩
  exact ⟨cell,(cell_source sets cell).mpr ⟨listed,label,member,(all label member).trans matched⟩,
    lower,upper⟩

variable {σ : Type} [DecidableEq σ]

structure Labels (N : FinNFA Scalar σ) where
  outgoing : Finset σ → List (List Interval)
  uniform : ∀ s c d, (∀ l ∈ outgoing s, Reg.label l c = Reg.label l d) → N.post s c = N.post s d
  absent : ∀ s c, (¬ ∃ l ∈ outgoing s, Reg.label l c = true) → N.post s c = ∅

structure Edge where
  range : Cell
  target : Nat

def lookup (edges : List Edge) (c : Scalar) : Nat :=
  ((edges.find? (fun e => decide (e.range.Hits c))).map Edge.target).getD 0

structure Row (σ : Type) where
  members : Finset σ
  accepting : Bool
  edges : List Edge

structure Table (σ : Type) where
  start : Nat
  keys : List (Finset σ)
  rows : List (Row σ)

def emptyRow : Row σ := ⟨∅,false,[]⟩

def initial (N : FinNFA Scalar σ) : Table σ :=
  if N.start = ∅ then ⟨0,[∅],[emptyRow]⟩ else ⟨1,[∅,N.start],[emptyRow]⟩

structure Limits where
  cap : Nat
  deadline : Nat
  atHead : Nat → Nat
  atCell : Nat → Nat → Nat

inductive Stop where
  | timeout
  | stateLimit
  | fuelLimit
  deriving DecidableEq, Repr

def indexSubset (cap : Nat) (keys : List (Finset σ)) (key : Finset σ) :
    Except Stop (List (Finset σ) × Nat) :=
  if key = ∅ then .ok (keys,0)
  else match keys.findIdx? (fun other => decide (other = key)) with
  | some id => .ok (keys,id)
  | none => if cap ≤ keys.length then .error .stateLimit else .ok (keys ++ [key],keys.length)

def scan (N : FinNFA Scalar σ) (limits : Limits) (id : Nat) (origin : Finset σ) :
    List Cell → Nat → List (Finset σ) → Except Stop (List (Finset σ) × List Edge)
  | [], _, keys => .ok (keys,[])
  | c :: rest, i, keys =>
    if limits.deadline ≤ limits.atCell id i then
      .error .timeout
    else
      match indexSubset limits.cap keys (N.post origin c.rep) with
      | .error reason => .error reason
      | .ok (grown,target) =>
        match scan N limits id origin rest (i+1) grown with
        | .error reason => .error reason
        | .ok (all,edges) => .ok (all, if target = 0 then edges else ⟨c,target⟩ :: edges)

def drive (N : FinNFA Scalar σ) (outgoing : Finset σ → List (List Interval)) (limits : Limits) :
    Nat → Table σ → Except Stop (Table σ)
  | 0,t =>
    match t.keys[t.rows.length]? with
    | none => .ok t
    | some _ => if limits.deadline ≤ limits.atHead t.rows.length then .error .timeout
                   else .error .fuelLimit
  | gas+1,t =>
    match t.keys[t.rows.length]? with
    | none => .ok t
    | some origin =>
      if limits.deadline ≤ limits.atHead t.rows.length then .error .timeout
      else
        match scan N limits t.rows.length origin (cells (outgoing origin)) 0 t.keys with
        | .error reason => .error reason
        | .ok (keys,edges) =>
          let row : Row σ := ⟨origin,N.acceptSet origin,edges⟩
          drive N outgoing limits gas ⟨t.start,keys,t.rows ++ [row]⟩

def determinize (N : FinNFA Scalar σ) (outgoing : Finset σ → List (List Interval))
    (limits : Limits) (fuel : Nat) : Except Stop (Table σ) :=
  drive N outgoing limits fuel (initial N)

private theorem prefix_lookup {α : Type} {xs ys : List α} (extension : xs <+: ys)
    (id : Nat) (x : α) (got : xs[id]? = some x) : ys[id]? = some x := by
  obtain ⟨after,rfl⟩ := extension
  rw [List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt got),got]

theorem index_subset_properties (cap : Nat) (keys : List (Finset σ)) (key : Finset σ)
    (unique : keys.Nodup) (dead : keys[0]? = some ∅)
    (room : keys.length ≤ max 2 cap)
    (after : List (Finset σ)) (id : Nat) (success : indexSubset cap keys key = .ok (after,id)) :
    keys <+: after ∧ after.Nodup ∧ after.length ≤ max 2 cap ∧
      after[id]? = some key ∧ (id = 0 ↔ key = ∅) := by
  unfold indexSubset at success
  by_cases empty : key = ∅
  · simp only [ite_eq_left empty,Except.ok.injEq,Prod.mk.injEq] at success
    obtain ⟨rfl,rfl⟩ := success
    exact ⟨⟨[],by simp⟩,unique,room,empty.symm ▸ dead,⟨fun _ => empty,fun _ => rfl⟩⟩
  · rw [ite_eq_right empty] at success
    cases found : keys.findIdx? (fun other => decide (other = key)) with
    | none =>
      rw [found] at success
      by_cases full : cap ≤ keys.length
      · rw [ite_eq_left full] at success
        cases success
      · simp only [ite_eq_right full,Except.ok.injEq,Prod.mk.injEq] at success
        obtain ⟨rfl,rfl⟩ := success
        have missing : key ∉ keys := by
          intro h
          have any := List.findIdx?_eq_some_of_exists (p := fun other => decide (other = key))
            ⟨key,h,decide_eq_true (rfl : key = key)⟩
          rw [found] at any
          cases any
        have fresh : (keys ++ [key]).Nodup := by
          apply List.nodup_append.mpr
          exact ⟨unique,List.nodup_singleton _,fun a ha b hb eq =>
            missing ((List.mem_singleton.mp hb) ▸ eq ▸ ha)⟩
        have pos := RustDerivativeSearch.Fifo.get_index_lt dead
        refine ⟨⟨[key],rfl⟩,fresh,?_,by simp,⟨fun zero => False.elim (by omega),fun h => False.elim (empty h)⟩⟩
        simp only [List.length_append,List.length_singleton]
        omega
    | some existing =>
      simp only [found,Except.ok.injEq,Prod.mk.injEq] at success
      obtain ⟨rfl,rfl⟩ := success
      obtain ⟨inside,yes,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      have value : keys[existing]? = some key :=
        List.getElem?_eq_some_iff.mpr ⟨inside,of_decide_eq_true yes⟩
      refine ⟨⟨[],by simp⟩,unique,room,value,⟨?_,fun h => False.elim (empty h)⟩⟩
      intro zero
      rw [zero,dead] at value
      exact (Option.some.inj value).symm

structure ScanSpec (N : FinNFA Scalar σ) (origin : Finset σ) (cap : Nat) (cells : List Cell)
    (old fresh : List (Finset σ)) (edges : List Edge) : Prop where
  keepsKeys : old <+: fresh
  unique : fresh.Nodup
  size : fresh.length ≤ max 2 cap
  steps : ∀ e ∈ edges, e.range ∈ cells ∧ fresh[e.target]? = some (N.post origin e.range.rep)
  covered : ∀ c ∈ cells, N.post origin c.rep ≠ ∅ → ∃ e ∈ edges, e.range = c

theorem scan_correct (N : FinNFA Scalar σ) (limits : Limits) (id : Nat) (origin : Finset σ)
    (cells : List Cell) (i : Nat) (old fresh : List (Finset σ)) (edges : List Edge)
    (unique : old.Nodup) (dead : old[0]? = some ∅) (allowed : old.length ≤ max 2 limits.cap)
    (done : scan N limits id origin cells i old = .ok (fresh,edges)) :
    ScanSpec N origin limits.cap cells old fresh edges := by
  induction cells generalizing i old fresh edges with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    exact ⟨⟨[],by simp⟩,unique,allowed,by simp,by simp⟩
  | cons c cs ih =>
    rw [scan] at done
    split at done
    · cases done
    · cases put : indexSubset limits.cap old (N.post origin c.rep) with
      | error rejected => simp [put] at done
      | ok pair =>
        obtain ⟨grown,target⟩ := pair
        have installed := index_subset_properties limits.cap old _ unique dead allowed grown target put
        cases run : scan N limits id origin cs (i+1) grown with
        | error rejected => simp [put,run] at done
        | ok result =>
          obtain ⟨all,more⟩ := result
          obtain ⟨same,es⟩ : all = fresh ∧ (if target = 0 then more else ⟨c,target⟩ :: more) = edges := by
            simpa only [put,run,Except.ok.injEq,Prod.mk.injEq] using done
          subst fresh
          subst edges
          have later := ih (i+1) grown all more installed.2.1
            (prefix_lookup installed.1 0 ∅ dead) installed.2.2.1 run
          refine ⟨installed.1.trans later.keepsKeys,later.unique,later.size,?_,?_⟩
          · intro edge present
            by_cases sink : target = 0
            · rw [ite_eq_left sink] at present
              exact ⟨List.mem_cons_of_mem _ (later.steps edge present).1,(later.steps edge present).2⟩
            · rw [ite_eq_right sink] at present
              rcases List.mem_cons.mp present with rfl | tail
              · exact ⟨List.mem_cons_self,prefix_lookup later.keepsKeys target _ installed.2.2.2.1⟩
              · exact ⟨List.mem_cons_of_mem _ (later.steps edge tail).1,(later.steps edge tail).2⟩
          · intro cell listed live
            rcases List.mem_cons.mp listed with rfl | tail
            · have keep : target ≠ 0 := fun z => live (installed.2.2.2.2.mp z)
              rw [ite_eq_right keep]
              exact ⟨⟨cell,target⟩,List.mem_cons_self,rfl⟩
            · obtain ⟨e,he,shape⟩ := later.covered cell tail live
              exact ⟨e,by split <;> simp [he],shape⟩

theorem lookup_correct (N : FinNFA Scalar σ) (labels : Labels N)
    (origin : Finset σ) (keys : List (Finset σ)) (edges : List Edge) (c : Scalar)
    (dead : keys[0]? = some ∅)
    (edgesExact : ∀ e ∈ edges, e.range ∈ cells (labels.outgoing origin) ∧
      keys[e.target]? = some (N.post origin e.range.rep))
    (cover : ∀ cell ∈ cells (labels.outgoing origin), N.post origin cell.rep ≠ ∅ →
      ∃ e ∈ edges, e.range = cell) :
    keys[lookup edges c]? = some (N.post origin c) := by
  unfold lookup
  cases hit : edges.find? (fun e => decide (e.range.Hits c)) with
  | some e =>
    have member := List.mem_of_find?_eq_some hit
    have hitRange : e.range.Hits c := of_decide_eq_true (List.find?_some (p := fun x : Edge => decide (x.range.Hits c)) hit)
    have source := (cell_source _ _).mp (edgesExact e member).1
    have uniform := labels.uniform origin e.range.rep c
      (window_uniform _ _ _ source.1 hitRange)
    exact uniform ▸ (edgesExact e member).2
  | none =>
    change keys[0]? = some (N.post origin c)
    by_cases live : ∃ label ∈ labels.outgoing origin, Reg.label label c = true
    · obtain ⟨cell,available,within⟩ := cells_cover _ _ live
      have same := labels.uniform origin cell.rep c
        (window_uniform _ _ _ ((cell_source _ _).mp available).1 within)
      by_cases gone : N.post origin c = ∅
      · exact gone.symm ▸ dead
      · obtain ⟨e,he,shape⟩ := cover cell available (fun z => gone (same.symm ▸ z))
        have here : e.range.Hits c := shape ▸ within
        exact False.elim ((List.find?_eq_none.mp hit) e he (decide_eq_true here))
    · exact (labels.absent origin c live).symm ▸ dead

structure TableSpec (N : FinNFA Scalar σ) (cap : Nat) (t : Table σ) : Prop where
  dead : t.keys[0]? = some ∅
  start : t.keys[t.start]? = some N.start
  unique : t.keys.Nodup
  size : t.keys.length ≤ max 2 cap
  filled : t.rows.length ≤ t.keys.length
  row : ∀ (i : Nat) (r : Row σ), t.rows[i]? = some r →
    t.keys[i]? = some r.members ∧ r.accepting = N.acceptSet r.members ∧
    ∀ c, t.keys[lookup r.edges c]? = some (N.post r.members c)

theorem initial_correct (N : FinNFA Scalar σ) (cap : Nat) : TableSpec N cap (initial N) := by
  have row (i : Nat) (r : Row σ) (listed : [emptyRow][i]? = some r) :
      i = 0 ∧ r = emptyRow := by
    cases i <;> simp_all
  have accept : N.acceptSet ∅ = false := by simp [FinNFA.acceptSet]
  have post (c : Scalar) : N.post ∅ c = ∅ := by simp [FinNFA.post]
  by_cases empty : N.start = ∅
  · rw [initial,ite_eq_left empty]
    refine ⟨rfl,empty.symm ▸ rfl,by simp,by simp,by simp,?_⟩
    intro i r listed
    obtain ⟨rfl,rfl⟩ := row i r listed
    exact ⟨rfl,accept.symm,fun c => (post c).symm ▸ rfl⟩
  · rw [initial,ite_eq_right empty]
    refine ⟨rfl,rfl,by simp [Ne.symm empty],by simp,by simp,?_⟩
    intro i r listed
    obtain ⟨rfl,rfl⟩ := row i r listed
    exact ⟨rfl,accept.symm,fun c => (post c).symm ▸ rfl⟩

theorem extend_row (N : FinNFA Scalar σ) (labels : Labels N) (cap : Nat)
    (old : Table σ) (prior : TableSpec N cap old) (origin : Finset σ)
    (head : old.keys[old.rows.length]? = some origin)
    (keys : List (Finset σ)) (edges : List Edge)
    (scanned : ScanSpec N origin cap (cells (labels.outgoing origin)) old.keys keys edges) :
    TableSpec N cap ⟨old.start,keys,old.rows ++ [⟨origin,N.acceptSet origin,edges⟩]⟩ := by
  have dead := prefix_lookup scanned.keepsKeys 0 ∅ prior.dead
  have count := RustDerivativeSearch.Fifo.get_index_lt head
  refine ⟨dead,prefix_lookup scanned.keepsKeys _ _ prior.start,scanned.unique,scanned.size,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]
    exact (Nat.succ_le_of_lt count).trans scanned.keepsKeys.length_le
  · intro i r listed
    change (old.rows ++ [⟨origin,N.acceptSet origin,edges⟩])[i]? = some r at listed
    by_cases earlier : i < old.rows.length
    · rw [List.getElem?_append_left earlier] at listed
      obtain ⟨mapped,accept,hops⟩ := prior.row i r listed
      exact ⟨prefix_lookup scanned.keepsKeys _ _ mapped,accept,
        fun c => prefix_lookup scanned.keepsKeys _ _ (hops c)⟩
    · have inRange := RustDerivativeSearch.Fifo.get_index_lt listed
      have last : i = old.rows.length := by
        simp only [List.length_append,List.length_singleton] at inRange
        omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at listed
      obtain rfl := (Option.some.inj listed).symm
      exact ⟨prefix_lookup scanned.keepsKeys _ _ head,rfl,
        fun c => lookup_correct N labels origin keys edges c dead scanned.steps scanned.covered⟩

theorem drive_correct (N : FinNFA Scalar σ) (labels : Labels N) (limits : Limits)
    (fuel : Nat) (old fresh : Table σ) (prior : TableSpec N limits.cap old)
    (success : drive N labels.outgoing limits fuel old = .ok fresh) :
    TableSpec N limits.cap fresh ∧ fresh.rows.length = fresh.keys.length := by
  induction fuel generalizing old fresh with
  | zero =>
    rw [drive] at success
    cases atHead : old.keys[old.rows.length]? with
    | none =>
      rw [atHead] at success
      obtain rfl := Except.ok.inj success
      exact ⟨prior,Nat.le_antisymm prior.filled (List.getElem?_eq_none_iff.mp atHead)⟩
    | some origin =>
      by_cases expired : limits.deadline ≤ limits.atHead old.rows.length
      · simp [atHead,expired] at success
      · simp [atHead,expired] at success
  | succ gas ih =>
    rw [drive] at success
    cases atHead : old.keys[old.rows.length]? with
    | none =>
      rw [atHead] at success
      obtain rfl := Except.ok.inj success
      exact ⟨prior,Nat.le_antisymm prior.filled (List.getElem?_eq_none_iff.mp atHead)⟩
    | some origin =>
      by_cases expired : limits.deadline ≤ limits.atHead old.rows.length
      · simp [atHead,expired] at success
      · simp only [atHead,ite_eq_right expired] at success
        cases checked : scan N limits old.rows.length origin (cells (labels.outgoing origin)) 0 old.keys with
          | error rejected => simp [checked] at success
          | ok result =>
            obtain ⟨newKeys,edges⟩ := result
            have spec := scan_correct N limits _ origin _ 0 old.keys newKeys edges
              prior.unique prior.dead prior.size checked
            exact ih _ _ (extend_row N labels limits.cap old prior origin atHead newKeys edges spec)
              (by simpa only [checked] using success)

def toMachine (t : Table σ) : Machine Scalar Nat where
  start := t.start
  step i c := ((t.rows[i]?).map (fun r => lookup r.edges c)).getD 0
  accept i := ((t.rows[i]?).map Row.accepting).getD false

theorem table_accepts (N : FinNFA Scalar σ) (t : Table σ) (cap : Nat)
    (spec : TableSpec N cap t) (complete : t.rows.length = t.keys.length) (word : List Scalar) :
    accepts (toMachine t) word = accepts N.toMachine word := by
  suffices h : ∀ i subset, t.keys[i]? = some subset →
      (toMachine t).accept ((toMachine t).runFrom i word) =
        N.acceptSet (N.toMachine.runFrom subset word) from h t.start N.start spec.start
  induction word with
  | nil =>
    intro i subset seen
    have there : i < t.rows.length := complete ▸ RustDerivativeSearch.Fifo.get_index_lt seen
    have atRow : t.rows[i]? = some t.rows[i] := List.getElem?_eq_getElem there
    obtain ⟨mapped,accepted,_⟩ := spec.row i _ atRow
    have same := Option.some.inj (mapped.symm.trans seen)
    simpa [toMachine,atRow,same] using accepted
  | cons c rest ih =>
    intro i subset seen
    have there : i < t.rows.length := complete ▸ RustDerivativeSearch.Fifo.get_index_lt seen
    have atRow : t.rows[i]? = some t.rows[i] := List.getElem?_eq_getElem there
    obtain ⟨mapped,_,step⟩ := spec.row i _ atRow
    have same := Option.some.inj (mapped.symm.trans seen)
    have saved := ih _ _ (step c)
    change (toMachine t).accept ((toMachine t).runFrom ((toMachine t).step i c) rest) =
      N.acceptSet (N.toMachine.runFrom (N.post subset c) rest)
    simpa only [toMachine,atRow,Option.map_some,Option.getD_some,same] using saved

theorem determinize_correct (N : FinNFA Scalar σ) (labels : Labels N) (limits : Limits)
    (fuel : Nat) (t : Table σ) (result : determinize N labels.outgoing limits fuel = .ok t) :
    t.keys.Nodup ∧ t.keys.length ≤ max 2 limits.cap ∧ t.rows.length = t.keys.length ∧
      ∀ word, accepts (toMachine t) word = accepts N.toMachine word := by
  obtain ⟨spec,filled⟩ := drive_correct N labels limits fuel (initial N) t
    (initial_correct N limits.cap) result
  exact ⟨spec.unique,spec.size,filled,table_accepts N t limits.cap spec filled⟩

section SufficientResources

variable [Fintype σ]

def EnoughTime (limits : Limits) : Prop :=
  (∀ id, id < Fintype.card (Finset σ) → limits.atHead id < limits.deadline) ∧
  (∀ id, id < Fintype.card (Finset σ) → ∀ cell, limits.atCell id cell < limits.deadline)

theorem index_subset_has_room (cap : Nat) (keys : List (Finset σ)) (key : Finset σ)
    (unique : keys.Nodup) (enough : Fintype.card (Finset σ) ≤ cap) :
    ∃ grown id, indexSubset cap keys key = .ok (grown,id) := by
  unfold indexSubset
  by_cases empty : key = ∅
  · exact ⟨keys,0,ite_eq_left empty⟩
  · rw [ite_eq_right empty]
    cases found : keys.findIdx? (fun other => decide (other = key)) with
    | some id => exact ⟨keys,id,rfl⟩
    | none =>
      have missing : key ∉ keys := by
        intro present
        have existsMatch := List.findIdx?_eq_some_of_exists (p := fun other => decide (other = key))
          ⟨key,present,decide_eq_true (rfl : key = key)⟩
        rw [found] at existsMatch
        cases existsMatch
      have nodup : (keys ++ [key]).Nodup := by
        apply List.nodup_append.mpr
        exact ⟨unique,List.nodup_singleton _,fun a ha b hb eq =>
          missing ((List.mem_singleton.mp hb) ▸ eq ▸ ha)⟩
      have size : (keys ++ [key]).length ≤ Fintype.card (Finset σ) := nodup.length_le_card
      have free : ¬ cap ≤ keys.length := by simp only [List.length_append,List.length_singleton] at size; omega
      exact ⟨keys ++ [key],keys.length,ite_eq_right free⟩

theorem scan_has_resources (N : FinNFA Scalar σ) (limits : Limits) (id : Nat) (origin : Finset σ)
    (ranges : List Cell) (offset : Nat) (old : List (Finset σ))
    (unique : old.Nodup) (dead : old[0]? = some ∅) (room : old.length ≤ max 2 limits.cap)
    (enough : Fintype.card (Finset σ) ≤ limits.cap) (onTime : ∀ k, limits.atCell id k < limits.deadline) :
    ∃ fresh edges, scan N limits id origin ranges offset old = .ok (fresh,edges) := by
  induction ranges generalizing offset old with
  | nil => exact ⟨old,[],rfl⟩
  | cons c rest ih =>
    obtain ⟨grown,target,put⟩ := index_subset_has_room limits.cap old (N.post origin c.rep) unique enough
    obtain ⟨continues,nodup,size,_,_⟩ := index_subset_properties limits.cap old _ unique dead room grown target put
    obtain ⟨fresh,edges,replay⟩ := ih (offset+1) grown nodup
      (prefix_lookup continues 0 ∅ dead) size
    refine ⟨fresh,if target = 0 then edges else ⟨c,target⟩ :: edges,?_⟩
    simp only [scan,ite_eq_right (Nat.not_le.mpr (onTime offset)),put,replay]

theorem drive_has_resources (N : FinNFA Scalar σ) (labels : Labels N) (limits : Limits)
    (fuel : Nat) (t : Table σ) (spec : TableSpec N limits.cap t)
    (enough : Fintype.card (Finset σ) ≤ limits.cap) (onTime : EnoughTime (σ := σ) limits)
    (budget : Fintype.card (Finset σ) ≤ t.rows.length + fuel) :
    ∃ result, drive N labels.outgoing limits fuel t = .ok result := by
  induction fuel generalizing t with
  | zero =>
    cases atHead : t.keys[t.rows.length]? with
    | none => exact ⟨t,by rw [drive,atHead]⟩
    | some origin =>
      have keysSize : t.keys.length ≤ Fintype.card (Finset σ) := spec.unique.length_le_card
      have inside := RustDerivativeSearch.Fifo.get_index_lt atHead
      omega
  | succ gas ih =>
    cases atHead : t.keys[t.rows.length]? with
    | none => exact ⟨t,by rw [drive,atHead]⟩
    | some origin =>
      have keysSize : t.keys.length ≤ Fintype.card (Finset σ) := spec.unique.length_le_card
      have headSize := (RustDerivativeSearch.Fifo.get_index_lt atHead).trans_le keysSize
      obtain ⟨keys,edges,scanned⟩ := scan_has_resources N limits _ origin (cells (labels.outgoing origin))
        0 t.keys spec.unique spec.dead spec.size enough (onTime.2 _ headSize)
      let next : Table σ := ⟨t.start,keys,t.rows ++ [⟨origin,N.acceptSet origin,edges⟩]⟩
      have nextSpec : TableSpec N limits.cap next := extend_row N labels limits.cap t spec origin atHead keys edges
        (scan_correct N limits _ origin _ 0 t.keys keys edges spec.unique spec.dead spec.size scanned)
      have nextBudget : Fintype.card (Finset σ) ≤ next.rows.length + gas := by
        simp only [next,List.length_append,List.length_singleton]
        omega
      obtain ⟨result,done⟩ := ih next nextSpec nextBudget
      exact ⟨result,by simpa only [drive,atHead,ite_eq_right (Nat.not_le.mpr (onTime.1 _ headSize)),
        scanned] using done⟩

theorem determinize_has_resources (N : FinNFA Scalar σ) (labels : Labels N) (limits : Limits)
    (fuel : Nat) (enough : Fintype.card (Finset σ) ≤ limits.cap)
    (budget : Fintype.card (Finset σ) ≤ fuel) (onTime : EnoughTime (σ := σ) limits) :
    ∃ result, determinize N labels.outgoing limits fuel = .ok result :=
  drive_has_resources N labels limits fuel (initial N) (initial_correct N limits.cap)
    enough onTime (by omega)

end SufficientResources

open RustNfaArena RustPreparedNfa RustAntichainInclusion

def selectedLabels (nfa : Nfa) (s : Finset (Fin nfa.states.length)) : List (List Interval) :=
  (s.sort (· ≤ ·)).flatMap (fun q => nfa.states[q.val].transitions.map (fun e => e.label.val))

private theorem labels_at_valid_rows (nfa : Nfa) (keys : List (Fin nfa.states.length)) :
    RustNfaOutgoing.selectedRows nfa.states (keys.map Fin.val) =
      some (keys.map (fun id => nfa.states[id.val])) := by
  induction keys with
  | nil => rfl
  | cons id tail ih =>
    have stored : readState nfa.states id.val = some nfa.states[id.val] := List.getElem?_eq_getElem id.isLt
    simp [RustNfaOutgoing.selectedRows,stored,ih]

theorem selected_labels_exact (nfa : Nfa) (s : Finset (Fin nfa.states.length)) :
    (RustNfaOutgoing.outgoing nfa ((s.sort (· ≤ ·)).map Fin.val)).map
      (List.map (·.val)) = some (selectedLabels nfa s) := by
  rw [RustNfaOutgoing.outgoing,labels_at_valid_rows]
  simp [RustNfaOutgoing.labels,selectedLabels,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]

private theorem selected_edge (nfa : Nfa) {s : Finset (Fin nfa.states.length)}
    {q : Fin nfa.states.length} (member : q ∈ s) (edge : Transition)
    (listed : edge ∈ nfa.states[q.val].transitions) : edge.label.val ∈ selectedLabels nfa s :=
  List.mem_flatMap.mpr ⟨q,(Finset.mem_sort _).mpr member,List.mem_map.mpr ⟨edge,listed,rfl⟩⟩

private theorem prepared_step_local {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (s : Finset (Fin nfa.states.length)) (q : Fin nfa.states.length) (member : q ∈ s)
    (c d : Scalar) (same : ∀ l ∈ selectedLabels nfa s, Reg.label l c = Reg.label l d) :
    (preparedMachine nfa).step q c = (preparedMachine nfa).step q d := by
  let graph := (interpret nfa wf).toMathlib
  have letters : graph.step q (some c) = graph.step q (some d) := by
    ext r
    change (interpret nfa wf).edge q (some c) r = true ↔
      (interpret nfa wf).edge q (some d) r = true
    rw [interpret_edge_iff,interpret_edge_iff]
    simp only [StoredEdge]
    constructor
    · rintro ⟨t,ht,target,interval⟩
      exact ⟨t,ht,target,(label_hit d _).mp ((same _ (selected_edge nfa member t ht)) ▸
        (label_hit c _).mpr interval)⟩
    · rintro ⟨t,ht,target,interval⟩
      exact ⟨t,ht,target,(label_hit c _).mp ((same _ (selected_edge nfa member t ht)).symm ▸
        (label_hit d _).mpr interval)⟩
  ext r
  change r ∈ decode (deltaOf nfa c q) ↔ r ∈ decode (deltaOf nfa d q)
  rw [deltaOf_correct wf,deltaOf_correct wf]
  change r ∈ graph.εClosure (graph.step q (some c)) ↔ r ∈ graph.εClosure (graph.step q (some d))
  rw [letters]

def sourceLabelsFor {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa) :
    Labels (preparedMachine nfa) where
  outgoing := selectedLabels nfa
  uniform := by
    intro s c d same
    ext r
    simp only [FinNFA.post,Finset.mem_biUnion]
    exact ⟨fun ⟨q,hq,hit⟩ => ⟨q,hq,prepared_step_local wf s q hq c d same ▸ hit⟩,
      fun ⟨q,hq,hit⟩ => ⟨q,hq,(prepared_step_local wf s q hq c d same).symm ▸ hit⟩⟩
  absent := by
    intro s c noLive
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hit
    obtain ⟨q,hq,step⟩ := Finset.mem_biUnion.mp hit
    have closure := (deltaOf_correct wf c q r).mp step
    rw [εNFA.mem_εClosure_iff_exists] at closure
    obtain ⟨target,direct,_⟩ := closure
    obtain ⟨e,listed,_,matching⟩ := (interpret_edge_iff wf q target (some c)).mp direct
    exact noLive ⟨e.label.val,selected_edge nfa hq e listed,(label_hit c _).mpr matching⟩

theorem numeric_dfa_correct {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (limits : Limits) (fuel : Nat) (t : Table (Fin nfa.states.length))
    (result : determinize (preparedMachine nfa) (selectedLabels nfa) limits fuel = .ok t) :
    TableSpec (preparedMachine nfa) limits.cap t ∧ t.rows.length = t.keys.length ∧
      ∀ word, accepts (toMachine t) word = accepts (preparedMachine nfa).toMachine word := by
  obtain ⟨spec,filled⟩ := drive_correct (preparedMachine nfa) (sourceLabelsFor wf) limits fuel _ t
    (initial_correct (preparedMachine nfa) limits.cap) result
  exact ⟨spec,filled,table_accepts _ t limits.cap spec filled⟩

theorem source_determinize_has_resources {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (limits : Limits) (fuel : Nat) (enough : Fintype.card (Finset (Fin nfa.states.length)) ≤ limits.cap)
    (budget : Fintype.card (Finset (Fin nfa.states.length)) ≤ fuel)
    (onTime : EnoughTime (σ := Fin nfa.states.length) limits) :
    ∃ result, determinize (preparedMachine nfa) (selectedLabels nfa) limits fuel = .ok result :=
  determinize_has_resources (preparedMachine nfa) (sourceLabelsFor wf) limits fuel enough budget onTime

namespace Controls

def letterA : Scalar := ⟨97,by decide⟩

def letterB : Scalar := ⟨98,by decide⟩

def oneA : FinNFA Scalar Bool :=
  ⟨{false},fun state c => if state = false ∧ c = letterA then {true} else ∅,id⟩

def noStart : FinNFA Scalar Bool := {oneA with start := ∅}

def alphabet (subset : Finset Bool) : List (List Interval) :=
  if false ∈ subset then [[⟨97,97⟩]] else []

def free (cap : Nat) : Limits := ⟨cap,1,fun _ => 0,fun _ _ => 0⟩

def inspect (input : Except Stop (Table Bool)) : Except Stop (Nat × Nat × Bool × Bool × Nat) :=
  match input with
  | .error e => .error e
  | .ok t => .ok (t.start,t.rows.length,accepts (toMachine t) [],accepts (toMachine t) [letterA],
      (toMachine t).step t.start letterB)

private theorem a_cells : cells (alphabet ({false} : Finset Bool)) = [⟨letterA,98⟩] := by
  have raw : RustIntervals.boundaries [[⟨97,97⟩]] = ([97,98,0xD800,0xE000] : List Nat).toFinset := by
    ext value
    simp [RustIntervals.boundaries,RustIntervals.rawBoundaries,or_assoc,or_comm,or_left_comm]
  have ordered : Boundaries [[⟨97,97⟩]] = [97,98,0xD800,0xE000] := by
    rw [Boundaries,raw]
    exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
  change cells [[⟨97,97⟩]] = _
  simp only [cells,ordered]
  rfl

private theorem no_cells : cells (alphabet ({true} : Finset Bool)) = [] := by
  change cells [] = []
  simp [cells]

theorem reserved_dead_and_omitted_char :
    inspect (determinize oneA alphabet (free 3) 3) = .ok (1,3,false,true,0) := by
  simp [determinize,initial,oneA,drive,scan,indexSubset,List.findIdx?_cons,Finset.empty_ne_singleton,free,a_cells,no_cells,FinNFA.post,
    inspect,Machine.accepts,Machine.run,Machine.runFrom,toMachine,lookup,Cell.Hits,letterA,letterB,
    FinNFA.acceptSet,emptyRow]

theorem dead_only_empty_start :
    inspect (determinize noStart alphabet (free 0) 0) = .ok (0,1,false,false,0) := rfl

theorem cap_rejects_first_new_subset :
    inspect (determinize oneA alphabet (free 2) 3) = .error .stateLimit := by
  simp [determinize,initial,oneA,drive,scan,indexSubset,List.findIdx?_cons,Finset.empty_ne_singleton,free,a_cells,FinNFA.post,letterA,inspect]

theorem timed_out_at_first_cell :
    inspect (determinize oneA alphabet {(free 3) with atCell := fun _ _ => 1} 3) = .error .timeout := by
  simp [determinize,initial,oneA,drive,scan,free,a_cells,inspect]

end Controls

end RegexRel.RustDeterminize
