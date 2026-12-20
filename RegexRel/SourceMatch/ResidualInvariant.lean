module

public import RegexRel.SourceMatch.ResidualHistory

/-!
Storage invariants at charged steps. Both hash maps have unique keys,
coherent tags, and an exact read-back of every stored value, including
after arbitrary collisions. State 0 is allocated even at a zero cap.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open RustResidualMatch (Model)
open RustResidualCache (Entry)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD1MirCallKeyBudget (Retains retains_self retains_trans retained_rows_le)

variable {K J V : Type}

structure Key.Clean (inner : Key K) (rows : Rows K) : Prop where
  unique : (rows.toList.map Entry.key).Nodup
  read : ∀ row ∈ rows.toList, row.bucket = inner.tag row.key ∧
    inner.get rows row.key = some row.value

theorem Key.clean_empty (k : Key K) : k.Clean #[] :=
  ⟨List.nodup_nil, fun _ h => nomatch h⟩

theorem Key.Clean.insert [DecidableEq K] {k : Key K} {rows : Rows K} {a : K}
    (ok : k.Clean rows) (fresh : k.get rows a = none) (value : Nat) :
    k.Clean (k.put rows a value) := by
  have neq (row : Entry K Nat) (mem : row ∈ rows.toList) : row.key ≠ a := by
    rintro rfl
    rw [(ok.read row mem).2] at fresh
    cases fresh
  constructor
  · simp only [Key.put,Array.toList_push,List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨ok.unique,by simp,?_⟩
    intro x mem y h
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp h
    exact neq row hr
  · intro row mem
    rw [Key.put_get]
    simp only [Key.put,Array.toList_push,List.mem_append,List.mem_singleton] at mem
    rcases mem with h | rfl
    · rw [ite_eq_right (neq row h)]
      exact ok.read row h
    · exact ⟨rfl,ite_eq_left rfl⟩

theorem Key.size_put (k : Key K) (rows : Rows K) (a : K) (value : Nat) :
    (k.put rows a value).size = rows.size + 1 := Array.size_push _

abbrev Memo (J V : Type) := List (Entry J V)

variable [DecidableEq J] {m : Model K} {inner : Key K} {outer : Key EdgeKey}
  {ops : PrivateMemo m (Memo J V)} {cap : Nat} {s t : State K} {a b : Memo J V}

structure Rule (ops : PrivateMemo m (Memo J V)) where
  good : K → Prop
  hash : J → UInt64
  preserve : ∀ key c, good key → good (m.step key c)
  retain : ∀ memo key c, good key → Retains hash memo (ops.resolve memo key c).2

structure Safe (inner : Key K) (outer : Key EdgeKey) (rule : Rule ops) (cap : Nat)
    (s : State K) (a : Memo J V) : Prop where
  ids : inner.Clean s.store.ids
  edges : outer.Clean s.outer
  paired : s.store.ids.size = s.store.states.length
  bound : s.store.states.length ≤ max 1 cap
  connected : s.store.states.length ≤ s.outer.size + 1
  cost : s.outer.size ≤ s.generated
  keys : ∀ key ∈ s.store.states, rule.good key
  valid : ops.Valid a

def seed (worker : Worker) (inner : Key K) (start : K) : State K :=
  twoSeed worker inner.operations #[] #[] (fun a => [a]) start

theorem seed_eq (worker : Worker) (inner : Key K) (start : K) :
    seed worker inner start = ⟨⟨inner.put #[] start 0,[start]⟩,0,#[],0⟩ := by
  cases worker <;> rfl

variable {rule : Rule ops}

theorem safe_seed [DecidableEq K] (worker : Worker) (inner : Key K) (outer : Key EdgeKey)
    (rule : Rule ops) (cap : Nat) (start : K) (normal : rule.good start) (valid : ops.Valid a) :
    Safe inner outer rule cap (seed worker inner start) a := by
  rw [seed_eq]
  refine ⟨inner.clean_empty.insert (inner.empty start) 0,outer.clean_empty,rfl,
    Nat.le_max_left ..,Nat.le_refl 1,Nat.le_refl 0,?_,valid⟩
  simpa using normal

theorem Safe.resolved {key next : K} {c : Scalar} (ok : Safe inner outer rule cap s a)
    (found : s.store.states[s.current]? = some key) (solved : ops.resolve a key c = (next,b)) :
    rule.good next ∧ ops.Valid b ∧ Retains rule.hash a b := by
  have good := ok.keys key (List.mem_of_getElem? found)
  have result := ops.exact a key c ok.valid
  have kept := rule.retain a key c good
  rw [solved] at result kept
  change next = _ ∧ _ at result
  exact ⟨result.1.symm ▸ rule.preserve key c good,result.2,kept⟩

theorem Action.safe [DecidableEq K] {move : Move K (Memo J V)} {c : Scalar}
    (act : Action inner outer ops cap s a c move) (ok : Safe inner outer rule cap s a) :
    Safe inner outer rule cap move.after move.memo := by
  cases act with
  | hit =>
    exact ⟨ok.ids,ok.edges,ok.paired,ok.bound,ok.connected,Nat.le.step ok.cost,ok.keys,ok.valid⟩
  | refuse _ found solved =>
    exact ⟨ok.ids,ok.edges,ok.paired,ok.bound,ok.connected,Nat.le.step ok.cost,ok.keys,
      (ok.resolved found solved).2.1⟩
  | share miss found solved =>
    refine ⟨ok.ids,ok.edges.insert miss _,ok.paired,ok.bound,?_,?_,ok.keys,
      (ok.resolved found solved).2.1⟩
    · simp only [addEdge,charge,Key.size_put]
      exact Nat.le.step ok.connected
    · simp only [addEdge,charge,Key.size_put]
      exact Nat.succ_le_succ ok.cost
  | fresh miss found solved absent room =>
    obtain ⟨nextGood,valid,_⟩ := ok.resolved found solved
    refine ⟨ok.ids.insert absent _,ok.edges.insert miss _,?_,?_,?_,?_,?_,valid⟩
    · simp [installFresh,addEdge,charge,Key.size_put,ok.paired]
    · simp only [installFresh,addEdge,charge,List.length_append,List.length_singleton]
      exact Nat.le_trans room (Nat.le_max_right ..)
    · simp only [installFresh,addEdge,charge,Key.size_put,List.length_append,List.length_singleton]
      exact Nat.succ_le_succ ok.connected
    · simp only [installFresh,addEdge,charge,Key.size_put]
      exact Nat.succ_le_succ ok.cost
    · intro key mem
      simp only [installFresh,addEdge,charge,List.mem_append,List.mem_singleton] at mem
      rcases mem with known | rfl
      · exact ok.keys key known
      · exact nextGood

end RegexRel.SourceMatch.Residual
