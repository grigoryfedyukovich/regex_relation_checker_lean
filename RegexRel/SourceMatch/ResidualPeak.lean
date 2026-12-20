module

public import RegexRel.SourceMatch.ResidualInvariant

/-!
All actual prefixes have a reachable header (or terminal result) with
exactly the charged count. The state vector and both tables grow by
appending, and the private recursive memo retains every solved query.
Census counts occupied entries. No assumption about a bucket load factor
or allocator slack enters this measure.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open RustResidualMatch (Model)
open RustResidualCache (Entry)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD1MirCallKeyBudget (Retains retains_self retains_trans retained_rows_le)

variable {K J V : Type} [DecidableEq J] {m : Model K} {inner : Key K} {outer : Key EdgeKey}
  {ops : PrivateMemo m (Memo J V)} {cap : Nat} {s t u : State K} {a b d : Memo J V}
  {rule : Rule ops} {word : List Scalar}

structure Growth (hash : J → UInt64) (s : State K) (a : Memo J V) (t : State K) (b : Memo J V) : Prop where
  states : s.store.states <+: t.store.states
  ids : s.store.ids.toList <+: t.store.ids.toList
  edges : s.outer.toList <+: t.outer.toList
  memo : Retains hash a b

theorem Growth.refl (hash : J → UInt64) (s : State K) (a : Memo J V) :
    Growth hash s a s a :=
  ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,retains_self hash a⟩

theorem Growth.trans {hash : J → UInt64} (ab : Growth hash s a t b) (bc : Growth hash t b u d) :
    Growth hash s a u d :=
  ⟨ab.states.trans bc.states,ab.ids.trans bc.ids,ab.edges.trans bc.edges,retains_trans ab.memo bc.memo⟩

theorem push_prefix (k : Key K) (rows : Rows K) (key : K) (n : Nat) :
    rows.toList <+: (k.put rows key n).toList := by
  rw [Key.put,Array.toList_push]
  exact List.prefix_append ..

theorem Action.growth {move : Move K (Memo J V)} {c : Scalar}
    (act : Action inner outer ops cap s a c move) (ok : Safe inner outer rule cap s a) :
    Growth rule.hash s a move.after move.memo := by
  cases act with
  | hit =>
    exact ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,retains_self ..⟩
  | refuse _ found solved =>
    exact ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,(ok.resolved found solved).2.2⟩
  | share _ found solved =>
    exact ⟨List.prefix_refl _,List.prefix_refl _,push_prefix ..,(ok.resolved found solved).2.2⟩
  | fresh _ found solved =>
    exact ⟨List.prefix_append ..,push_prefix ..,push_prefix ..,(ok.resolved found solved).2.2⟩

theorem History.preserves [DecidableEq K]
    (hist : History inner outer ops cap s a word t b) (ok : Safe inner outer rule cap s a) :
    Safe inner outer rule cap t b ∧ Growth rule.hash s a t b := by
  induction hist with
  | nil => exact ⟨ok,Growth.refl ..⟩
  | cons step _ ih =>
    obtain ⟨safe,growth⟩ := ih (step.safe ok)
    exact ⟨safe,(step.growth ok).trans growth⟩

omit [DecidableEq J] in
theorem History.cut (hist : History inner outer ops cap s a word t b)
    (n : Nat) (within : n ≤ word.length) :
    ∃ u d, History inner outer ops cap s a (word.take n) u d ∧
      History inner outer ops cap u d (word.drop n) t b := by
  induction hist generalizing n with
  | nil =>
    simp only [List.take_nil,List.drop_nil]
    exact ⟨_,_,.nil ..,.nil ..⟩
  | cons step suffix ih =>
    cases n with
    | zero => exact ⟨_,_,.nil ..,.cons step suffix⟩
    | succ i =>
      obtain ⟨u,d,p,q⟩ := ih i (Nat.le_of_succ_le_succ within)
      exact ⟨u,d,.cons step p,q⟩

def occupancy (s : State K) (a : Memo J V) : Nat :=
  s.store.states.length + s.store.ids.size + s.outer.size + a.length

theorem Growth.le {hash : J → UInt64} (g : Growth hash s a t b) :
    occupancy s a ≤ occupancy t b := by
  have ids := g.ids.length_le
  have edges := g.edges.length_le
  simp only [Array.length_toList] at ids edges
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add g.states.length_le ids) edges)
    (retained_rows_le g.memo)

theorem Safe.ceiling (ok : Safe inner outer rule cap s a) (bound : Nat) (maxMemo : a.length ≤ bound) :
    occupancy s a ≤ 2 * min (max 1 cap) (s.generated + 1) + s.generated + bound := by
  have paired := ok.paired
  have connected := ok.connected
  have cost := ok.cost
  have limit := ok.bound
  unfold occupancy
  omega

theorem History.peaks [DecidableEq K] (hist : History inner outer ops cap s a word t b)
    (ok : Safe inner outer rule cap s a) (n : Nat) (within : n ≤ word.length) :
    ∃ u d, History inner outer ops cap s a (word.take n) u d ∧
      History inner outer ops cap u d (word.drop n) t b ∧ u.generated = s.generated + n ∧
      Safe inner outer rule cap u d ∧ Growth rule.hash u d t b ∧ occupancy u d ≤ occupancy t b := by
  obtain ⟨u,d,before,after⟩ := hist.cut n within
  have live := (before.preserves ok).1
  have retained := (after.preserves live).2
  refine ⟨u,d,before,after,?_,live,retained,retained.le⟩
  rw [before.count,List.length_take,Nat.min_eq_left within]

end RegexRel.SourceMatch.Residual
