module

public import RegexRel.SourceMatch.AntiExecute

/-!
# Stable state IDs and exact size of the Antimirov frontier

The comparison vector is constructed independently by appending each
first occurrence, in scalar order, up to the installed prefix. It does
not retain rejected candidates. Even on timeout and limit exits, vector
order and the charge for a failed installation are recoverable.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open RustResidualMatch
open RustDerivativeSearch (Limits)
open RustAntimirovSearch (NormalForm sourceForm lazyVector_eq)
open RustLinearForm (Canonical canonical_form)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)
open MatchSource (Samples limits)
open MatchCLI (Request)

section
variable {K : Type} [DecidableEq K]

def pushNew (keys : List K) (key : K) : List K :=
  if key ∈ keys then keys else keys ++ [key]

def ordered (m : Model K) : List K → K → List Scalar → List K
  | keys, _, [] => keys
  | keys, key, c :: cs =>
    let next := m.step key c
    ordered m (pushNew keys next) next cs

theorem intern_order (keys : List K) (k : K) (cap i : Nat) (out : List K)
    (ok : intern keys k cap = some (i,out)) : out = pushNew keys k := by
  cases f : findState keys k with
  | none =>
    have absent := (findState_miss _ _).mp f
    by_cases denied : cap ≤ keys.length
    · simp [intern,f,denied] at ok
    · simp only [intern,f,denied,ite_false,Option.some.injEq,Prod.mk.injEq] at ok
      rw [pushNew,ite_eq_right absent,ok.2]
  | some id =>
    have old := List.mem_iff_getElem?.mpr ⟨id,findState_hits _ _ _ f⟩
    simp only [intern,f,Option.some.injEq,Prod.mk.injEq] at ok
    rw [pushNew,ite_eq_left old,ok.2]

theorem advance_order (m : Model K) (s t : State K) (key : K) (c : Scalar) (cap : Nat)
    (good : Good m s) (here : keyAt s s.current = some key)
    (ran : advance m cap s c = some t) :
    t.states = pushNew s.states (m.step key c) := by
  have found := ((advances m cap s key c good here).2 t ran).2.1
  unfold advance at ran
  cases hit : lookup s.current c s.cache with
  | some id =>
    simp only [hit,Option.some.injEq] at ran
    subst t
    have old : m.step key c ∈ s.states := List.mem_iff_getElem?.mpr ⟨id,found⟩
    rw [pushNew,ite_eq_left old]
  | none =>
    cases assigned : intern s.states (m.step key c) cap with
    | none => simp [hit,here,assigned] at ran
    | some pair =>
      obtain ⟨id,states⟩ := pair
      simp [hit,here,assigned] at ran
      subst t
      exact intern_order _ _ _ _ _ assigned

theorem walk_order (m : Model K) (lim : Limits) (s : State K) (key : K)
    (word : List Scalar) (good : Good m s) (here : keyAt s s.current = some key) :
    let out := walk m lim word s
    ∃ n ≤ word.length, out.after.generated = s.generated + n + out.stop.TriedExtra ∧
      out.after.states = ordered m s.states key (word.take n) := by
  induction word generalizing key s with
  | nil =>
    simp only [walk,finish,here]
    exact ⟨0,le_rfl,rfl,rfl⟩
  | cons c cs ih =>
    let charged := {s with generated := s.generated + 1}
    have current : keyAt charged charged.current = some key := here
    rw [walk]
    split
    · exact ⟨0,Nat.zero_le _,rfl,rfl⟩
    · dsimp only
      cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
      | none => exact ⟨0,Nat.zero_le _,rfl,rfl⟩
      | some t =>
        obtain ⟨safe,next,_,count⟩ := (advances m lim.maxStates charged key c good current).2 t moved
        have installed := advance_order m charged t key c lim.maxStates good current moved
        have gen : t.generated = s.generated + 1 := count
        simp only [next]
        split
        · simp only [finish,next]
          exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),gen,installed⟩
        · obtain ⟨n,bound,steps,arr⟩ := ih t _ safe next
          refine ⟨n+1,Nat.succ_le_succ bound,by omega,?_⟩
          rw [arr,installed,List.take_succ_cons,ordered]

theorem ordered_members (m : Model K) (keys : List K) (key : K) (w : List Scalar)
    (present : key ∈ keys) :
    (ordered m keys key w).toFinset = keys.toFinset ∪ (prefixes m key w).toFinset := by
  induction w generalizing keys key with
  | nil => simp [ordered,prefixes,present]
  | cons c cs ih =>
    have next : m.step key c ∈ pushNew keys (m.step key c) := by
      unfold pushNew
      split
      · assumption
      · simp
    rw [ordered,ih _ _ next,prefixes]
    have seen := List.mem_toFinset.mpr (prefixes_seed m (m.step key c) cs)
    have was := List.mem_toFinset.mpr present
    have add : (pushNew keys (m.step key c)).toFinset = insert (m.step key c) keys.toFinset := by
      unfold pushNew
      split
      next h => exact (Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)).symm
      next => ext k; simp [or_comm]
    rw [add,List.toFinset_cons,Finset.insert_union,
      Finset.insert_eq_of_mem (Finset.mem_union_right _ seen)]
    rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left _ was)]

end

theorem step_canonical (key : NormalForm) (c : Scalar) :
    Canonical (antimirov.step key c).val := by
  change Canonical (RustAntimirovSearch.lazyVector c key)
  rw [lazyVector_eq]
  exact canonical_form _

theorem source_canonical (e : Expr) : Canonical (sourceForm e).val :=
  canonical_form _

theorem prefix_canonical (key : NormalForm) (word : List Scalar)
    (valid : Canonical key.val) (k : NormalForm) (member : k ∈ prefixes antimirov key word) :
    Canonical k.val := by
  induction word generalizing key with
  | nil => simp only [prefixes,List.mem_singleton] at member; exact member.symm ▸ valid
  | cons c cs ih =>
    rw [prefixes,List.mem_cons] at member
    rcases member with rfl | later
    · exact valid
    · exact ih _ (step_canonical key c) later

def inventory (e : Expr) (s : String) (n : Nat) : List NormalForm :=
  ordered antimirov [sourceForm e] (sourceForm e) ((sourceWord s).take n)

theorem inventory_exact (e : Expr) (s : String) (n : Nat) :
    (inventory e s n).toFinset =
      (prefixes antimirov (sourceForm e) ((sourceWord s).take n)).toFinset := by
  let word := (sourceWord s).take n
  have root := prefixes_seed antimirov (sourceForm e) word
  rw [inventory,ordered_members _ _ _ _ List.mem_cons_self]
  simp [word] at root
  simp [root]

theorem inventory_canonical (e : Expr) (s : String) (n : Nat) (key : NormalForm)
    (present : key ∈ inventory e s n) : Canonical key.val := by
  have member := List.mem_toFinset.mpr present
  rw [inventory_exact] at member
  exact prefix_canonical _ _ (source_canonical e) key (List.mem_toFinset.mp member)

theorem frontier_order (samples : Samples) (e : Expr) (s : String) (q : Request) :
    let r := report samples e s q
    ∃ n ≤ s.length, r.after.generated = n + r.stop.TriedExtra ∧
      r.after.states = inventory e s n ∧ r.after.states.Nodup ∧
      r.after.states.length = (prefixes antimirov (sourceForm e) ((sourceWord s).take n)).toFinset.card ∧
      ∀ key ∈ r.after.states, Canonical key.val := by
  let lim := limits q.cap q.deadline samples
  let key := sourceForm e
  have distinct := (walk_contract antimirov lim (seed key) key (sourceWord s) (start_good _ _) rfl).nodup
  obtain ⟨n,within,gen,order⟩ :=
    walk_order antimirov lim (seed key) key (sourceWord s) (start_good _ _) rfl
  rw [MatchSubjectIdentity.source_length] at within
  have steps : (report samples e s q).after.generated = n + (report samples e s q).stop.TriedExtra :=
    by rw [show (seed key).generated = 0 from rfl,Nat.zero_add] at gen; exact gen
  have arr : (report samples e s q).after.states = inventory e s n := order
  refine ⟨n,within,steps,arr,distinct,?_,?_⟩
  · rw [← inventory_exact,← arr]
    exact (List.toFinset_card_of_nodup distinct).symm
  · rw [arr]
    exact inventory_canonical e s n

end RegexRel.SourceMatch.Anti
