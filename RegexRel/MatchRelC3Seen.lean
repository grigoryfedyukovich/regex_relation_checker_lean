module

public import RegexRel.MatchRelC3TimedRefinement
public import RegexRel.RustResidualCache

@[expose] public section
namespace RegexRel.MatchRelC3Seen

open RustNfaMatch (Key)
open RustResidualCache (Entry lookup)

/-- The captured calls use the whole successor vector for lookup and insert.
    Rust's insertion flag is available to the decoder, which discards it. -/
structure Calls (T : Type) where
  new : T
  contains : T → Key → Bool
  len : T → Nat
  cloneKey : Key → Key
  insert : T → Key → Bool × T

structure Laws {T : Type} (calls : Calls T) where
  project : T → Finset Key
  valid : T → Prop
  newValid : valid calls.new
  newExact : project calls.new = ∅
  containsExact : ∀ s, valid s → ∀ key, calls.contains s key = decide (key ∈ project s)
  lenExact : ∀ s, valid s → calls.len s = (project s).card
  cloneExact : ∀ key, calls.cloneKey key = key
  insertExact : ∀ s, valid s → ∀ key,
    let out := calls.insert s key
    valid out.2 ∧ project out.2 = insert key (project s) ∧ out.1 = decide (key ∉ project s)

def seed {T : Type} (calls : Calls T) (key : Key) : T :=
  (calls.insert calls.new (calls.cloneKey key)).2

theorem seed_exact {T : Type} (calls : Calls T) (laws : Laws calls) (key : Key) :
    laws.valid (seed calls key) ∧ laws.project (seed calls key) = {key} := by
  have inserted := laws.insertExact calls.new laws.newValid key
  rw [laws.newExact] at inserted
  rw [seed, laws.cloneExact]
  exact ⟨inserted.1, inserted.2.1⟩

abbrev Bucket := List (Entry Key Unit)

def bucketProject (rows : Bucket) : Finset Key := (rows.map Entry.key).toFinset

def BucketValid (hash : Key → UInt64) (rows : Bucket) : Prop :=
  (rows.map Entry.key).Nodup ∧ ∀ row ∈ rows, row.bucket = hash row.key

theorem bucket_hit (hash : Key → UInt64) (rows : Bucket)
    (keys : ∀ row ∈ rows, row.bucket = hash row.key) (key : Key) :
    (lookup hash key rows).isSome = decide (key ∈ bucketProject rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have stamp := keys row List.mem_cons_self
    have tail := ih (fun item found => keys item (List.mem_cons_of_mem _ found))
    by_cases same : row.key = key
    · simp [lookup, stamp, same, bucketProject]
    · simp [lookup, same, Ne.symm same, bucketProject, tail]

def bucketCalls (hash : Key → UInt64) : Calls Bucket where
  new := []
  contains := fun rows key => (lookup hash key rows).isSome
  len := List.length
  cloneKey := id
  insert := fun rows key =>
    if (lookup hash key rows).isSome then (false, rows)
    else (true, ⟨hash key, key, ()⟩ :: rows)

def bucketLaws (hash : Key → UInt64) : Laws (bucketCalls hash) where
  project := bucketProject
  valid := BucketValid hash
  newValid := by simp [bucketCalls, BucketValid]
  newExact := rfl
  containsExact := fun rows valid key => bucket_hit hash rows valid.2 key
  lenExact := by
    intro rows valid
    change rows.length = (rows.map Entry.key).toFinset.card
    rw [List.toFinset_card_of_nodup valid.1, List.length_map]
  cloneExact := fun _ => rfl
  insertExact := by
    intro rows valid key
    dsimp only [bucketCalls]
    rw [bucket_hit hash rows valid.2 key]
    by_cases found : key ∈ bucketProject rows
    · simp only [found, decide_true, ite_true, not_true_eq_false, decide_false]
      exact ⟨valid, (Finset.insert_eq_of_mem found).symm, trivial⟩
    · have missing : key ∉ rows.map Entry.key := by simpa only [bucketProject, List.mem_toFinset] using found
      simp only [found, decide_false, Bool.false_eq_true, ite_false, not_false_eq_true, decide_true]
      refine ⟨⟨List.nodup_cons.mpr ⟨missing, valid.1⟩, ?_⟩, ?_, trivial⟩
      · intro row member
        rcases List.mem_cons.mp member with rfl | old
        · rfl
        · exact valid.2 row old
      · simp [bucketProject]

end RegexRel.MatchRelC3Seen
