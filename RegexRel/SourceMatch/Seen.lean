module

public import RegexRel.MatchRelC3SeenWorker
public import RegexRel.MatchRelD1Hash
public import RegexRel.MatchRelA4ArrayReach

/-!
# A growing hash collection for the NFA worker

This is an executable witness to the external Rust HashSet contract. The
library may choose a different hash function, growth policy and representation.
Logical capacity is distinct from the worker's state limit. Bucket tags are
recomputed when the table grows, including for unequal keys that collide.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Seen

open RustNfaMatch (Key)
open MatchRelC3Seen (Calls Laws Bucket BucketValid bucketProject bucket_hit retain seed)
open RustResidualCache (Entry lookup)
open MatchRelC3Timed (pinnedWorker)

abbrev Hash := Key → UInt64

structure Table where
  capacity : Nat
  rows : Bucket

def tag (hash : Hash) (capacity : Nat) (key : Key) : UInt64 :=
  UInt64.ofNat ((hash key).toNat % capacity)

def Valid (hash : Hash) (t : Table) : Prop :=
  BucketValid (tag hash t.capacity) t.rows ∧
  t.rows.length ≤ t.capacity ∧ t.capacity ≤ max 4 (2 * t.rows.length)

def project (t : Table) := bucketProject t.rows

def copyVec (key : Key) : Key := (key.toArray.map (fun x => x)).toList

theorem copyVec_eq (key : Key) : copyVec key = key := by
  simp [copyVec]

/-- The physical word copy is lossless at every valid subset. -/
def copyWords (key : Key) : Array UInt64 := key.toArray.map UInt64.ofNat

theorem copyWords_exact {count : Nat} {key : Key}
    (wf : RustNfaSubset.Canonical count key) (words : count < 2^64)
    (fit : 8 * count < 2^63) :
    (copyWords key).toList.map UInt64.toNat = copyVec key ∧
    (copyWords key).size = key.length ∧ 8 * (copyWords key).size < 2^63 := by
  have len := MatchRelA4ArrayReach.vector_fits (wf.1.imp Nat.ne_of_lt) wf.2
  simp only [copyWords, Array.toList_map, Array.size_map,
    List.size_toArray, copyVec_eq, List.map_map]
  refine ⟨?_, trivial, by omega⟩
  exact List.map_congr_left (g := id) (fun i hi =>
    UInt64.toNat_ofNat_of_lt' ((wf.2 i hi).trans words)) |>.trans (List.map_id _)

theorem tag_in_range (hash : Hash) {cap : Nat} (pos : 0 < cap) (key : Key) :
    (tag hash cap key).toNat < cap := by
  have word : (hash key).toNat < 2^64 := (hash key).toNat_lt
  have small := (Nat.mod_le (hash key).toNat cap).trans_lt word
  rw [tag, UInt64.toNat_ofNat_of_lt' small]
  exact Nat.mod_lt _ pos

def rehash (hash : Hash) (cap : Nat) (rows : Bucket) : Bucket :=
  rows.map fun e => { e with bucket := tag hash cap e.key }

theorem rehash_keys (hash : Hash) (cap : Nat) (rows : Bucket) :
    (rehash hash cap rows).map Entry.key = rows.map Entry.key := by
  rw [rehash, List.map_map]
  rfl

theorem rehash_valid (hash : Hash) (cap : Nat) (rows : Bucket)
    (unique : (rows.map Entry.key).Nodup) :
    BucketValid (tag hash cap) (rehash hash cap rows) := by
  refine ⟨(rehash_keys hash cap rows).symm ▸ unique, ?_⟩
  intro e h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  rfl

def reserveOne (hash : Hash) (t : Table) : Table :=
  if t.rows.length < t.capacity then t
  else
    let grown := max 4 (2 * t.capacity)
    ⟨grown, rehash hash grown t.rows⟩

theorem reserve_exact (hash : Hash) (t : Table) (ok : Valid hash t) :
    let u := reserveOne hash t
    Valid hash u ∧ u.rows.length < u.capacity ∧
    u.rows.length = t.rows.length ∧ project u = project t ∧
    t.capacity ≤ u.capacity := by
  by_cases spare : t.rows.length < t.capacity
  · simp [reserveOne, spare, ok]
  · have full := ok.2.1
    let cap := max 4 (2 * t.capacity)
    have len : (rehash hash cap t.rows).length = t.rows.length := by simp [rehash]
    have bucket := rehash_valid hash cap t.rows ok.1.1
    simp only [reserveOne, spare, ite_false, Valid, project, bucketProject, rehash_keys]
    refine ⟨⟨bucket, ?_, ?_⟩, ?_, len, trivial, ?_⟩ <;> unfold cap at len <;> omega

def has (hash : Hash) (t : Table) (key : Key) :=
  (lookup (tag hash t.capacity) key t.rows).isSome

theorem has_exact (hash : Hash) (t : Table) (ok : Valid hash t) (key : Key) :
    has hash t key = decide (key ∈ project t) :=
  bucket_hit _ _ ok.1.2 _

theorem hit_entry {hash : Hash} {t : Table} {key : Key} (ok : Valid hash t)
    (hit : has hash t key = true) :
    ∃ e ∈ t.rows, e.bucket = tag hash t.capacity key ∧ e.key = key ∧
      e.bucket.toNat < t.capacity := by
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨e, mem, bucket, eq, _⟩ := MatchRelD1Hash.hit_witness _ _ _ v found
  have pos := List.length_pos_of_mem mem
  exact ⟨e, mem, bucket, eq, by rw [bucket]; exact tag_in_range _ (pos.trans_le ok.2.1) _⟩

theorem skip_collision {hash : Hash} {t : Table} {key : Key}
    (e : Entry Key Unit) (same : e.bucket = tag hash t.capacity key) (other : e.key ≠ key) :
    e.bucket = tag hash t.capacity key ∧
    has hash {t with rows := e :: t.rows} key = has hash t key :=
  ⟨same, congrArg Option.isSome (MatchRelD1Hash.unequal_key_skipped _ _ _ _ other)⟩

def add (hash : Hash) (t : Table) (key : Key) : Bool × Table :=
  if has hash t key then (false, t)
  else
    let u := reserveOne hash t
    (true, ⟨u.capacity, ⟨tag hash u.capacity key, key, ()⟩ :: u.rows⟩)

theorem add_fresh {hash : Hash} {t : Table} {key : Key}
    (ok : Valid hash t) (miss : key ∉ project t) :
    let z := add hash t key
    Valid hash z.2 ∧ project z.2 = insert key (project t) ∧ z.1 = true ∧
    z.2.rows.length = t.rows.length + 1 ∧ z.2.capacity = (reserveOne hash t).capacity := by
  obtain ⟨valid, room, len, preserved, _⟩ := reserve_exact hash t ok
  let u := reserveOne hash t
  have absent : key ∉ u.rows.map Entry.key := by
    have h : key ∉ project u := by rw [preserved]; exact miss
    simpa only [project, bucketProject, List.mem_toFinset] using h
  have no : has hash t key = false := by simp [has_exact hash t ok, miss]
  simp only [add, no, Bool.false_eq_true, ite_false]
  refine ⟨⟨⟨List.nodup_cons.mpr ⟨absent, valid.1.1⟩, ?_⟩, room, ?_⟩, ?_, trivial, ?_, trivial⟩
  · intro e h
    rcases List.mem_cons.mp h with rfl | old
    · rfl
    · exact valid.1.2 e old
  · have bound := valid.2.2
    simp only [List.length_cons]
    omega
  · rw [← preserved]
    simp [project, bucketProject]
  · rw [List.length_cons, len]

theorem add_hit {hash : Hash} {t : Table} {key : Key}
    (ok : Valid hash t) (present : key ∈ project t) :
    add hash t key = (false, t) := by
  simp [add, has_exact hash t ok, present]

def calls (hash : Hash) : Calls Table where
  new := ⟨0, []⟩
  contains := has hash
  len := fun t => t.rows.length
  cloneKey := copyVec
  insert := add hash

def laws (hash : Hash) : Laws (calls hash) where
  project := project
  valid := Valid hash
  newValid := by simp [Valid, BucketValid, calls]
  newExact := rfl
  containsExact := has_exact hash
  lenExact := by
    intro t ok
    change t.rows.length = (t.rows.map Entry.key).toFinset.card
    rw [List.toFinset_card_of_nodup ok.1.1, List.length_map]
  cloneExact := copyVec_eq
  insertExact := by
    intro t ok key
    dsimp only [calls]
    by_cases present : key ∈ project t
    · rw [add_hit ok present]
      exact ⟨ok, (Finset.insert_eq_of_mem present).symm, by simp [present]⟩
    · obtain ⟨valid, eq, inserted, _⟩ := add_fresh ok present
      exact ⟨valid, eq, by simp [inserted, present]⟩

theorem revisit {hash : Hash} {t : Table} {key : Key}
    (ok : Valid hash t) (present : key ∈ project t) (cap : Nat) :
    retain (calls hash) pinnedWorker cap t key = some t := by
  simp [retain, calls, has_exact hash t ok, present]

theorem refuse {hash : Hash} {t : Table} {key : Key} {cap : Nat}
    (ok : Valid hash t) (miss : key ∉ project t) (full : cap ≤ t.rows.length) :
    retain (calls hash) pinnedWorker cap t key = none := by
  simp [retain, calls, has_exact hash t ok, miss, pinnedWorker,
    MatchRelC3Timed.Compare.test, full]

theorem install {hash : Hash} {t : Table} {key : Key} {cap : Nat}
    (ok : Valid hash t) (miss : key ∉ project t) (room : t.rows.length < cap) :
    ∃ u, retain (calls hash) pinnedWorker cap t key = some u ∧ Valid hash u ∧
      project u = insert key (project t) ∧ u.rows.length = t.rows.length + 1 ∧
      u.rows.length ≤ cap ∧ u.capacity ≤ max 4 (2 * cap) := by
  obtain ⟨valid, eq, _, len, _⟩ := add_fresh ok miss
  have bound := valid.2.2
  refine ⟨(add hash t key).2, ?_, valid, eq, len, by omega, by omega⟩
  simp [retain, calls, has_exact hash t ok, miss, pinnedWorker,
    MatchRelC3Timed.Compare.test, Nat.not_le_of_gt room, copyVec_eq]

/-- The bound on slots is a sufficient envelope for this service witness.
The caller supplies room per allocation, including transient old storage. -/
theorem reserve_layout {hash : Hash} {t : Table} {limit stride : Nat}
    (ok : Valid hash t) (count : t.rows.length ≤ limit)
    (fits : stride * max 4 (2 * limit) < 2^63) :
    stride * t.capacity < 2^63 ∧ stride * (reserveOne hash t).capacity < 2^63 := by
  obtain ⟨valid, _, len, _, _⟩ := reserve_exact hash t ok
  have current := ok.2.2
  have reserved := valid.2.2
  exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans_lt fits,
    (Nat.mul_le_mul_left _ (by omega)).trans_lt fits⟩

theorem cap_one_collision_control :
    let h : Hash := fun _ => 0
    let t := seed (calls h) [0]
    (retain (calls h) pinnedWorker 1 t [0]).isSome = true ∧
    (retain (calls h) pinnedWorker 1 t []).isSome = false ∧
    (add h t [0]).1 = false ∧ (add h t []).1 = true := by
  decide +kernel

theorem rehash_control :
    let h : Hash := fun xs => UInt64.ofNat (xs.headD 0)
    let t := ([[1],[5],[2],[3]] : List Key).foldl (fun s k => (add h s k).2) (calls h).new
    let u := (add h t [4]).2
    t.capacity = 4 ∧ u.capacity = 8 ∧
    tag h t.capacity [1] = tag h t.capacity [5] ∧ tag h u.capacity [1] ≠ tag h u.capacity [5] ∧
    has h u [5] = true ∧ has h u [1] = true ∧ has h u [4] = true ∧ has h u [9] = false := by
  decide +kernel

end RegexRel.SourceMatch.Seen
