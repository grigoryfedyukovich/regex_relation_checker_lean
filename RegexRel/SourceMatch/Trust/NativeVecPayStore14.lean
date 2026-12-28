module

public import RegexRel.SourceMatch.Trust.NativeVecPayBytes14
public import RegexRel.SourceMatch.Trust.NativeParserStore14
public import RegexRel.SourceMatch.Trust.NativePlacementPayMeter14

/-! The concatenation vector's stack descriptor and its separately reserved
payload in the parser arena. Growth keeps the vector identity, relocates
its initialized prefix and retires the old reservation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayStore14

open NativeVecPayBytes14 (Fits readItems writeItems writeOne clear)
open NativeRepeatReturn14 (Expr)
open NativeParserStore14 (Arena)
open NativePlacementPayMeter14 (Request)
open MirIntervalBytes14 (Heap)
open NativeNormalize14 (footprint registered)

structure Buffer where
  owner : Nat
  epoch : Nat
  data : Nat
  length : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def Buffer.empty (owner : Nat) : Buffer := ⟨owner,0,8,0,0⟩

def Buffer.endpoint (b : Buffer) : Nat := b.data+40*b.capacity

def Buffer.contains (b : Buffer) (q : Nat) : Prop := b.data ≤ q ∧ q < b.endpoint

structure State where
  arena : Arena
  buffer : Buffer

def State.empty (arena : Arena) (owner : Nat) : State := ⟨arena,Buffer.empty owner⟩

def State.items (s : State) : Option (List Expr) :=
  readItems s.arena.u.bytes s.buffer.data s.buffer.length

structure Valid (s : State) (xs : List Expr) : Prop where
  census : s.arena.Valid
  room : s.buffer.length ≤ s.buffer.capacity
  nonzero : 0 < s.buffer.data
  aligned : s.buffer.data % 8 = 0
  size : 40*s.buffer.capacity < 2^63
  endpoint : s.buffer.endpoint ≤ s.arena.limit
  bounded : s.buffer.endpoint ≤ 2^64
  decoded : s.items = some xs
  fitted : ∀ x ∈ xs, Fits x
  spare : ∀ q, s.buffer.data+40*s.buffer.length ≤ q → q < s.buffer.endpoint →
    s.arena.u.bytes q = none
  apart : ∀ p ∈ s.arena.kept, ∀ r, registered s.arena.u.owners p = some r →
    ∀ q, footprint p r q → ¬ s.buffer.contains q

theorem empty_valid {arena : Arena} (census : arena.Valid) (limit : 8 ≤ arena.limit)
    (owner : Nat) : Valid (.empty arena owner) [] := by
  refine ⟨census,(show 0 ≤ 0 by decide),(show 0 < 8 by decide),(show 8 % 8 = 0 by decide),
    (show 0 < 2^63 by decide),limit,(show 8 ≤ 2^64 by decide),rfl,?_,?_,?_⟩
  · simp
  · intro q lo hi
    change 8 ≤ q at lo
    change q < 8 at hi
    omega
  · intro _ _ _ _ q _ ⟨lo,hi⟩
    change 8 ≤ q at lo
    change q < 8 at hi
    omega

/-- Every element holds a distinct live expression owner in the arena's
set registry. The buffer descriptor has its own stable frame identity. -/
def Owners (s : State) (xs : List Expr) : Prop :=
  (xs.map (·.place)).Nodup ∧ ∀ x ∈ xs, x.place ∈ s.arena.kept

def withArena (s : State) (a : Arena) : State := ⟨a,s.buffer⟩

/-- A child may extend the arena while preserving the old byte prefix.
Its retained and new footprints supply the address separation for the
parts reservation, including every unused slot. -/
structure Carries (before after : Arena) : Prop where
  valid : after.Valid
  forward : before.limit ≤ after.limit
  bytes : ∀ q, q < before.limit → after.u.bytes q = before.u.bytes q
  oldOwners : ∀ p ∈ before.kept, p ∈ after.kept
  footprints : ∀ p ∈ after.kept, ∀ r, registered after.u.owners p = some r →
    (p ∈ before.kept ∧ registered before.u.owners p = some r) ∨
      ∀ q, footprint p r q → before.limit ≤ q

theorem withArena_valid {s : State} {after : Arena} {xs : List Expr}
    (good : Valid s xs) (carries : Carries s.arena after) : Valid (withArena s after) xs := by
  refine ⟨carries.valid,good.room,good.nonzero,good.aligned,good.size,
    good.endpoint.trans carries.forward,good.bounded,?_,good.fitted,?_,?_⟩
  · change readItems after.u.bytes s.buffer.data s.buffer.length = some xs
    rw [NativeVecPayBytes14.readItems_congr _ s.arena.u.bytes _ _
      (by
        intro q _ bound
        apply carries.bytes
        have endpoint := good.endpoint
        unfold Buffer.endpoint at endpoint
        have room := good.room
        omega)]
    exact good.decoded
  · intro q low high
    change after.u.bytes q = none
    rw [carries.bytes q (high.trans_le good.endpoint)]
    exact good.spare q low high
  · intro p member r reg q hit inside
    rcases carries.footprints p member r reg with ⟨old,found⟩ | fresh
    · exact good.apart p old r found q hit inside
    · exact (Nat.not_lt_of_ge (fresh q hit)) (inside.2.trans_le good.endpoint)

theorem withArena_owners {s : State} {after : Arena} {xs : List Expr}
    (owns : Owners s xs) (carries : Carries s.arena after) : Owners (withArena s after) xs :=
  ⟨owns.1,fun x member => carries.oldOwners x.place (owns.2 x member)⟩

theorem distinct_append {s next : State} {xs : List Expr} {x : Expr}
    (owns : Owners s xs) (same : next.arena.kept = s.arena.kept)
    (fresh : x.place ∉ xs.map (·.place)) (live : x.place ∈ next.arena.kept) :
    Owners next (xs ++ [x]) := by
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨owns.1,by simp,?_⟩
    intro y prior z latest equal
    have identified : y = x.place := equal.trans (List.mem_singleton.mp latest)
    exact fresh (identified ▸ prior)
  · intro y mem
    rcases List.mem_append.mp mem with old | new
    · rw [same]
      exact owns.2 y old
    · cases List.mem_singleton.mp new
      exact live

def growData (s : State) : Nat :=
  NativeSuffix14.header (NativeSuffix14.nextIndex s.arena.limit)

def grownBuffer (s : State) : Buffer :=
  { s.buffer with
    data := growData s
    capacity := NativeGrow14.growthCapacity s.buffer.capacity
    length := s.buffer.length+1
    epoch := s.buffer.epoch+1 }

def appendedBuffer (s : State) : Buffer :=
  {s.buffer with length := s.buffer.length+1}

/-- The request records the inline descriptor's frame slot and the new
payload address. The placement meter counts capacity in eight-byte words. -/
def request (base : Nat) (s : State) : Request :=
  ⟨54537,base+4,s.buffer.owner,s.buffer.epoch+1,growData s,5*(grownBuffer s).capacity,8⟩

theorem request_bytes (base : Nat) (s : State) :
    (request base s).bytes = 40*(grownBuffer s).capacity := by
  simp only [request, Request.bytes]
  omega

theorem request_endpoint (base : Nat) (s : State) :
    (request base s).endpoint = (grownBuffer s).endpoint := by
  rw [Request.endpoint,request_bytes]
  rfl

structure Space (s : State) : Prop where
  size : 40*(grownBuffer s).capacity < 2^63
  bound : (grownBuffer s).endpoint ≤ 2^64

instance (s : State) : Decidable (Space s) := by
  let P := 40*(grownBuffer s).capacity < 2^63 ∧ (grownBuffer s).endpoint ≤ 2^64
  exact decidable_of_iff P ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.size,h.bound⟩⟩

theorem grow_above (s : State) : s.arena.limit ≤ growData s :=
  NativeSuffix14.nextIndex_above _

theorem grow_aligned (s : State) : growData s % 8 = 0 := by
  simp [growData,NativeSuffix14.header]

theorem grow_nonzero (s : State) : 0 < growData s := by
  have above := NativeSuffix14.nextIndex_positive s.arena.limit
  unfold growData NativeSuffix14.header
  omega

def changed (s : State) (bytes : Heap) (limit : Nat) (buffer : Buffer) : State :=
  ⟨{ s.arena with u := {s.arena.u with bytes := bytes}, limit := limit }, buffer⟩

def inPlace (s : State) (x : Expr) : State :=
  changed s (writeOne s.arena.u.bytes (s.buffer.data+40*s.buffer.length) x)
    s.arena.limit (appendedBuffer s)

def relocated (s : State) (xs : List Expr) (x : Expr) : State :=
  changed s
    (writeItems (clear s.arena.u.bytes s.buffer.data s.buffer.capacity) (growData s) (xs ++ [x]))
    (grownBuffer s).endpoint (grownBuffer s)

/-- The allocator uses the vacant suffix. It receives the sequence decoded
from the old reservation and never reads a payload from the typed frame. -/
def place (s : State) (items : List Expr) (x : Expr) : Option State :=
  if Space s then some (relocated s items x) else none

theorem inPlace_outside (s : State) (x : Expr) (q : Nat)
    (outside : q < s.buffer.data+40*s.buffer.length ∨
      s.buffer.data+40*(s.buffer.length+1) ≤ q) :
    (inPlace s x).arena.u.bytes q = s.arena.u.bytes q :=
  NativeVecPayBytes14.writeOne_outside _ _ _ _ (by omega)

theorem relocate_outside {s : State} {items : List Expr} {x : Expr} {q : Nat}
    (outsideOld : ¬ s.buffer.contains q)
    (outsideNew : q < growData s ∨ growData s+40*(items.length+1) ≤ q) :
    (relocated s items x).arena.u.bytes q = s.arena.u.bytes q := by
  change writeItems (clear s.arena.u.bytes s.buffer.data s.buffer.capacity)
    (growData s) (items ++ [x]) q = _
  rw [NativeVecPayBytes14.writeItems_outside]
  · apply NativeVecPayBytes14.clear_outside
    unfold Buffer.contains Buffer.endpoint at outsideOld
    omega
  · simpa using outsideNew

/-- A prefix reserved for the receiver lies before an allocated expression
payload. The dangling pointer of the initial zero-capacity buffer occupies
no bytes in that prefix. -/
def BeforeBuffer (limit : Nat) (s : State) : Prop :=
  s.buffer.capacity = 0 ∨ limit ≤ s.buffer.data

theorem inPlace_prefix {limit : Nat} {s : State} {x : Expr}
    (protectedRange : BeforeBuffer limit s) (spare : s.buffer.length < s.buffer.capacity) :
    BeforeBuffer limit (inPlace s x) ∧
      ∀ q, q < limit → (inPlace s x).arena.u.bytes q = s.arena.u.bytes q := by
  refine ⟨protectedRange,?_⟩
  intro q low
  apply inPlace_outside
  left
  rcases protectedRange with empty | above <;> omega

theorem relocated_prefix {limit : Nat} {s : State} {items : List Expr} {x : Expr}
    (protectedRange : BeforeBuffer limit s) (old : limit ≤ s.arena.limit) :
    BeforeBuffer limit (relocated s items x) ∧
      ∀ q, q < limit → (relocated s items x).arena.u.bytes q = s.arena.u.bytes q := by
  have above := old.trans (grow_above s)
  refine ⟨Or.inr above,?_⟩
  intro q low
  apply relocate_outside _ (Or.inl (low.trans_le above))
  unfold Buffer.contains Buffer.endpoint
  rcases protectedRange with empty | first <;> omega

theorem inPlace_preserves {s : State} {items : List Expr} {x : Expr}
    (valid : Valid s items) (spare : s.buffer.length < s.buffer.capacity)
    {p : NativeLoan14.Place} (listed : p ∈ s.arena.kept) :
    NativeNormalize14.read (inPlace s x).arena.u.bytes s.arena.u.owners p =
      NativeNormalize14.read s.arena.u.bytes s.arena.u.owners p := by
  obtain ⟨region,words,registeredOld,decoded⟩ := valid.census.heap.live p listed
  have keeps (q : Nat) (hit : footprint p region q) :
      (inPlace s x).arena.u.bytes q = s.arena.u.bytes q := by
    have disjoint := valid.apart p listed region registeredOld q hit
    unfold Buffer.contains Buffer.endpoint at disjoint
    exact inPlace_outside s x q (by omega)
  have final := NativeHeapGuard14.read_frame decoded keeps
  unfold NativeNormalize14.read
  change ((registered s.arena.u.owners p).bind
    (fun r => NativeSet14.read (inPlace s x).arena.u.bytes r (NativeNormalize14.view p))) = _
  simp [registeredOld,decoded,final]

theorem relocated_preserves {s : State} {items : List Expr} {x : Expr}
    (valid : Valid s items) {p : NativeLoan14.Place} (listed : p ∈ s.arena.kept) :
    NativeNormalize14.read (relocated s items x).arena.u.bytes s.arena.u.owners p =
      NativeNormalize14.read s.arena.u.bytes s.arena.u.owners p := by
  obtain ⟨region,words,registeredOld,decoded⟩ := valid.census.heap.live p listed
  have keeps (q : Nat) (hit : footprint p region q) :
      (relocated s items x).arena.u.bytes q = s.arena.u.bytes q := by
    have low : q < s.arena.limit := by
      by_contra atLimit
      exact (valid.census.fence.outside p listed region registeredOld (by omega)) hit
    exact relocate_outside (valid.apart p listed region registeredOld q hit)
      (Or.inl (low.trans_le (grow_above s)))
  have final := NativeHeapGuard14.read_frame decoded keeps
  unfold NativeNormalize14.read
  change ((registered s.arena.u.owners p).bind
    (fun r => NativeSet14.read (relocated s items x).arena.u.bytes r (NativeNormalize14.view p))) = _
  simp [registeredOld,decoded,final]

theorem relocated_identity (s : State) (items : List Expr) (x : Expr) :
    (relocated s items x).buffer.owner = s.buffer.owner ∧
      (relocated s items x).buffer.epoch = s.buffer.epoch + 1 ∧
      (relocated s items x).arena.u.owners = s.arena.u.owners ∧
      (relocated s items x).arena.kept = s.arena.kept := ⟨rfl,rfl,rfl,rfl⟩

private theorem census_preserved {a : Arena} {bytes : Heap} {limit : Nat}
    (valid : a.Valid) (forward : a.limit ≤ limit)
    (keeps : ∀ p ∈ a.kept, ∀ r, registered a.u.owners p = some r →
      ∀ q, footprint p r q → bytes q = a.u.bytes q)
    (empty : ∀ q, limit ≤ q → bytes q = none) :
    ({a with u := {a.u with bytes := bytes}, limit := limit} : Arena).Valid :=
  ⟨NativeHeapGuard14.preserve valid.heap valid.heap.registry (fun _ _ => rfl) keeps,
    ⟨fun q top => valid.fence.memory q (forward.trans top),empty,
      fun p member r reg => ⟨(valid.fence.bounds p member r reg).1.trans forward,
        (valid.fence.bounds p member r reg).2.trans forward⟩⟩,valid.exact⟩

private theorem appended_fitted {xs : List Expr} {x : Expr}
    (old : ∀ y ∈ xs, Fits y) (fresh : Fits x) :
    ∀ y ∈ xs ++ [x], Fits y := by
  intro y member
  rcases List.mem_append.mp member with prev | prev
  · exact old y prev
  · cases List.mem_singleton.mp prev
    exact fresh

theorem inPlace_valid {s : State} {xs : List Expr} {x : Expr}
    (good : Valid s xs) (spare : s.buffer.length < s.buffer.capacity) (fits : Fits x) :
    Valid (inPlace s x) (xs ++ [x]) := by
  refine ⟨?_,Nat.succ_le_of_lt spare,good.nonzero,good.aligned,good.size,good.endpoint,
    good.bounded,NativeVecPayBytes14.append_in_place good.decoded fits,
    appended_fitted good.fitted fits,?_,good.apart⟩
  · apply census_preserved good.census (Nat.le_refl _)
    · intro p member r registered q hit
      have outside := good.apart p member r registered q hit
      unfold Buffer.contains Buffer.endpoint at outside
      exact inPlace_outside s x q (by omega)
    · intro q top
      change (inPlace s x).arena.u.bytes q = none
      rw [inPlace_outside]
      · exact good.census.fence.bytes _ top
      · have endpoint := good.endpoint
        unfold Buffer.endpoint at endpoint
        omega
  · intro q lo hi
    change s.buffer.data+40*(s.buffer.length+1) ≤ q at lo
    rw [inPlace_outside _ _ _ (Or.inr lo)]
    exact good.spare q (by omega) hi

theorem relocated_valid {s : State} {xs : List Expr} {x : Expr}
    (good : Valid s xs) (full : s.buffer.length = s.buffer.capacity) (fits : Fits x)
    (space : Space s) : Valid (relocated s xs x) (xs ++ [x]) := by
  have above := grow_above s
  have oldEnd := good.endpoint
  have len : xs.length = s.buffer.length := NativeVecPayBytes14.readItems_length good.decoded
  have nextRoom := NativeGrow14.growthCapacity_room s.buffer.capacity
  have forward : s.arena.limit ≤ (grownBuffer s).endpoint := by
    change s.arena.limit ≤ growData s+40*NativeGrow14.growthCapacity s.buffer.capacity
    omega
  have insideSize : (xs ++ [x]).length ≤ (grownBuffer s).capacity := by
    simp only [List.length_append,List.length_singleton,len,full, grownBuffer]
    omega
  have fitted := appended_fitted (x := x) good.fitted fits
  refine ⟨?_,?_,grow_nonzero s,grow_aligned s,space.size,Nat.le_refl _,space.bound,
    ?_,fitted,?_,?_⟩
  · apply census_preserved good.census forward
    · intro p member r reg q hit
      have low : q < s.arena.limit := by
        by_contra high
        exact (good.census.fence.outside p member r reg (by omega)) hit
      exact relocate_outside (good.apart p member r reg q hit) (Or.inl (by omega))
    · intro q top
      change (grownBuffer s).endpoint ≤ q at top
      change (relocated s xs x).arena.u.bytes q = none
      rw [relocate_outside (s := s) (items := xs) (x := x)]
      · exact good.census.fence.bytes _ (forward.trans top)
      · unfold Buffer.contains
        omega
      · right
        change growData s+40*NativeGrow14.growthCapacity s.buffer.capacity ≤ q at top
        change (xs ++ [x]).length ≤ NativeGrow14.growthCapacity s.buffer.capacity at insideSize
        simp only [List.length_append,List.length_singleton] at insideSize
        omega
  · change s.buffer.length+1 ≤ NativeGrow14.growthCapacity s.buffer.capacity
    omega
  · change readItems (writeItems (clear s.arena.u.bytes s.buffer.data s.buffer.capacity)
      (growData s) (xs ++ [x])) (growData s) (s.buffer.length+1) = _
    rw [← len]
    simpa only [List.length_append,List.length_singleton] using
      NativeVecPayBytes14.readItems_writeItems _ _ _ fitted
  · intro q low high
    have start : growData s+40*(s.buffer.length+1) ≤ q := low
    rw [relocate_outside (s := s) (items := xs) (x := x)]
    · exact good.census.fence.bytes _ (by omega)
    · unfold Buffer.contains
      omega
    · exact Or.inr (by omega)
  · intro p member r reg q hit ⟨low,_⟩
    change growData s ≤ q at low
    exact good.census.fence.outside p member r reg (above.trans low) hit

theorem relocated_retired {s : State} {xs : List Expr} {x : Expr} {q : Nat}
    (good : Valid s xs) (inOld : s.buffer.contains q) :
    (relocated s xs x).arena.u.bytes q = none := by
  have hi : q < s.buffer.endpoint := inOld.2
  have below : q < growData s := hi.trans_le (good.endpoint.trans (grow_above s))
  change writeItems (clear s.arena.u.bytes s.buffer.data s.buffer.capacity)
    (growData s) (xs ++ [x]) q = _
  rw [NativeVecPayBytes14.writeItems_outside _ _ _ _ (Or.inl below)]
  exact NativeVecPayBytes14.clear_inside _ _ _ _ inOld.1 inOld.2

end RegexRel.SourceMatch.Trust.NativeVecPayStore14
