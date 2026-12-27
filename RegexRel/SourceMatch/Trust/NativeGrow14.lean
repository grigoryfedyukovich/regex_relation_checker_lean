module

public import RegexRel.SourceMatch.Trust.NativeMerge14

/-! Byte-heap service for the `Vec::<Interval>::new` and
`Vec::<Interval>::push` calls in the pinned charset MIR. Intersection
uses push at bb12. Subtraction uses push at bb16 and bb22. The caller
supplies allocator responses as a list of addresses and capacities.
This service models disjoint relocation with the growth capacity of an
eight-byte element. The allocator itself is a boundary of the model. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeGrow14

open MirIntervalBytes14 (Heap readBytes)
open MirNormalization14 (WordInterval)
open NativeDomain14 (Slot fetch apart)
open NativeBinary14 (disjoint)
open NativeSet14 (descriptor current)

structure Allocation where
  data : Nat
  capacity : Nat
  deriving DecidableEq, Repr

structure State where
  bytes : Heap
  slot : Slot
  plan : List Allocation

def growthCapacity (capacity : Nat) : Nat := max 4 (2 * capacity)

theorem growthCapacity_room (capacity : Nat) : capacity < growthCapacity capacity := by
  unfold growthCapacity
  have lo : 4 ≤ max 4 (2*capacity) := Nat.le_max_left _ _
  have hi : 2*capacity ≤ max 4 (2*capacity) := Nat.le_max_right _ _
  omega

def moved (s : Slot) (a : Allocation) : Slot where
  region := { s.region with data := a.data, capacity := a.capacity, epoch := s.region.epoch+1 }
  place := { s.place with epoch := s.region.epoch+1 }

def allApart (operands : List Slot) (d : Slot) : Bool :=
  operands.all fun p => decide (apart p d)

theorem allApart_iff (operands : List Slot) (d : Slot) :
    allApart operands d = true ↔ ∀ p ∈ operands, apart p d := by
  simp [allApart, List.all_eq_true]

def Growth (d : Slot) (a : Allocation) : Prop :=
  a.capacity = growthCapacity d.region.capacity ∧
  (descriptor (moved d a).region (d.region.capacity+1)).legal ∧
  disjoint d.place.header 24 a.data (8*a.capacity) ∧
  disjoint d.region.data (8*d.region.capacity) a.data (8*a.capacity)

instance (d : Slot) (a : Allocation) : Decidable (Growth d a) := by
  unfold Growth
  infer_instance

/-- The capacity schedule only depends on descriptors, the length,
and allocator responses. A spare slot consumes no response. -/
def planStep (operands : List Slot) (d : Slot) (plan : List Allocation) (n : Nat) :
    Option (Slot × List Allocation) :=
  if allApart operands d then
    if n < d.region.capacity then some (d,plan)
    else if n = d.region.capacity then
      match plan with
      | [] => none
      | a::as =>
        if Growth d a ∧ allApart operands (moved d a) = true then
          some (moved d a,as)
        else none
    else none
  else none

def schedule (operands : List Slot) (d : Slot) (plan : List Allocation) (n : Nat) :
    Nat → Option (Slot × List Allocation)
  | 0 => some (d,plan)
  | k+1 => do
    let (next,rest) ← planStep operands d plan n
    schedule operands next rest (n+1) k

def Outside (p n q : Nat) : Prop := q < p ∨ p+n ≤ q

instance (p n q : Nat) : Decidable (Outside p n q) := by unfold Outside; infer_instance

theorem disjoint_outside {a n b k q : Nat} (d : disjoint a n b k)
    (lo : a ≤ q) (hi : q < a+n) : Outside b k q := by
  unfold disjoint at d
  unfold Outside
  omega

theorem disjoint_symm {a n b k : Nat} (d : disjoint a n b k) : disjoint b k a n := by
  unfold disjoint at *
  omega

def copyPrefix (mem : Heap) (src dst size : Nat) : Heap :=
  fun q => if Outside dst size q then mem q else mem (src+(q-dst))

def release (mem : Heap) (data size : Nat) : Heap :=
  fun q => if Outside data size q then mem q else none

/-- Copy the initialized byte prefix into its new allocation, release the
old full allocation, then update the header to the relocated vector.
The push will append at the old length and advance it. -/
def transplant (mem : Heap) (d : Slot) (a : Allocation) : Heap :=
  let size := 8*d.region.capacity
  let relocated := moved d a
  let copied := copyPrefix mem d.region.data a.data size
  let released := release copied d.region.data size
  VecHeader14.write released d.place.header (descriptor relocated.region d.region.capacity)

def push (operands : List Slot) (s : State) (x : WordInterval) : Option State := do
  let xs ← fetch s.bytes s.slot
  let (next,rest) ← planStep operands s.slot s.plan xs.length
  if xs.length < s.slot.region.capacity then
    return ⟨NativeMerge14.putEnd s.bytes next.region next.place xs.length x, next, rest⟩
  else
    match s.plan with
    | [] => none
    | a::_ =>
      if VecPayload14.vacant s.bytes a.data a.capacity then
        return ⟨NativeMerge14.putEnd (transplant s.bytes s.slot a) next.region next.place xs.length x,
          next,rest⟩
      else none

def fold (operands : List Slot) (s : State) : List WordInterval → Option State
  | [] => some s
  | x::xs => (push operands s x).bind fun next => fold operands next xs

theorem fold_append (operands : List Slot) (s : State) (xs ys : List WordInterval) :
    fold operands s (xs ++ ys) = (fold operands s xs).bind (fun k => fold operands k ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : push operands s x <;> simp [fold,h,ih]

private theorem readBytes_shift (left right : Heap) (a b n : Nat)
    (eq : ∀ j, j < n → left (a+j) = right (b+j)) :
    readBytes left a n = readBytes right b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [MirIntervalBytes14.readBytes,MirIntervalBytes14.readBytes]
    have head : left a = right b := by simpa using eq 0 (by omega)
    rw [head,ih (a+1) (b+1)]
    intro j lt
    simpa only [Nat.add_assoc] using eq (1+j) (by omega)

theorem transplant_bytes {mem d a} (valid : Growth d a)
    {j : Nat} (lt : j < 8*d.region.capacity) :
    transplant mem d a (a.data+j) = mem (d.region.data+j) := by
  have size := valid.2.1.1
  change d.region.capacity+1 ≤ a.capacity at size
  have ht := disjoint_outside (disjoint_symm valid.2.2.1) (q := a.data+j) (by omega) (by omega)
  have dt := disjoint_outside (disjoint_symm valid.2.2.2) (q := a.data+j) (by omega) (by omega)
  have inside : ¬ Outside a.data (8*d.region.capacity) (a.data+j) := by
    unfold Outside
    omega
  unfold transplant
  rw [VecHeader14.write_outside _ _ _ _ ht]
  simp [release,copyPrefix,dt,inside]

theorem transplant_exact {mem d a xs} (valid : Growth d a)
    (read : fetch mem d = some xs) (full : xs.length = d.region.capacity) :
    fetch (transplant mem d a) (moved d a) = some xs := by
  obtain ⟨cur,header,_,payload⟩ := NativeSet14.read_spec read
  obtain ⟨pos,align,bound,_⟩ := VecHeader14.read_valid _ _ _ header
  have newCap : d.region.capacity+1 ≤ a.capacity := valid.2.1.1
  have newDisj := valid.2.2.1
  have newCurrent : current (moved d a).region (moved d a).place := by
    obtain ⟨live,owner,_,_⟩ := cur
    unfold disjoint at newDisj
    refine ⟨live,owner,rfl,?_⟩
    change a.capacity = 0 ∨ d.place.header+24 ≤ a.data ∨ a.data+8*a.capacity ≤ d.place.header
    omega
  have legal : (descriptor (moved d a).region xs.length).legal := by
    rw [full]
    exact ⟨show d.region.capacity ≤ a.capacity by omega, valid.2.1.2⟩
  have hdr : VecHeader14.read (transplant mem d a) (moved d a).place.header =
      some (descriptor (moved d a).region xs.length) := by
    unfold transplant
    rw [full] at legal ⊢
    exact VecHeader14.read_write _ _ _ pos align bound legal
  have pay : VecPayload14.read (transplant mem d a) a.data xs.length = some xs := by
    apply (VecPayload14.read_eq_some_iff ..).mpr
    refine ⟨rfl,?_⟩
    intro i x item
    have idx := (List.getElem?_eq_some_iff.mp item).1
    have source := NativeSet14.item read item
    rw [← source]
    unfold MirIntervalBytes14.readInterval
    rw [readBytes_shift (transplant mem d a) mem (a.data+8*i) (d.region.data+8*i) 8]
    intro j lt
    simpa only [Nat.add_assoc] using
      transplant_bytes (mem := mem) valid (j := 8*i+j) (by omega)
  change NativeSet14.read (transplant mem d a) (moved d a).region (moved d a).place = _
  simp only [NativeSet14.read, newCurrent, ite_true, hdr, Bind.bind, Option.bind_some]
  change (if descriptor (moved d a).region xs.length = descriptor (moved d a).region xs.length
    then VecPayload14.read (transplant mem d a) a.data xs.length else none) = some xs
  rw [ite_eq_left rfl, pay]

theorem transplant_frame {mem d a q}
    (head : Outside d.place.header 24 q)
    (old : Outside d.region.data (8*d.region.capacity) q)
    (new : Outside a.data (8*d.region.capacity) q) :
    transplant mem d a q = mem q := by
  unfold transplant
  rw [VecHeader14.write_outside _ _ _ _ head]
  simp [release, copyPrefix, old, new]

theorem transplant_released {mem d a q} (read : NativeSet14.current d.region d.place)
    (lo : d.region.data ≤ q) (hi : q < d.region.data+8*d.region.capacity) :
    transplant mem d a q = none := by
  have head := read.2.2.2
  have inside : ¬ Outside d.region.data (8*d.region.capacity) q := by
    unfold Outside
    omega
  unfold transplant
  rw [VecHeader14.write_outside _ _ _ _ (by omega)]
  simp [release,inside]

inductive Pushed (operands : List Slot) (s : State) (n : Nat) (x : WordInterval) : State → Prop
  | spare (guard : allApart operands s.slot = true) (room : n < s.slot.region.capacity) :
      Pushed operands s n x
        ⟨NativeMerge14.putEnd s.bytes s.slot.region s.slot.place n x, s.slot, s.plan⟩
  | grow (a : Allocation) (rest : List Allocation)
      (guard : allApart operands s.slot = true) (full : n = s.slot.region.capacity)
      (response : s.plan = a::rest) (valid : Growth s.slot a)
      (keep : allApart operands (moved s.slot a) = true)
      (hole : VecPayload14.vacant s.bytes a.data a.capacity = true) :
      Pushed operands s n x
        ⟨NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
          (moved s.slot a).place n x, moved s.slot a, rest⟩

theorem push_loaded {operands s x out} (ran : push operands s x = some out) :
    ∃ xs, fetch s.bytes s.slot = some xs := by
  obtain ⟨xs, read, _⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨xs,read⟩

theorem push_spare {operands s xs} (x : WordInterval) (read : fetch s.bytes s.slot = some xs)
    (guard : allApart operands s.slot = true) (room : xs.length < s.slot.region.capacity) :
    push operands s x =
      some ⟨NativeMerge14.putEnd s.bytes s.slot.region s.slot.place xs.length x, s.slot, s.plan⟩ := by
  simp [push,planStep,read,guard,room]

theorem push_grow {operands s xs a rest} (x : WordInterval)
    (read : fetch s.bytes s.slot = some xs) (guard : allApart operands s.slot = true)
    (full : xs.length = s.slot.region.capacity) (response : s.plan = a::rest)
    (valid : Growth s.slot a) (keep : allApart operands (moved s.slot a) = true)
    (hole : VecPayload14.vacant s.bytes a.data a.capacity = true) :
    push operands s x = some
      ⟨NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
        (moved s.slot a).place xs.length x, moved s.slot a, rest⟩ := by
  simp [push,planStep,read,guard,full,response,valid,keep,hole]

theorem push_refused_plan {operands s x xs} (read : fetch s.bytes s.slot = some xs)
    (bad : planStep operands s.slot s.plan xs.length = none) : push operands s x = none := by
  simp [push,read,bad]

theorem push_refused_source {operands s x} (bad : fetch s.bytes s.slot = none) :
    push operands s x = none := by simp [push,bad]

theorem push_refused_occupied {operands s x xs a rest} (read : fetch s.bytes s.slot = some xs)
    (full : xs.length = s.slot.region.capacity) (plan : s.plan = a::rest)
    (bad : VecPayload14.vacant s.bytes a.data a.capacity = false) :
    push operands s x = none := by
  unfold push
  rw [read]
  cases step : planStep operands s.slot s.plan xs.length <;>
    simp [full,plan,bad]

theorem push_cases {operands s xs x out} (read : fetch s.bytes s.slot = some xs)
    (ran : push operands s x = some out) : Pushed operands s xs.length x out := by
  have le : xs.length ≤ s.slot.region.capacity := (NativeSet14.read_spec read).2.2.1.1
  by_cases guard : allApart operands s.slot = true
  · by_cases room : xs.length < s.slot.region.capacity
    · rw [push_spare x read guard room] at ran
      cases ran
      exact .spare guard room
    · have full : xs.length = s.slot.region.capacity := by omega
      cases plan : s.plan with
      | nil =>
        have bad : planStep operands s.slot s.plan xs.length = none := by
          simp [planStep,guard,full,plan]
        rw [push_refused_plan read bad] at ran
        contradiction
      | cons a rest =>
        by_cases valid : Growth s.slot a ∧ allApart operands (moved s.slot a) = true
        · cases hole : VecPayload14.vacant s.bytes a.data a.capacity with
          | false =>
            rw [push_refused_occupied read full plan hole] at ran
            contradiction
          | true =>
            rw [push_grow x read guard full plan valid.1 valid.2 hole] at ran
            cases ran
            exact .grow a rest guard full plan valid.1 valid.2 hole
        · have bad : planStep operands s.slot s.plan xs.length = none := by
            simp [planStep,guard,full,plan,valid]
          rw [push_refused_plan read bad] at ran
          contradiction
  · have bad : planStep operands s.slot s.plan xs.length = none := by simp [planStep,guard]
    rw [push_refused_plan read bad] at ran
    contradiction

theorem push_exact {operands s xs x out} (read : fetch s.bytes s.slot = some xs)
    (ran : push operands s x = some out) :
    fetch out.bytes out.slot = some (xs ++ [x]) := by
  cases push_cases read ran with
  | spare guard room => exact NativeMerge14.putEnd_exact x xs [] read (by simp) room
  | grow a rest guard full response valid keep hole =>
    have cap : s.slot.region.capacity+1 ≤ a.capacity := valid.2.1.1
    have room : xs.length < (moved s.slot a).region.capacity := show xs.length < a.capacity by omega
    exact NativeMerge14.putEnd_exact x xs [] (transplant_exact valid read full) (by simp) room

theorem push_planStep {operands s xs x out} (read : fetch s.bytes s.slot = some xs)
    (ran : push operands s x = some out) :
    planStep operands s.slot s.plan xs.length = some (out.slot,out.plan) := by
  cases push_cases read ran with
  | spare guard room => simp [planStep,guard,room]
  | grow a rest guard full response valid keep hole =>
    simp [planStep,guard,full,response,valid,keep]

theorem push_identity {operands s x out} (ran : push operands s x = some out) :
    out.slot.place.header = s.slot.place.header ∧ out.slot.region.owner = s.slot.region.owner ∧
    out.slot.place.owner = s.slot.place.owner := by
  obtain ⟨xs,read⟩ := push_loaded ran
  cases push_cases read ran <;> exact ⟨rfl,rfl,rfl⟩

theorem push_apart {operands s x out} (ran : push operands s x = some out) :
    allApart operands s.slot = true ∧ allApart operands out.slot = true := by
  obtain ⟨xs,read⟩ := push_loaded ran
  cases push_cases read ran with
  | spare guard _ => exact ⟨guard,guard⟩
  | grow _ _ guard _ _ _ keep _ => exact ⟨guard,keep⟩

theorem push_frame {operands s x out} (ran : push operands s x = some out) (q : Nat)
    (head : Outside s.slot.place.header 24 q)
    (old : Outside s.slot.region.data (8*s.slot.region.capacity) q)
    (new : Outside out.slot.region.data (8*out.slot.region.capacity) q) :
    out.bytes q = s.bytes q := by
  obtain ⟨xs,read⟩ := push_loaded ran
  cases push_cases read ran with
  | spare guard room =>
    apply NativeMerge14.putEnd_frame q head
    unfold Outside at old
    omega
  | grow a rest guard full response valid keep hole =>
    have cap := valid.2.1.1
    change s.slot.region.capacity+1 ≤ a.capacity at cap
    change Outside a.data (8*a.capacity) q at new
    unfold Outside at new
    have append : q < a.data+8*xs.length ∨ a.data+8*xs.length+8 ≤ q := by omega
    change NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
      (moved s.slot a).place xs.length x q = _
    rw [NativeMerge14.putEnd_frame (mem := transplant s.bytes s.slot a)
      (r := (moved s.slot a).region) (p := (moved s.slot a).place) (i := xs.length) (x := x)
      q head append]
    exact transplant_frame head old (by unfold Outside; omega)

theorem push_released {operands s xs x out} (read : fetch s.bytes s.slot = some xs)
    (ran : push operands s x = some out) (full : xs.length = s.slot.region.capacity) :
    (∀ q, s.slot.region.data ≤ q → q < s.slot.region.data+8*s.slot.region.capacity →
      out.bytes q = none) ∧
    out.slot.region.epoch = s.slot.region.epoch+1 ∧
    NativeSet14.read out.bytes out.slot.region s.slot.place = none ∧
    fetch out.bytes s.slot = none := by
  cases push_cases read ran with
  | spare guard room => omega
  | grow a rest guard filled response valid keep hole =>
    have h := (NativeSet14.read_spec read).1
    obtain ⟨_,oldHeader,_,_⟩ := NativeSet14.read_spec read
    obtain ⟨pos,align,bound,_⟩ := VecHeader14.read_valid _ _ _ oldHeader
    have cap := valid.2.1.1
    change s.slot.region.capacity+1 ≤ a.capacity at cap
    refine ⟨?_,rfl,?_,?_⟩
    · intro q lo hi
      have outside := disjoint_outside valid.2.2.2 lo hi
      have span := h.2.2.2
      have head : q < s.slot.place.header ∨ s.slot.place.header+24 ≤ q := by omega
      have tail : q < a.data+8*xs.length ∨ a.data+8*xs.length+8 ≤ q := by
        unfold Outside at outside
        omega
      change NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
        (moved s.slot a).place xs.length x q = none
      rw [NativeMerge14.putEnd_frame (mem := transplant s.bytes s.slot a)
        (r := (moved s.slot a).region) (p := (moved s.slot a).place) (i := xs.length) (x := x)
        q head tail]
      exact transplant_released h lo hi
    · apply NativeSet14.stale
      change s.slot.region.epoch+1 ≠ s.slot.place.epoch
      have epoch := h.2.2.1
      omega
    · change NativeSet14.read
        (NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
        (moved s.slot a).place xs.length x) s.slot.region s.slot.place = none
      have newLegal : (descriptor (moved s.slot a).region (xs.length+1)).legal := by
        rw [full]
        exact valid.2.1
      have hdr := VecHeader14.read_write
        (MirIntervalBytes14.writeInterval (transplant s.bytes s.slot a) (a.data+8*xs.length) x)
        s.slot.place.header (descriptor (moved s.slot a).region (xs.length+1)) pos align bound newLegal
      have diff : descriptor (moved s.slot a).region (xs.length+1) ≠
          descriptor s.slot.region (xs.length+1) := by
        intro eq
        have eqCap := congrArg VecHeader14.Header.capacity eq
        change a.capacity = s.slot.region.capacity at eqCap
        omega
      have hl :
          VecHeader14.read (NativeMerge14.putEnd (transplant s.bytes s.slot a)
            (moved s.slot a).region (moved s.slot a).place xs.length x) s.slot.place.header =
              some (descriptor (moved s.slot a).region (xs.length+1)) := hdr
      simp only [NativeSet14.read,h,ite_true,hl,Bind.bind,Option.bind_some]
      change (if descriptor (moved s.slot a).region (xs.length+1) =
        descriptor s.slot.region (xs.length+1) then _ else none) = none
      rw [ite_eq_right diff]

/-- For a full buffer, the bytes of each old element survive relocation
at the same offset. The appended element starts immediately after them. -/
theorem push_copied {operands s xs x out} (read : fetch s.bytes s.slot = some xs)
    (ran : push operands s x = some out) (full : xs.length = s.slot.region.capacity)
    {j : Nat} (lt : j < 8*xs.length) :
    out.bytes (out.slot.region.data+j) = s.bytes (s.slot.region.data+j) := by
  cases push_cases read ran with
  | spare guard room => omega
  | grow a rest guard filled response valid keep hole =>
    have cap := valid.2.1.1
    change s.slot.region.capacity+1 ≤ a.capacity at cap
    have head := disjoint_outside (disjoint_symm valid.2.2.1)
      (q := a.data+j) (by omega) (by omega)
    change NativeMerge14.putEnd (transplant s.bytes s.slot a) (moved s.slot a).region
      (moved s.slot a).place xs.length x (a.data+j) = _
    rw [NativeMerge14.putEnd_frame (mem := transplant s.bytes s.slot a)
      (r := (moved s.slot a).region) (p := (moved s.slot a).place) (i := xs.length) (x := x)
      (a.data+j) head (Or.inl (by change a.data+j < a.data+8*xs.length; omega))]
    exact transplant_bytes valid (by omega)

theorem push_preserved {operands s x out operand xs} (ran : push operands s x = some out)
    (member : operand ∈ operands) (read : fetch s.bytes operand = some xs) :
    fetch out.bytes operand = some xs := by
  obtain ⟨before,after⟩ := push_apart ran
  obtain ⟨_, hh, hd, dh, dd⟩ := (allApart_iff ..).mp before operand member
  obtain ⟨_, _, nh, _, nd⟩ := (allApart_iff ..).mp after operand member
  obtain ⟨cur,header,legal,payload⟩ := NativeSet14.read_spec read
  have heq : VecHeader14.read out.bytes operand.place.header =
      VecHeader14.read s.bytes operand.place.header := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ _ _ _ (fun q lo hi =>
      push_frame ran q (disjoint_outside hh lo hi) (disjoint_outside hd lo hi)
        (disjoint_outside nh lo hi))]
  have peq : VecPayload14.read out.bytes operand.region.data xs.length =
      VecPayload14.read s.bytes operand.region.data xs.length := by
    apply VecPayload14.read_congr
    intro q lo hi
    have cap : xs.length ≤ operand.region.capacity := legal.1
    have lim : q < operand.region.data+8*operand.region.capacity := by omega
    exact push_frame ran q (disjoint_outside dh lo lim) (disjoint_outside dd lo lim)
      (disjoint_outside nd lo lim)
  simp [fetch,NativeSet14.read,cur,heq,header,descriptor,peq,payload]

theorem fold_exact {operands s xs ys out} (read : fetch s.bytes s.slot = some xs)
    (ran : fold operands s ys = some out) :
    fetch out.bytes out.slot = some (xs ++ ys) := by
  induction ys generalizing s xs with
  | nil => cases ran; simpa using read
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    simpa only [List.append_assoc,List.singleton_append] using ih (push_exact read one) rest

theorem fold_preserved {operands s ys out operand xs} (ran : fold operands s ys = some out)
    (member : operand ∈ operands) (read : fetch s.bytes operand = some xs) :
    fetch out.bytes operand = some xs := by
  induction ys generalizing s with
  | nil => cases ran; exact read
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih rest (push_preserved one member read)

theorem fold_identity {operands s ys out} (ran : fold operands s ys = some out) :
    out.slot.place.header = s.slot.place.header ∧ out.slot.region.owner = s.slot.region.owner ∧
    out.slot.place.owner = s.slot.place.owner := by
  induction ys generalizing s with
  | nil => cases ran; exact ⟨rfl,rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mh,mo,mp⟩ := push_identity one
    obtain ⟨oh,oo,op⟩ := ih rest
    exact ⟨oh.trans mh,oo.trans mo,op.trans mp⟩

theorem fold_schedule {operands s xs ys out} (read : fetch s.bytes s.slot = some xs)
    (ran : fold operands s ys = some out) :
    schedule operands s.slot s.plan xs.length ys.length = some (out.slot,out.plan) := by
  induction ys generalizing s xs with
  | nil => cases ran; rfl
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    have len : (xs ++ [y]).length = xs.length+1 := by simp
    simpa [schedule,push_planStep read one,len] using ih (push_exact read one) rest

theorem fold_capacity {operands s xs ys out} (read : fetch s.bytes s.slot = some xs)
    (ran : fold operands s ys = some out) : xs.length+ys.length ≤ out.slot.region.capacity := by
  have cap : (xs ++ ys).length ≤ out.slot.region.capacity :=
    (NativeSet14.read_spec (fold_exact read ran)).2.2.1.1
  simpa only [List.length_append] using cap

def Allocation.apart (a b : Allocation) : Prop :=
  disjoint a.data (8*a.capacity) b.data (8*b.capacity)

/-- All reserved responses refer to free spans outside the initial slot.
Pairwise disjointness ensures that taking one response preserves every
later reservation. The full extent of a response is reserved. -/
def Fresh (s : State) : Prop :=
  (∀ a ∈ s.plan, VecPayload14.vacant s.bytes a.data a.capacity = true ∧
    disjoint s.slot.place.header 24 a.data (8*a.capacity) ∧
    disjoint s.slot.region.data (8*s.slot.region.capacity) a.data (8*a.capacity)) ∧
  s.plan.Pairwise Allocation.apart

def PlanReady (operands : List Slot) (s : State) (len count : Nat) : Prop :=
  Fresh s ∧ (schedule operands s.slot s.plan len count).isSome = true

theorem push_attempt {operands s xs x next rest} (read : fetch s.bytes s.slot = some xs)
    (fresh : Fresh s)
    (scheduled : planStep operands s.slot s.plan xs.length = some (next,rest)) :
    ∃ out, push operands s x = some out := by
  have live : allApart operands s.slot = true := by
    by_contra bad
    simp [planStep,bad] at scheduled
  by_cases room : xs.length < s.slot.region.capacity
  · exact ⟨_,push_spare x read live room⟩
  · have le : xs.length ≤ s.slot.region.capacity := (NativeSet14.read_spec read).2.2.1.1
    have full : xs.length = s.slot.region.capacity := by omega
    cases plan : s.plan with
    | nil => simp [planStep,live,full,plan] at scheduled
    | cons a rest =>
      have valid : Growth s.slot a ∧ allApart operands (moved s.slot a) = true := by
        by_contra bad
        simp [planStep,live,full,plan,bad] at scheduled
      have hole := (fresh.1 a (by simp [plan])).1
      exact ⟨_,push_grow x read live full plan valid.1 valid.2 hole⟩

theorem push_fresh {operands s x out} (ran : push operands s x = some out)
    (fresh : Fresh s) : Fresh out := by
  obtain ⟨xs,read⟩ := push_loaded ran
  have fs := push_frame ran
  cases push_cases read ran with
  | spare guard room =>
    refine ⟨?_,fresh.2⟩
    intro a member
    obtain ⟨hole,hd,dd⟩ := fresh.1 a member
    refine ⟨?_,hd,dd⟩
    rw [VecPayload14.vacant_iff] at hole ⊢
    intro j lt
    have head := disjoint_outside (disjoint_symm hd) (q := a.data+j) (by omega) (by omega)
    have data := disjoint_outside (disjoint_symm dd) (q := a.data+j) (by omega) (by omega)
    exact (fs _ head data data).trans (hole j lt)
  | grow a rest guard full response valid keep hole =>
    have pair := fresh.2
    rw [response,List.pairwise_cons] at pair
    refine ⟨?_,pair.2⟩
    intro b member
    obtain ⟨uninit,hd,dd⟩ := fresh.1 b (by rw [response]; simp [member])
    have new : disjoint a.data (8*a.capacity) b.data (8*b.capacity) := pair.1 b member
    refine ⟨?_,hd,new⟩
    rw [VecPayload14.vacant_iff] at uninit ⊢
    intro j lt
    have head := disjoint_outside (disjoint_symm hd) (q := b.data+j) (by omega) (by omega)
    have old := disjoint_outside (disjoint_symm dd) (q := b.data+j) (by omega) (by omega)
    have target := disjoint_outside (disjoint_symm new) (q := b.data+j) (by omega) (by omega)
    exact (fs _ head old target).trans (uninit j lt)

theorem fold_attempt {operands s xs ys} (read : fetch s.bytes s.slot = some xs)
    (ready : PlanReady operands s xs.length ys.length) :
    ∃ out, fold operands s ys = some out := by
  induction ys generalizing s xs with
  | nil => exact ⟨s,rfl⟩
  | cons y ys ih =>
    obtain ⟨fresh,accepted⟩ := ready
    cases step : planStep operands s.slot s.plan xs.length with
    | none => simp [schedule,step] at accepted
    | some next =>
      obtain ⟨d,rest⟩ := next
      obtain ⟨mid,one⟩ := push_attempt read fresh step
      have same := Option.some.inj ((push_planStep read one).symm.trans step)
      rcases Prod.mk.inj same with ⟨eqD,eqP⟩
      have scheduleNext :
          (schedule operands mid.slot mid.plan (xs.length+1) ys.length).isSome = true := by
        rw [eqD,eqP]
        simpa [schedule,step] using accepted
      have readyNext : PlanReady operands mid (xs ++ [y]).length ys.length :=
        ⟨push_fresh one fresh,by simpa using scheduleNext⟩
      obtain ⟨out,ran⟩ := ih (push_exact read one) readyNext
      exact ⟨out,by simp [fold,one,ran]⟩

theorem push_plan_subset {operands s x out} (ran : push operands s x = some out) :
    ∀ a, ∀ (_mem : a ∈ out.plan), a ∈ s.plan := by
  obtain ⟨xs,read⟩ := push_loaded ran
  cases push_cases read ran with
  | spare guard room => exact fun _ h => h
  | grow a rest guard full response valid keep hole =>
    intro b member
    rw [response]
    exact List.mem_cons_of_mem _ member

theorem push_footprint {operands s x out q} (ran : push operands s x = some out)
    (head : Outside s.slot.place.header 24 q)
    (old : Outside s.slot.region.data (8*s.slot.region.capacity) q)
    (plan : ∀ a ∈ s.plan, Outside a.data (8*a.capacity) q) :
    out.bytes q = s.bytes q ∧ Outside out.slot.region.data (8*out.slot.region.capacity) q := by
  obtain ⟨xs,read⟩ := push_loaded ran
  have fs := push_frame ran q head old
  cases push_cases read ran with
  | spare guard room => exact ⟨fs old,old⟩
  | grow a rest guard full response valid keep hole =>
    have h := plan a (by simp [response])
    exact ⟨fs h,h⟩

theorem fold_frame {operands s ys out} (ran : fold operands s ys = some out) (q : Nat)
    (head : Outside s.slot.place.header 24 q)
    (old : Outside s.slot.region.data (8*s.slot.region.capacity) q)
    (plan : ∀ a ∈ s.plan, Outside a.data (8*a.capacity) q) :
    out.bytes q = s.bytes q := by
  induction ys generalizing s with
  | nil => cases ran; rfl
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨unchanged,data⟩ := push_footprint one head old plan
    have headMid : Outside mid.slot.place.header 24 q := by
      rw [(push_identity one).1]
      exact head
    exact (ih rest headMid data (fun a member => plan a (push_plan_subset one a member))).trans unchanged

end RegexRel.SourceMatch.Trust.NativeGrow14
