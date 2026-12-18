module

public import Init
public import RegexRel.RegContract

@[expose] public section

namespace RegexRel.Outer

abbrev Key := List Nat

inductive Status where
  | found | exhausted | timeout | limit (key : Key)

structure Report where
  status : Status
  witness : Option String
  relation : Option String
  visited : Nat
  generated : Nat
  millis : Nat
  extraction : Nat

inductive Cell (α σ : Type) where
  | engine | subject | config
  | instant (reads : Nat)
  | word (n : Nat)
  | duration (n : Nat)
  | key (v : Key)
  | table (t : σ)
  | iter (xs : List α)
  | item (x : Option α)
  | scalar (x : α)
  | ptr (mutable : Bool) (addr : Nat)
  | slice (addr : Nat)
  | bit (b : Bool)
  | status (v : Status)
  | owned (t : String)
  | field (s : Option String)
  | result (o : Report)

abbrev Store (α σ : Type) := Nat → Option (Cell α σ)
variable {α σ : Type}
def put (s : Store α σ) (i : Nat) (x : Cell α σ) : Store α σ :=
  fun j => if i = j then some x else s j

theorem write_exact (s : Store α σ) (i : Nat) (x : Cell α σ) :
    put s i x i = some x ∧ ∀ j, i ≠ j → put s i x j = s j := by
  constructor
  · simp [put]
  · intro j h
    simp [put,h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def erase (s : Store α σ) (i : Nat) : Store α σ :=
  fun j => if i = j then none else s j

theorem erase_exact (s : Store α σ) (i j : Nat) :
    erase s i j = none ↔ i = j ∨ s j = none := by
  by_cases h : i = j <;> simp [erase,h]

theorem overwrite (s : Store α σ) (i : Nat) (x : Cell α σ) :
    put (erase s i) i x = put s i x ∧ erase (put s i x) i = erase s i := by
  constructor <;> funext j <;> by_cases h : i = j <;> simp [put,erase,h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def takeAt (s : Store α σ) (i : Nat) : Option (Cell α σ × Store α σ) :=
  (s i).map fun x => (x,erase s i)

theorem move_iff (s t : Store α σ) (i : Nat) (x : Cell α σ) :
    takeAt s i = some (x,t) ↔ s i = some x ∧ t = erase s i := by
  cases h : s i <;> simp [takeAt,h,eq_comm]

theorem no_reuse {s t : Store α σ} {i x} (h : takeAt s i = some (x,t)) :
    takeAt t i = none := by
  rw [((move_iff ..).mp h).2]
  simp [takeAt,erase]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def deref (s : Store α σ) (p : Nat) : Option (Cell α σ) := do
  let .ptr _ i ← s p | none
  s i

theorem live_borrow (s : Store α σ) (p i : Nat) (m : Bool) (h : p ≠ i) :
    deref (put s p (.ptr m i)) p = s i := by
  simp [deref,put,h]

theorem dead_referent (s : Store α σ) (p i : Nat) (m : Bool) (h : p ≠ i) :
    deref (erase (put s p (.ptr m i)) i) p = none := by
  simp [deref,put,erase,Ne.symm h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def exclusive (s : Store α σ) (p : Nat) : Option Nat := do
  let .ptr true i ← s p | none
  return i

theorem write_access (s : Store α σ) (p i : Nat) (m : Bool) :
    exclusive (put s p (.ptr m i)) p = some i ↔ m = true := by
  cases m <;> simp [exclusive,put]

theorem shared_denied (s : Store α σ) (p i : Nat) :
    exclusive (put s p (.ptr false i)) p = none := by
  simp [exclusive,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def advance (s : Store α σ) (p dst : Nat) : Option (Store α σ) := do
  let i ← exclusive s p
  let .iter xs ← s i | none
  return put (put s i (.iter xs.tail)) dst (.item xs.head?)

theorem next_step {s : Store α σ} {p i : Nat} {xs : List α}
    (hp : s p = some (.ptr true i)) (hi : s i = some (.iter xs)) (dst : Nat) :
    advance s p dst = some (put (put s i (.iter xs.tail)) dst (.item xs.head?)) := by
  simp [advance,exclusive,hp,hi]

theorem next_preserves_order (xs : List α) : xs.head?.toList ++ xs.tail = xs := by
  cases xs <;> rfl

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


structure World (α σ : Type) where
  subject : String
  letters : List α
  nanos : Nat → Nat
  deadline : Nat
  initial : Option Key
  empty : σ
  insertKey : Key → σ → σ
  size : σ → Nat
  accept : Key → Option Bool

def elapsed (w : World α σ) (s : Store α σ) (p dst : Nat) : Option (Store α σ) := do
  let .ptr false i ← s p | none
  let .instant n ← s i | none
  return put (put (erase s p) i (.instant (n+1))) dst (.duration (w.nanos n))

theorem sample {s : Store α σ} {p i n : Nat} (w : World α σ)
    (hp : s p = some (.ptr false i)) (hi : s i = some (.instant n)) (dst : Nat) :
    elapsed w s p dst =
      some (put (put (erase s p) i (.instant (n+1))) dst (.duration (w.nanos n))) := by
  simp [elapsed,hp,hi]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def millis (s : Store α σ) (p dst : Nat) : Option (Store α σ) := do
  let .duration n ← deref s p | none
  return put (erase s p) dst (.word (n / 1000000))

theorem threshold (d n : Nat) : d * 1000000 ≤ n ↔ d ≤ n / 1000000 :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).symm

theorem read_millis {s : Store α σ} {p n : Nat} (h : deref s p = some (.duration n)) (dst : Nat) :
    millis s p dst = some (put (erase s p) dst (.word (n / 1000000))) := by
  simp [millis,h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def retired (s : Store α σ) (a b c d e f : Nat) (consume : Bool) :=
  let t := erase (erase (erase (erase (erase s a) b) c) d) e
  if consume then erase t f else t

def pack (s : Store α σ) (dst a b c d e f : Nat) (consume : Bool) : Option (Store α σ) := do
  let .status st ← s a | none
  let .field wit ← s b | none
  let .field rel ← s c | none
  let .word seen ← s d | none
  let .word generated ← s e | none
  let .word time ← s f | none
  return put (retired s a b c d e f consume) dst
    (.result ⟨st,wit,rel,seen,generated,time,0⟩)

theorem pack_exact {s : Store α σ} {a b c d e f st wit rel seen generated time}
    (ha : s a = some (.status st)) (hb : s b = some (.field wit)) (hc : s c = some (.field rel))
    (hd : s d = some (.word seen)) (he : s e = some (.word generated)) (hf : s f = some (.word time))
    (dst : Nat) (consume : Bool) :
    pack s dst a b c d e f consume = some (put (retired s a b c d e f consume) dst
      (.result ⟨st,wit,rel,seen,generated,time,0⟩)) := by
  simp [pack,ha,hb,hc,hd,he,hf]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


abbrev Point (α σ : Type) := Nat × Store α σ
abbrev Plan := Nat → List Nat
abbrev Handler (α σ : Type) := World α σ → Store α σ → List Nat → Option (Point α σ)

def returned (s : Store α σ) : Option Report := do
  let none := s 8 | none
  let none := s 7 | none
  let .result o ← s 0 | none
  return o

theorem after_drop {s : Store α σ} {o : Report} (h : s 0 = some (.result o)) :
    returned (erase (erase s 8) 7) = some o := by
  simp [returned,erase,h]

theorem no_early_return {s : Store α σ} {x : Cell α σ}
    (h : s 8 = some x ∨ s 7 = some x) : returned s = none := by
  rcases h with h | h
  · simp [returned,h]
  · cases hx : s 8 <;> simp [returned,hx,h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b0 : Handler α σ := fun _w s xs =>
  match xs with
  | [dst] => do
      return (1,put s dst (.instant 0))
  | _ => none

theorem block0 (w : World α σ) (s : Store α σ)
    : b0 w s [4] =
      some (1,put s 4 (.instant 0)) := by
  rfl

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b1 : Handler α σ := fun w s xs =>
  match xs with
  | [tmp, cfg, dst, src] => do
      let .config ← s cfg | none
      let t := put s tmp (.word w.deadline)
      let .word n ← t src | none
      return (2,put (erase t src) dst (.duration (n * 1000000)))
  | _ => none

theorem block1 (w : World α σ) (s : Store α σ) (h : s 3 = some .config)
    : b1 w s [6, 3, 5, 6] =
      some (2,put (erase (put s 6 (.word w.deadline)) 6) 5 (.duration (w.deadline * 1000000))) := by
  simp [b1, *,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b2 : Handler α σ := fun w s xs =>
  match xs with
  | [dst, arg] => do
      let .engine ← s arg | none
      let k ← w.initial
      return (3,put s dst (.key k))
  | _ => none

theorem block2 (w : World α σ) (s : Store α σ) {k : Key} (hg : s 1 = some .engine) (hk : w.initial = some k)
    : b2 w s [7, 1] =
      some (3,put s 7 (.key k)) := by
  simp [b2, *]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b3 : Handler α σ := fun w s xs =>
  match xs with
  | [dst] => do
      return (4,put s dst (.table w.empty))
  | _ => none

theorem block3 (w : World α σ) (s : Store α σ)
    : b3 w s [8] =
      some (4,put s 8 (.table w.empty)) := by
  rfl

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b4 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, tab, q, cur, dst, arg] => do
      let t := put (put s p (.ptr true tab)) q (.ptr false cur)
      let .key k ← deref t arg | none
      return (5,put (erase t arg) dst (.key k))
  | _ => none

theorem block4 (w : World α σ) (s : Store α σ) {k : Key} (h : s 7 = some (.key k))
    : b4 w s [10, 8, 12, 7, 11, 12] =
      some (5,put (erase (put (put s 10 (.ptr true 8)) 12 (.ptr false 7)) 12) 11 (.key k)) := by
  simp [b4, *,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b5 : Handler α σ := fun w s xs =>
  match xs with
  | [dst, p, arg] => do
      let addr ← exclusive s p
      let .table t ← s addr | none
      let .key k ← s arg | none
      let u := w.insertKey k t
      return (6,put (put (erase (erase s p) arg) addr (.table u)) dst (.bit (decide (w.size t < w.size u))))
  | _ => none

theorem block5 (w : World α σ) (s : Store α σ) {k : Key} {t : σ} (hp : s 10 = some (.ptr true 8))
    (ht : s 8 = some (.table t)) (hk : s 11 = some (.key k))
    : b5 w s [9, 10, 11] =
      some (6,put (put (erase (erase s 10) 11) 8 (.table (w.insertKey k t))) 9 (.bit (decide (w.size t < w.size (w.insertKey k t))))) := by
  simp [b5, *,exclusive]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b6 : Handler α σ := fun w s xs =>
  match xs with
  | [n, dst, src] => do
      let t := put s n (.word 0)
      let .subject ← t src | none
      return (7,put t dst (.iter w.letters))
  | _ => none

theorem block6 (w : World α σ) (s : Store α σ) (h : s 2 = some .subject)
    : b6 w s [13, 15, 2] =
      some (7,put (put s 13 (.word 0)) 15 (.iter w.letters)) := by
  simp [b6, *,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b7 : Handler α σ := fun _w s xs =>
  match xs with
  | [dst, src] => do
      let (.iter xs,t) ← takeAt s src | none
      return (8,put t dst (.iter xs))
  | _ => none

theorem block7 (w : World α σ) (s : Store α σ) {xs : List α} (h : s 15 = some (.iter xs))
    : b7 w s [14, 15] =
      some (8,put (erase s 15) 14 (.iter xs)) := by
  simp [b7, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b8 : Handler α σ := fun _w s xs =>
  match xs with
  | [dst, src] => do
      let (.iter xs,t) ← takeAt s src | none
      return (9,put t dst (.iter xs))
  | _ => none

theorem block8 (w : World α σ) (s : Store α σ) {xs : List α} (h : s 14 = some (.iter xs))
    : b8 w s [16, 14] =
      some (9,put (erase s 14) 16 (.iter xs)) := by
  simp [b8, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b9 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, it, dst, arg] => do
      let t ← advance (put s p (.ptr true it)) arg dst
      return (10,t)
  | _ => none

theorem block9 (w : World α σ) (s : Store α σ) {xs : List α} (h : s 16 = some (.iter xs))
    : b9 w s [18, 16, 17, 18] =
      some (10,put (put (put s 18 (.ptr true 16)) 16 (.iter xs.tail)) 17 (.item xs.head?)) := by
  simp [b9, *,advance,exclusive,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b10 : Handler α σ := fun _w s xs =>
  match xs with
  | [tmp, arg, src] => do
      let .item x ← s arg | none
      let t := put s tmp (.word (if x.isSome then 1 else 0))
      let (.word d,u) ← takeAt t src | none
      return ((if d = 0 then 13 else if d = 1 then 12 else 11),u)
  | _ => none

theorem block10 (w : World α σ) (s : Store α σ) {x : Option α} (h : s 17 = some (.item x))
    : b10 w s [19, 17, 19] =
      some ((if x.isSome then 12 else 13),erase (put s 19 (.word (if x.isSome then 1 else 0))) 19) := by
  cases x <;> simp [b10,h,put,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b11 : Handler α σ := fun _w _s xs =>
  match xs with
  | [] => do
      none
  | _ => none

theorem block11 (w : World α σ) (s : Store α σ)
    : b11 w s [] =
      none := by
  rfl

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b12 : Handler α σ := fun w s xs =>
  match xs with
  | [dstA, item, p, tm, dst, arg] => do
      let .item (some a) ← s item | none
      let u := put s dstA (.scalar a)
      let t ← elapsed w (put u p (.ptr false tm)) arg dst
      return (14,t)
  | _ => none

theorem block12 (w : World α σ) (s : Store α σ) {a : α} (ha : s 17 = some (.item (some a))) {n : Nat} (h : s 4 = some (.instant n))
    : b12 w s [20, 17, 24, 4, 23, 24] =
      some (14,put (put (erase (put (put s 20 (.scalar a)) 24 (.ptr false 4)) 24) 4 (.instant (n+1))) 23 (.duration (w.nanos n))) := by
  simp [b12, *,elapsed,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b13 : Handler α σ := fun w s xs =>
  match xs with
  | [p, tm, dst, arg] => do
      let t ← elapsed w (put s p (.ptr false tm)) arg dst
      return (35,t)
  | _ => none

theorem block13 (w : World α σ) (s : Store α σ) {n : Nat} (h : s 4 = some (.instant n))
    : b13 w s [65, 4, 64, 65] =
      some (35,put (put (erase (put s 65 (.ptr false 4)) 65) 4 (.instant (n+1))) 64 (.duration (w.nanos n))) := by
  simp [b13, *,elapsed,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b14 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, dur, q, bound, dst, l, r] => do
      let t := put (put s p (.ptr false dur)) q (.ptr false bound)
      let .duration a ← deref t l | none
      let .duration b ← deref t r | none
      return (15,put (erase (erase t l) r) dst (.bit (decide (b ≤ a))))
  | _ => none

theorem block14 (w : World α σ) (s : Store α σ) {a b : Nat} (ha : s 23 = some (.duration a)) (hb : s 5 = some (.duration b))
    : b14 w s [22, 23, 25, 5, 21, 22, 25] =
      some (15,put (erase (erase (put (put s 22 (.ptr false 23)) 25 (.ptr false 5)) 22) 25) 21 (.bit (decide (b ≤ a)))) := by
  simp [b14, *,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b15 : Handler α σ := fun _w s xs =>
  match xs with
  | [arg] => do
      let (.bit b,t) ← takeAt s arg | none
      return ((if b then 16 else 20),t)
  | _ => none

theorem block15 (w : World α σ) (s : Store α σ) {b : Bool} (h : s 21 = some (.bit b))
    : b15 w s [21] =
      some ((if b then 16 else 20),erase s 21) := by
  simp [b15, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b16 : Handler α σ := fun w s xs =>
  match xs with
  | [a, b, c, p, tab, dst, arg] => do
      let t := put (put (put (put s a (.status .timeout)) b (.field none)) c (.field none)) p (.ptr false tab)
      let .table set ← deref t arg | none
      return (17,put (erase t arg) dst (.word (w.size set)))
  | _ => none

theorem block16 (w : World α σ) (s : Store α σ) {t : σ} (h : s 8 = some (.table t))
    : b16 w s [26, 27, 28, 30, 8, 29, 30] =
      some (17,put (erase (put (put (put (put s 26 (.status .timeout)) 27 (.field none)) 28 (.field none)) 30 (.ptr false 8)) 30) 29 (.word (w.size t))) := by
  simp [b16, *,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b17 : Handler α σ := fun w s xs =>
  match xs with
  | [gen, src, p, tm, dst, arg] => do
      let .word k ← s src | none
      let u := put s gen (.word k)
      let t ← elapsed w (put u p (.ptr false tm)) arg dst
      return (18,t)
  | _ => none

theorem block17 (w : World α σ) (s : Store α σ) {k : Nat} (hk : s 13 = some (.word k)) {n : Nat} (h : s 4 = some (.instant n))
    : b17 w s [31, 13, 35, 4, 34, 35] =
      some (18,put (put (erase (put (put s 31 (.word k)) 35 (.ptr false 4)) 35) 4 (.instant (n+1))) 34 (.duration (w.nanos n))) := by
  simp [b17, *,elapsed,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b18 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, src, dst, arg] => do
      let t ← millis (put s p (.ptr false src)) arg dst
      return (19,t)
  | _ => none

theorem block18 (w : World α σ) (s : Store α σ) {n : Nat} (h : s 34 = some (.duration n))
    : b18 w s [33, 34, 32, 33] =
      some (19,put (erase (put s 33 (.ptr false 34)) 33) 32 (.word (n / 1000000))) := by
  simp [b18, *,millis,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b19 : Handler α σ := fun _w s xs =>
  match xs with
  | [dst, a, b, c, d, e, f] => do
      let t ← pack s dst a b c d e f true
      return (47,t)
  | _ => none

theorem block19 (w : World α σ) (s : Store α σ) {st wi rel v n m} (h1 : s 26 = some (.status st))
    (h2 : s 27 = some (.field wi)) (h3 : s 28 = some (.field rel))
    (h4 : s 29 = some (.word v)) (h5 : s 31 = some (.word n))
    (h6 : s 32 = some (.word m))
    : b19 w s [0, 26, 27, 28, 29, 31, 32] =
      some (47,put (retired s 26 27 28 29 31 32 true) 0 (.result ⟨st,wi,rel,v,n,m,0⟩)) := by
  simp [b19, *,pack]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b35 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, src, dst, arg] => do
      let t ← millis (put s p (.ptr false src)) arg dst
      return (36,t)
  | _ => none

theorem block35 (w : World α σ) (s : Store α σ) {n : Nat} (h : s 64 = some (.duration n))
    : b35 w s [63, 64, 62, 63] =
      some (36,put (erase (put s 63 (.ptr false 64)) 63) 62 (.word (n / 1000000))) := by
  simp [b35, *,millis,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b36 : Handler α σ := fun _w s xs =>
  match xs with
  | [p, key, dst, arg] => do
      let t := put s p (.ptr false key)
      let .ptr false addr ← t arg | none
      let .key _ ← t addr | none
      return (37,put t dst (.slice addr))
  | _ => none

theorem block36 (w : World α σ) (s : Store α σ) {k : Key} (h : s 7 = some (.key k))
    : b36 w s [68, 7, 67, 68] =
      some (37,put (put s 68 (.ptr false 7)) 67 (.slice 7)) := by
  simp [b36, *,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b37 : Handler α σ := fun w s xs =>
  match xs with
  | [dst, graph, arg] => do
      let .engine ← s graph | none
      let .slice i ← s arg | none
      let .key k ← s i | none
      let b ← w.accept k
      return (38,put s dst (.bit b))
  | _ => none

theorem block37 (w : World α σ) (s : Store α σ) {k : Key} {b : Bool} (g : s 1 = some .engine)
    (p : s 67 = some (.slice 7)) (v : s 7 = some (.key k)) (ok : w.accept k = some b)
    : b37 w s [66, 1, 67] =
      some (38,put s 66 (.bit b)) := by
  simp [b37, *]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b38 : Handler α σ := fun _w s xs =>
  match xs with
  | [arg] => do
      let (.bit b,t) ← takeAt s arg | none
      return ((if b then 39 else 43),t)
  | _ => none

theorem block38 (w : World α σ) (s : Store α σ) {b : Bool} (h : s 66 = some (.bit b))
    : b38 w s [66] =
      some ((if b then 39 else 43),erase s 66) := by
  simp [b38, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b39 : Handler α σ := fun w s xs =>
  match xs with
  | [status, dst, src] => do
      let t := put s status (.status .found)
      let .subject ← t src | none
      return (40,put t dst (.owned w.subject))
  | _ => none

theorem block39 (w : World α σ) (s : Store α σ) (h : s 2 = some .subject)
    : b39 w s [69, 71, 2] =
      some (40,put (put s 69 (.status .found)) 71 (.owned w.subject)) := by
  simp [b39, *,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b40 : Handler α σ := fun _w s xs =>
  match xs with
  | [dst, src, tmp, rel, arg] => do
      let (.owned v,t) ← takeAt s src | none
      let u := put (put t dst (.field (some v))) tmp (.owned "in_language")
      let (.owned r,z) ← takeAt u arg | none
      return (41,put z rel (.owned r))
  | _ => none

theorem block40 (w : World α σ) (s : Store α σ) {v : String} (h : s 71 = some (.owned v))
    : b40 w s [70, 71, 74, 73, 74] =
      some (41,put (erase (put (put (erase s 71) 70 (.field (some v))) 74 (.owned "in_language")) 74) 73 (.owned "in_language")) := by
  simp [b40, *,takeAt,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b41 : Handler α σ := fun w s xs =>
  match xs with
  | [dst, src, p, tab, count, arg] => do
      let (.owned v,t) ← takeAt s src | none
      let u := put (put t dst (.field (some v))) p (.ptr false tab)
      let .table set ← deref u arg | none
      return (42,put (erase u arg) count (.word (w.size set)))
  | _ => none

theorem block41 (w : World α σ) (s : Store α σ) {v : String} {t : σ} (h : s 73 = some (.owned v)) (ht : s 8 = some (.table t))
    : b41 w s [72, 73, 76, 8, 75, 76] =
      some (42,put (erase (put (put (erase s 73) 72 (.field (some v))) 76 (.ptr false 8)) 76) 75 (.word (w.size t))) := by
  simp [b41, *,takeAt,deref,put,erase]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b42 : Handler α σ := fun _w s xs =>
  match xs with
  | [tmp, src, dst, a, b, c, d, e, f] => do
      let .word n ← s src | none
      let u := put s tmp (.word n)
      let t ← pack u dst a b c d e f false
      return (45,t)
  | _ => none

theorem block42 (w : World α σ) (s : Store α σ) {st wi rel v n m} (h1 : s 69 = some (.status st))
    (h2 : s 70 = some (.field wi)) (h3 : s 72 = some (.field rel))
    (h4 : s 75 = some (.word v)) (h5 : s 13 = some (.word n))
    (h6 : s 62 = some (.word m))
    : b42 w s [77, 13, 0, 69, 70, 72, 75, 77, 62] =
      some (45,put (retired (put s 77 (.word n)) 69 70 72 75 77 62 false) 0 (.result ⟨st,wi,rel,v,n,m,0⟩)) := by
  simp [b42, *,pack,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b43 : Handler α σ := fun w s xs =>
  match xs with
  | [a, b, c, p, tab, dst, arg] => do
      let t := put (put (put (put s a (.status .exhausted)) b (.field none)) c (.field none)) p (.ptr false tab)
      let .table set ← deref t arg | none
      return (44,put (erase t arg) dst (.word (w.size set)))
  | _ => none

theorem block43 (w : World α σ) (s : Store α σ) {t : σ} (h : s 8 = some (.table t))
    : b43 w s [78, 79, 80, 82, 8, 81, 82] =
      some (44,put (erase (put (put (put (put s 78 (.status .exhausted)) 79 (.field none)) 80 (.field none)) 82 (.ptr false 8)) 82) 81 (.word (w.size t))) := by
  simp [b43, *,deref,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b44 : Handler α σ := fun _w s xs =>
  match xs with
  | [tmp, src, dst, a, b, c, d, e, f] => do
      let .word n ← s src | none
      let u := put s tmp (.word n)
      let t ← pack u dst a b c d e f false
      return (45,t)
  | _ => none

theorem block44 (w : World α σ) (s : Store α σ) {st wi rel v n m} (h1 : s 78 = some (.status st))
    (h2 : s 79 = some (.field wi)) (h3 : s 80 = some (.field rel))
    (h4 : s 81 = some (.word v)) (h5 : s 13 = some (.word n))
    (h6 : s 62 = some (.word m))
    : b44 w s [83, 13, 0, 78, 79, 80, 81, 83, 62] =
      some (45,put (retired (put s 83 (.word n)) 78 79 80 81 83 62 false) 0 (.result ⟨st,wi,rel,v,n,m,0⟩)) := by
  simp [b44, *,pack,put]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b45 : Handler α σ := fun _w s xs =>
  match xs with
  | [src] => do
      let (.table _,t) ← takeAt s src | none
      return (46,t)
  | _ => none

theorem block45 (w : World α σ) (s : Store α σ) {x : σ} (h : s 8 = some (.table x))
    : b45 w s [8] =
      some (46,erase s 8) := by
  simp [b45, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b46 : Handler α σ := fun _w s xs =>
  match xs with
  | [src] => do
      let (.key _,t) ← takeAt s src | none
      return (49,t)
  | _ => none

theorem block46 (w : World α σ) (s : Store α σ) {x : Key} (h : s 7 = some (.key x))
    : b46 w s [7] =
      some (49,erase s 7) := by
  simp [b46, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b47 : Handler α σ := fun _w s xs =>
  match xs with
  | [src] => do
      let (.table _,t) ← takeAt s src | none
      return (48,t)
  | _ => none

theorem block47 (w : World α σ) (s : Store α σ) {x : σ} (h : s 8 = some (.table x))
    : b47 w s [8] =
      some (48,erase s 8) := by
  simp [b47, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b48 : Handler α σ := fun _w s xs =>
  match xs with
  | [src] => do
      let (.key _,t) ← takeAt s src | none
      return (49,t)
  | _ => none

theorem block48 (w : World α σ) (s : Store α σ) {x : Key} (h : s 7 = some (.key x))
    : b48 w s [7] =
      some (49,erase s 7) := by
  simp [b48, *,takeAt]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}

/-- Operands appear in compiler order, including independent occurrences of each local. -/
def b49 : Handler α σ := fun _w s xs =>
  match xs with
  | [] => do
      let _ ← returned s
      return (50,s)
  | _ => none

theorem block49 (w : World α σ) (s : Store α σ) {o : Report} (h : returned s = some o)
    : b49 w s [] =
      some (50,s) := by
  simp [b49, *]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def layout : Plan
  | 0 => [4]
  | 1 => [6, 3, 5, 6]
  | 2 => [7, 1]
  | 3 => [8]
  | 4 => [10, 8, 12, 7, 11, 12]
  | 5 => [9, 10, 11]
  | 6 => [13, 15, 2]
  | 7 => [14, 15]
  | 8 => [16, 14]
  | 9 => [18, 16, 17, 18]
  | 10 => [19, 17, 19]
  | 11 => []
  | 12 => [20, 17, 24, 4, 23, 24]
  | 13 => [65, 4, 64, 65]
  | 14 => [22, 23, 25, 5, 21, 22, 25]
  | 15 => [21]
  | 16 => [26, 27, 28, 30, 8, 29, 30]
  | 17 => [31, 13, 35, 4, 34, 35]
  | 18 => [33, 34, 32, 33]
  | 19 => [0, 26, 27, 28, 29, 31, 32]
  | 35 => [63, 64, 62, 63]
  | 36 => [68, 7, 67, 68]
  | 37 => [66, 1, 67]
  | 38 => [66]
  | 39 => [69, 71, 2]
  | 40 => [70, 71, 74, 73, 74]
  | 41 => [72, 73, 76, 8, 75, 76]
  | 42 => [77, 13, 0, 69, 70, 72, 75, 77, 62]
  | 43 => [78, 79, 80, 82, 8, 81, 82]
  | 44 => [83, 13, 0, 78, 79, 80, 81, 83, 62]
  | 45 => [8]
  | 46 => [7]
  | 47 => [8]
  | 48 => [7]
  | 49 => []
  | _ => []

def command : Nat → Handler α σ
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => b10
  | 11 => b11
  | 12 => b12
  | 13 => b13
  | 14 => b14
  | 15 => b15
  | 16 => b16
  | 17 => b17
  | 18 => b18
  | 19 => b19
  | 35 => b35
  | 36 => b36
  | 37 => b37
  | 38 => b38
  | 39 => b39
  | 40 => b40
  | 41 => b41
  | 42 => b42
  | 43 => b43
  | 44 => b44
  | 45 => b45
  | 46 => b46
  | 47 => b47
  | 48 => b48
  | 49 => b49
  | _ => fun _ _ _ => none

def tick (p : Plan) (w : World α σ) (pc : Nat) (s : Store α σ) :=
  command pc w s (p pc)

theorem trap (p : Plan) (w : World α σ) (s : Store α σ) :
    tick p w 11 s = none ∧ tick p w 20 s = none ∧ tick p w 50 s = none := by
  change b11 w s (p 11) = none ∧ _ ∧ _
  cases p 11 <;> exact ⟨rfl,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def run (p : Plan) (w : World α σ) : Nat → Point α σ → Option (Point α σ)
  | 0, z => some z
  | n+1, (pc,s) =>
    if pc = 20 ∨ pc = 50 then some (pc,s)
    else (tick p w pc s).bind (run p w n)

theorem stop (p : Plan) (w : World α σ) {pc : Nat} (h : pc = 20 ∨ pc = 50)
    (n : Nat) (s : Store α σ) : run p w n (pc,s) = some (pc,s) := by
  cases n <;> simp [run,h]

theorem compose (p : Plan) (w : World α σ) (n m : Nat) (z : Point α σ) :
    run p w (n+m) z = (run p w n z).bind (run p w m) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨pc,s⟩ := z
    rw [Nat.succ_add,run,run]
    by_cases h : pc = 20 ∨ pc = 50
    · rw [ite_eq_left h,ite_eq_left h,Option.bind_some,stop p w h]
    · rw [ite_eq_right h,ite_eq_right h]
      cases tick p w pc s with
      | none => rfl
      | some y => exact ih y

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Path (w : World α σ) (n i : Nat) (s : Store α σ) (j : Nat) (P : Store α σ → Prop) :=
  ∃ t, run layout w n (i,s) = some (j,t) ∧ P t

theorem link {w : World α σ} {i j k n : Nat} {s t : Store α σ} {P : Store α σ → Prop}
    (step : tick layout w i s = some (j,t)) (live : ¬(i = 20 ∨ i = 50))
    (tail : Path w n j t k P) : Path w (n+1) i s k P := by
  obtain ⟨v,r,h⟩ := tail
  exact ⟨v,by rw [run,ite_eq_right live,step,Option.bind_some,r],h⟩

theorem join {w : World α σ} {n m i j k : Nat} {s : Store α σ} {P Q : Store α σ → Prop}
    (first : Path w n i s j P) (rest : ∀ t, P t → Path w m j t k Q) :
    Path w (n+m) i s k Q := by
  obtain ⟨t,r,h⟩ := first
  obtain ⟨u,r',q⟩ := rest t h
  exact ⟨u,by rw [compose,r,Option.bind_some,r'],q⟩

theorem padded {w : World α σ} {n i j : Nat} {s : Store α σ} {P : Store α σ → Prop}
    (done : Path w n i s j P) (dest : j = 20 ∨ j = 50) (m : Nat) :
    Path w (n+m) i s j P := by
  apply join done
  exact fun t pt => ⟨t,stop _ _ dest _ _,pt⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def boot : Store α σ
  | 1 => some .engine
  | 2 => some .subject
  | 3 => some .config
  | _ => none

def Seed (w : World α σ) (k : Key) (s : Store α σ) : Prop :=
  s 1 = some .engine ∧ s 2 = some .subject ∧ s 3 = some .config ∧
  s 4 = some (.instant 0) ∧ s 5 = some (.duration (w.deadline * 1000000)) ∧
  s 7 = some (.key k) ∧ s 8 = some (.table w.empty)

theorem started (w : World α σ) {k : Key} (h : w.initial = some k) :
    Path w 4 0 boot 4 (Seed w k) := by
  refine link (i := 0) (block0 w boot) (by decide) ?_
  refine link (i := 1) (block1 w _ rfl) (by decide) ?_
  refine link (i := 2) (block2 w _ rfl h) (by decide) ?_
  refine link (i := 3) (block3 w _) (by decide) ?_
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Ready (w : World α σ) (k : Key) (s : Store α σ) : Prop :=
  s 1 = some .engine ∧ s 2 = some .subject ∧ s 3 = some .config ∧
  s 4 = some (.instant 0) ∧ s 5 = some (.duration (w.deadline * 1000000)) ∧
  s 7 = some (.key k) ∧ s 8 = some (.table (w.insertKey k w.empty)) ∧
  s 10 = none ∧ s 11 = none ∧ s 12 = none

theorem inserted (w : World α σ) {k : Key} (s : Store α σ) (h : Seed w k s) :
    Path w 2 4 s 6 (Ready w k) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  refine link (i := 4) (block4 w s f) (by decide) ?_
  refine link (i := 5) (block5 w _ (k := k) (t := w.empty) rfl g rfl) (by decide) ?_
  exact ⟨_,rfl,a,b,c,d,e,f,rfl,rfl,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


structure Head (α σ : Type) where
  rest : List α
  key : Key
  seen : σ
  count : Nat

def first (w : World α σ) (k : Key) : Head α σ :=
  ⟨w.letters,k,w.insertKey k w.empty,0⟩

def readHead (s : Store α σ) : Option (Head α σ) := do
  let .iter xs ← s 16 | none
  let .key k ← s 7 | none
  let .table t ← s 8 | none
  let .word n ← s 13 | none
  return ⟨xs,k,t,n⟩

def Live (w : World α σ) (x : Head α σ) (s : Store α σ) :=
  s 1 = some .engine ∧ s 2 = some .subject ∧ s 3 = some .config ∧
  s 4 = some (.instant x.count) ∧ s 5 = some (.duration (w.deadline * 1000000)) ∧
  s 7 = some (.key x.key) ∧ s 8 = some (.table x.seen) ∧
  s 13 = some (.word x.count) ∧ s 16 = some (.iter x.rest)

theorem installed (w : World α σ) {k : Key} (s : Store α σ) (h : Ready w k s) :
    Path w 3 6 s 9 (Live w (first w k)) := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := h
  refine link (i := 6) (block6 w s b) (by decide) ?_
  refine link (i := 7) (block7 w _ (xs := w.letters) rfl) (by decide) ?_
  refine link (i := 8) (block8 w _ (xs := w.letters) rfl) (by decide) ?_
  exact ⟨_,rfl,a,b,c,d,e,f,g,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def bootHead (p : Plan) (w : World α σ) : Option (Head α σ) := do
  let (9,s) ← run p w 9 (0,boot) | none
  readHead s

theorem read_live {w : World α σ} {x : Head α σ} {s} (h : Live w x s) :
    readHead s = some x := by
  obtain ⟨_,_,_,_,_,k,t,n,xs⟩ := h
  simp [readHead,k,t,n,xs]

theorem entry (w : World α σ) {k : Key} (h : w.initial = some k) :
    Path w 9 0 boot 9 (Live w (first w k)) ∧ bootHead layout w = some (first w k) := by
  have run9 := join (join (started w h) (inserted w)) (installed w)
  refine ⟨run9,?_⟩
  obtain ⟨s,hs,live⟩ := run9
  change run layout w 9 (0,boot) = _ at hs
  simp [bootHead,hs,read_live live]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def restore (w : World α σ) (x : Head α σ) : Store α σ
  | 1 => some .engine
  | 2 => some .subject
  | 3 => some .config
  | 4 => some (.instant x.count)
  | 5 => some (.duration (w.deadline * 1000000))
  | 7 => some (.key x.key)
  | 8 => some (.table x.seen)
  | 13 => some (.word x.count)
  | 16 => some (.iter x.rest)
  | _ => none

theorem restored (w : World α σ) (x : Head α σ) : Live w x (restore w x) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recovering (w : World α σ) (x : Head α σ) :
    readHead (restore w x) = some x := read_live (restored w x)

theorem restore_injective (w : World α σ) {x y : Head α σ}
    (h : restore w x = restore w y) : x = y := by
  have r := congrArg readHead h
  rw [recovering,recovering] at r
  exact Option.some.inj r

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Pulled (w : World α σ) (x : Head α σ) (s : Store α σ) :=
  Live w {x with rest := x.rest.tail} s ∧ s 17 = some (.item x.rest.head?) ∧ s 19 = none

theorem pulled (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Live w x s) :
    Path w 2 9 s (if x.rest.head?.isSome then 12 else 13) (Pulled w x) := by
  obtain ⟨a,b,c,d,e,f,g,k,u⟩ := h
  refine link (i := 9) (block9 w s u) (by decide) ?_
  refine link (i := 10) (block10 w _ (x := x.rest.head?) rfl) (by decide) ?_
  exact ⟨_,rfl,⟨a,b,c,d,e,f,g,k,rfl⟩,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Polled (x : Head α σ) (a : α) (s : Store α σ) :=
  s 1 = some .engine ∧ s 3 = some .config ∧ s 4 = some (.instant (x.count+1)) ∧
  s 7 = some (.key x.key) ∧ s 8 = some (.table x.seen) ∧
  s 13 = some (.word x.count) ∧ s 16 = some (.iter x.rest.tail) ∧ s 20 = some (.scalar a) ∧
  s 21 = none

def late (w : World α σ) (n : Nat) := w.deadline ≤ w.nanos n / 1000000
instance (w : World α σ) (n : Nat) : Decidable (late w n) :=
  inferInstanceAs (Decidable (w.deadline ≤ w.nanos n / 1000000))

theorem checked (w : World α σ) (x : Head α σ) (s : Store α σ)
    (h : Pulled w x s) {a : α} (more : x.rest.head? = some a) :
    Path w 3 12 s (if late w x.count then 16 else 20) (Polled x a) := by
  obtain ⟨⟨g,_,c,d,e,f,t,k,u⟩,item,_⟩ := h
  rw [more] at item
  refine link (i := 12) (block12 w s item d) (by decide) ?_
  refine link (i := 14) (block14 w _ (a := w.nanos x.count) rfl e) (by decide) ?_
  refine link (i := 15) (block15 w _ (b := decide (w.deadline * 1000000 ≤ w.nanos x.count)) rfl) (by decide) ?_
  simp only [decide_eq_true_eq,threshold,late]
  exact ⟨_,rfl,g,c,rfl,f,t,k,u,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem guard_path (w : World α σ) (x : Head α σ) (s : Store α σ)
    (h : Live w x s) {a : α} (more : x.rest.head? = some a) :
    Path w 5 9 s (if late w x.count then 16 else 20) (Polled x a) := by
  have pre := pulled w x s h
  rw [more] at pre
  exact join pre (fun t live => checked w x t live more)

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Pending (r : Report) (xs : List α) (reads : Nat) (s : Store α σ) :=
  s 0 = some (.result r) ∧ s 4 = some (.instant reads) ∧ s 16 = some (.iter xs) ∧
  (∃ t, s 8 = some (.table t)) ∧ (∃ k, s 7 = some (.key k))

def Released (r : Report) (xs : List α) (reads : Nat) (s : Store α σ) :=
  returned s = some r ∧ s 4 = some (.instant reads) ∧ s 16 = some (.iter xs) ∧
  s 8 = none ∧ s 7 = none

theorem cleanup (w : World α σ) {r : Report} {xs : List α} {reads i : Nat}
    (route : i = 45 ∨ i = 47) (s : Store α σ) (h : Pending r xs reads s) :
    Path w 3 i s 50 (Released r xs reads) := by
  obtain ⟨o,p,q,⟨t,ht⟩,⟨k,hk⟩⟩ := h
  rcases route with rfl | rfl
  · refine link (i := 45) (block45 w s ht) (by decide) ?_
    refine link (i := 46) (block46 w _ hk) (by decide) ?_
    refine link (i := 49) (block49 w _ (after_drop o)) (by decide) ?_
    exact ⟨_,rfl,after_drop o,p,q,rfl,rfl⟩
  · refine link (i := 47) (block47 w s ht) (by decide) ?_
    refine link (i := 48) (block48 w _ hk) (by decide) ?_
    refine link (i := 49) (block49 w _ (after_drop o)) (by decide) ?_
    exact ⟨_,rfl,after_drop o,p,q,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def timed (w : World α σ) (x : Head α σ) : Report :=
  ⟨.timeout,none,none,w.size x.seen,x.count,w.nanos (x.count+1) / 1000000,0⟩

theorem timed_path (w : World α σ) (x : Head α σ) {a : α} (s : Store α σ) (h : Polled x a s) :
    Path w 4 16 s 47 (Pending (timed w x) x.rest.tail (x.count+2)) := by
  obtain ⟨_,_,d,k,t,n,it,_,_⟩ := h
  refine link (i := 16) (block16 w s t) (by decide) ?_
  refine link (i := 17) (block17 w _ (n := x.count+1) (k := x.count) (by exact n) (by exact d)) (by decide) ?_
  refine link (i := 18) (block18 w _ (n := w.nanos (x.count+1)) rfl) (by decide) ?_
  refine link (i := 19) (block19 w _ (st := .timeout) (wi := none) (rel := none)
    (v := w.size x.seen) (n := x.count) (m := w.nanos (x.count+1) / 1000000)
    rfl rfl rfl rfl rfl rfl) (by decide) ?_
  exact ⟨_,rfl,rfl,rfl,it,⟨_,t⟩,⟨_,k⟩⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem late_path (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Live w x s)
    {a : α} (more : x.rest.head? = some a) (expired : late w x.count) :
    Path w 12 9 s 50 (Released (timed w x) x.rest.tail (x.count+2)) := by
  have p := guard_path w x s h more
  rw [ite_eq_left expired] at p
  exact join (join p (timed_path w x)) (cleanup w (Or.inr rfl))

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def Final (w : World α σ) (x : Head α σ) (s : Store α σ) :=
  s 1 = some .engine ∧ s 2 = some .subject ∧ s 4 = some (.instant (x.count+1)) ∧
  s 7 = some (.key x.key) ∧ s 8 = some (.table x.seen) ∧ s 13 = some (.word x.count) ∧
  s 16 = some (.iter []) ∧ s 62 = some (.word (w.nanos x.count / 1000000)) ∧
  s 67 = some (.slice 7)

theorem final_path (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Live w x s)
    (empty : x.rest = []) : Path w 5 9 s 37 (Final w x) := by
  have p := pulled w x s h
  have eq : x.rest.head? = none := by rw [empty]; rfl
  rw [eq] at p
  refine join (m := 3) p ?_
  rintro t ⟨⟨g,b,_,d,_,k,v,n,it⟩,_,_⟩
  rw [empty] at it
  refine link (i := 13) (block13 w t d) (by decide) ?_
  refine link (i := 35) (block35 w _ (n := w.nanos x.count) rfl) (by decide) ?_
  refine link (i := 36) (block36 w _ (k := x.key) (by exact k)) (by decide) ?_
  exact ⟨_,rfl,g,b,rfl,k,v,n,it,rfl,rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem decision (w : World α σ) (x : Head α σ) {b : Bool} (ok : w.accept x.key = some b)
    (s : Store α σ) (h : Final w x s) :
    Path w 2 37 s (if b then 39 else 43) (Final w x) := by
  obtain ⟨g,u,d,k,v,n,it,m,p⟩ := h
  refine link (i := 37) (block37 w s g p k ok) (by decide) ?_
  refine link (i := 38) (block38 w _ (b := b) rfl) (by decide) ?_
  exact ⟨_,rfl,g,u,d,k,v,n,it,m,p⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def answer (w : World α σ) (x : Head α σ) (b : Bool) : Report :=
  ⟨if b then .found else .exhausted,if b then some w.subject else none,
    if b then some "in_language" else none,w.size x.seen,x.count,w.nanos x.count / 1000000,0⟩

theorem found_path (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Final w x s) :
    Path w 4 39 s 45 (Pending (answer w x true) [] (x.count+1)) := by
  obtain ⟨_,u,d,k,v,n,it,m,_⟩ := h
  refine link (i := 39) (block39 w s u) (by decide) ?_
  refine link (i := 40) (block40 w _ (v := w.subject) rfl) (by decide) ?_
  refine link (i := 41) (block41 w _ (v := "in_language") rfl v) (by decide) ?_
  refine link (i := 42) (block42 w _ (st := .found) (wi := some w.subject)
    (rel := some "in_language") (v := w.size x.seen) rfl rfl rfl rfl n m) (by decide) ?_
  exact ⟨_,rfl,rfl,d,it,⟨_,v⟩,⟨_,k⟩⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem exhausted_path (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Final w x s) :
    Path w 2 43 s 45 (Pending (answer w x false) [] (x.count+1)) := by
  obtain ⟨_,_,d,k,v,n,it,m,_⟩ := h
  refine link (i := 43) (block43 w s v) (by decide) ?_
  refine link (i := 44) (block44 w _ (st := .exhausted) (wi := none)
    (rel := none) (v := w.size x.seen) rfl rfl rfl rfl n m) (by decide) ?_
  exact ⟨_,rfl,rfl,d,it,⟨_,v⟩,⟨_,k⟩⟩

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem normal_path (w : World α σ) (x : Head α σ) (s : Store α σ) (h : Live w x s)
    (empty : x.rest = []) {b : Bool} (ok : w.accept x.key = some b) :
    Path w (if b then 14 else 12) 9 s 50 (Released (answer w x b) [] (x.count+1)) := by
  have p := join (final_path w x s h empty) (decision w x ok)
  cases b
  · exact join (join p (exhausted_path w x)) (cleanup w (Or.inl rfl))
  · exact join (join p (found_path w x)) (cleanup w (Or.inl rfl))

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


structure Result where
  report : Report
  reads : Nat
  remaining : Nat

inductive Signal (α σ : Type) where
  | charge (a : α) (x : Head α σ)
  | done (out : Result)

def collect (s : Store α σ) : Option Result := do
  let r ← returned s
  let .instant i ← s 4 | none
  let .iter xs ← s 16 | none
  return ⟨r,i,xs.length⟩

def observe : Point α σ → Option (Signal α σ)
  | (20,s) => do
    let .scalar a ← s 20 | none
    let x ← readHead s
    return .charge a x
  | (50,s) => (collect s).map .done
  | _ => none

theorem observed {r : Report} {xs : List α} {n} {s : Store α σ} (h : Released r xs n s) :
    collect s = some ⟨r,n,xs.length⟩ ∧ observe (50,s) = some (.done ⟨r,n,xs.length⟩) := by
  obtain ⟨a,b,c,_⟩ := h
  simp [observe,collect,a,b,c]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def tail (x : Head α σ) : Head α σ := {x with rest := x.rest.tail}

theorem charged {x : Head α σ} {a : α} {s : Store α σ} (h : Polled x a s) :
    observe (20,s) = some (.charge a (tail x)) := by
  obtain ⟨_,_,_,k,t,n,it,v,_⟩ := h
  simp [observe,readHead,k,t,n,it,v,tail]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def visit (p : Plan) (w : World α σ) (x : Head α σ) : Option (Signal α σ) :=
  (run p w 14 (9,restore w x)).bind observe

theorem timely (w : World α σ) (x : Head α σ) {a : α}
    (more : x.rest.head? = some a) (ok : ¬late w x.count) :
    visit layout w x = some (.charge a (tail x)) := by
  have p := guard_path w x _ (restored w x) more
  rw [ite_eq_right ok] at p
  obtain ⟨t,r,h⟩ := padded p (Or.inl rfl) 9
  change run layout w 14 _ = _ at r
  rw [visit,r,Option.bind_some,charged h]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem timeout (w : World α σ) (x : Head α σ) {a : α}
    (more : x.rest.head? = some a) (ok : late w x.count) :
    visit layout w x = some (.done ⟨timed w x,x.count+2,x.rest.tail.length⟩) := by
  have p := late_path w x _ (restored w x) more ok
  obtain ⟨t,r,h⟩ := padded p (Or.inr rfl) 2
  change run layout w 14 _ = _ at r
  rw [visit,r,Option.bind_some,(observed h).2]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem terminated (w : World α σ) (x : Head α σ) (empty : x.rest = [])
    {b : Bool} (ok : w.accept x.key = some b) :
    visit layout w x = some (.done ⟨answer w x b,x.count+1,0⟩) := by
  have p := normal_path w x _ (restored w x) empty ok
  have q : Path w 14 9 (restore w x) 50 (Released (answer w x b) [] (x.count+1)) := by
    cases b
    · exact padded p (Or.inr rfl) 2
    · exact p
  obtain ⟨t,r,h⟩ := q
  rw [visit,r,Option.bind_some]
  exact (observed h).2

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem accept_fault (w : World α σ) (x : Head α σ) (empty : x.rest = [])
    (bad : w.accept x.key = none) : visit layout w x = none := by
  obtain ⟨t,r,g,_,_,k,_,_,_,_,p⟩ := final_path w x _ (restored w x) empty
  have step : tick layout w 37 t = none := by
    change b37 w t [66,1,67] = none
    simp [b37,g,p,k,bad]
  have none9 : run layout w 9 (37,t) = none := by
    rw [run,ite_eq_right (by decide),step]
    rfl
  unfold visit
  rw [show 14 = 5 + 9 by rfl,compose,r,Option.bind_some,none9]
  rfl

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


theorem boot_eq (w : World α σ) :
    bootHead layout w = w.initial.map (first w) := by
  cases h : w.initial with
  | some k => exact (entry w h).2
  | none =>
    have e : run layout w 9 (0,boot) = none := by
      let s : Store α σ := put boot 4 (.instant 0)
      let t := put (erase (put s 6 (.word w.deadline)) 6) 5 (.duration (w.deadline * 1000000))
      have z : tick layout w 2 t = none := by
        change b2 w t [7,1] = none
        have live : t 1 = some .engine := rfl
        simp [b2,live,h]
      have y : tick layout w 1 s = some (2,t) := block1 w s rfl
      have x : tick layout w 0 boot = some (1,s) := rfl
      rw [run,ite_eq_right (by decide),x,Option.bind_some,run,ite_eq_right (by decide),
        y,Option.bind_some,run,ite_eq_right (by decide),z]
      rfl
    simp [bootHead,e]

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def schedule (w : World α σ) (x : Head α σ) : Option (Signal α σ) :=
  match x.rest with
  | [] => (w.accept x.key).map fun b => .done ⟨answer w x b,x.count+1,0⟩
  | a :: xs =>
    if late w x.count then some (.done ⟨timed w x,x.count+2,xs.length⟩)
    else some (.charge a (tail x))

theorem visit_eq (w : World α σ) (x : Head α σ) : visit layout w x = schedule w x := by
  unfold schedule
  cases h : x.rest with
  | nil =>
    cases e : w.accept x.key with
    | none => exact accept_fault w x h e
    | some b => exact terminated w x h e
  | cons a xs =>
    have more : x.rest.head? = some a := by rw [h]; rfl
    dsimp only
    split
    · rename_i expired
      have r := timeout w x more expired
      rw [h] at r
      exact r
    · exact timely w x more (by assumption)

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def refused (key : Key) (v n m : Nat) : Report :=
  ⟨.limit key,none,none,v,n,m,0⟩

def refusalFrame (x : Head α σ) (r : Report) : Store α σ
  | 0 => some (.result r)
  | 4 => some (.instant (x.count+2))
  | 7 => some (.key x.key)
  | 8 => some (.table x.seen)
  | 16 => some (.iter x.rest)
  | _ => none

theorem refusal_pending (x : Head α σ) (r : Report) :
    Pending r x.rest (x.count+2) (refusalFrame x r) :=
  ⟨rfl,rfl,rfl,⟨x.seen,rfl⟩,⟨x.key,rfl⟩⟩

theorem no_skipping (x : Head α σ) (r : Report) :
    returned (refusalFrame x r) = none :=
  no_early_return (x := .table x.seen) (Or.inl rfl)

end RegexRel.Outer

namespace RegexRel.Outer

variable {α σ : Type}


def discharge (p : Plan) (w : World α σ) (x : Head α σ) (r : Report) : Option Result := do
  let (50,s) ← run p w 3 (47,refusalFrame x r) | none
  collect s

theorem discharge_eq (w : World α σ) (x : Head α σ) (r : Report) :
    discharge layout w x r = some ⟨r,x.count+2,x.rest.length⟩ := by
  obtain ⟨s,h,q⟩ := cleanup w (Or.inr rfl) _ (refusal_pending x r)
  simp [discharge,h,(observed q).1]

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


abbrev Seen := Finset Key
abbrev Cursor := Head Scalar Seen
abbrev Runtime := World Scalar Seen

def runtime (c : Context) : Runtime where
  subject := c.subject
  letters := sourceWord c.subject
  nanos := c.nanos
  deadline := c.deadline
  initial := SliceReplay.original.initial c.g c.slots
  empty := ∅
  insertKey k t := insert k t
  size t := t.card
  accept := SliceReplay.original.finalTest c.debug c.g

def cursor (xs : List Scalar) (k : Key) (t : Seen) (i : Nat) : Cursor := ⟨xs,k,t,i⟩

theorem initial_model (c : Context) :
    bootHead layout (runtime c) = (SliceReplay.original.initial c.g c.slots).map
      (fun k => cursor (sourceWord c.subject) k {k} 0) := by
  rw [boot_eq]
  rfl

theorem bound_model (c : Context) (i : Nat) :
    late (runtime c) i ↔ c.deadline ≤ ms c i := Iff.rfl

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


def status : Status → RustNfaMatch.Stop
  | .found => .decided true
  | .exhausted => .decided false
  | .timeout => .timeout
  | .limit k => .stateLimit k

def project (o : Result) : Raw :=
  ⟨status o.report.status,o.report.witness,o.report.relation,o.report.visited,
   o.report.generated,o.report.millis,o.reads,o.remaining⟩

theorem normal_eq (c : Context) (x : Cursor) (b : Bool) :
    project ⟨answer (runtime c) x b,x.count+1,0⟩ = RegExecution.normal c x.seen x.count b := by
  cases b <;> rfl

theorem timeout_eq (c : Context) (x : Cursor) :
    project ⟨timed (runtime c) x,x.count+2,x.rest.tail.length⟩ =
      ⟨.timeout,none,none,x.seen.card,x.count,ms c (x.count+1),x.count+2,x.rest.tail.length⟩ := rfl

theorem refusal_eq (c : Context) (x : Cursor) (k : Key) (v n m : Nat) :
    (discharge layout (runtime c) x (refused k v n m)).map project =
      some ⟨.stateLimit k,none,none,v,n,m,x.count+2,x.rest.length⟩ := by
  rw [discharge_eq]
  rfl

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


def drive (p : Plan) (q : RegInstr.Code) (c : Context) : Nat → Cursor → Option Raw
  | 0, _ => none
  | fuel+1, x => do
    let sig ← visit p (runtime c) x
    match sig with
    | .done out => return project out
    | .charge a y =>
      let action ← RegDispatch.body q (RegPrefix.seed c y.key y.seen y.count a)
      match action with
      | .next k t i => drive p q c fuel (cursor y.rest k t i)
      | .refusal k v n m => (discharge p (runtime c) y (refused k v n m)).map project

theorem drive_empty (q : RegInstr.Code) (c : Context) (fuel : Nat) (k : Key) (t : Seen) (i : Nat) :
    drive layout q c (fuel+1) (cursor [] k t i) = RegExecution.walk q c [] k t i := by
  rw [drive,visit_eq,schedule,RegExecution.walk]
  change ((SliceReplay.original.finalTest c.debug c.g k).map _).bind _ = _
  cases SliceReplay.original.finalTest c.debug c.g k with
  | none => rfl
  | some b => exact congrArg some (normal_eq c (cursor [] k t i) b)

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


theorem drive_cons (q : RegInstr.Code) (c : Context) (fuel : Nat)
    (a : Scalar) (xs : List Scalar) (k : Key) (t : Seen) (i : Nat) :
    drive layout q c (fuel+1) (cursor (a :: xs) k t i) =
      (if c.deadline ≤ ms c i then
        some ⟨.timeout,none,none,t.card,i,ms c (i+1),i+2,xs.length⟩
      else do
        let act ← RegDispatch.body q (RegPrefix.seed c k t i a)
        match act with
        | .next u v j => drive layout q c fuel (cursor xs u v j)
        | .refusal bad v j m => some ⟨.stateLimit bad,none,none,v,j,m,i+2,xs.length⟩) := by
  rw [drive,visit_eq,schedule]
  dsimp only [cursor,tail,List.tail_cons]
  by_cases e : c.deadline ≤ ms c i
  · simp only [bound_model,e,↓reduceIte]
    rfl
  · simp only [bound_model,e,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
    cases RegDispatch.body q (RegPrefix.seed c k t i a) with
    | none => rfl
    | some act =>
      cases act with
      | next => rfl
      | refusal bad v j m => exact refusal_eq c (cursor xs k t i) bad v j m

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


theorem drive_eq (q : RegInstr.Code) (c : Context) (spare : Nat)
    (xs : List Scalar) (k : Key) (t : Seen) (i : Nat) :
    drive layout q c (spare + xs.length + 1) (cursor xs k t i) =
      RegExecution.walk q c xs k t i := by
  induction xs generalizing k t i with
  | nil => exact drive_empty q c spare k t i
  | cons a xs ih =>
    rw [List.length_cons,Nat.add_succ,drive_cons,RegExecution.walk]
    by_cases e : c.deadline ≤ ms c i
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e]
      cases RegDispatch.body q (RegPrefix.seed c k t i a) with
      | none => rfl
      | some act =>
        cases act with
        | next u v j => exact ih u v j
        | refusal => rfl

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


def execute (p : Plan) (q : RegInstr.Code) (c : Context) : Option Raw := do
  let x ← bootHead p (runtime c)
  drive p q c (x.rest.length + 1) x

theorem execute_eq (q : RegInstr.Code) (c : Context) :
    execute layout q c = RegExecution.execute q c := by
  rw [execute,initial_model,RegExecution.execute]
  cases SliceReplay.original.initial c.g c.slots with
  | none => rfl
  | some k =>
    have r := drive_eq q c 0 (sourceWord c.subject) k {k} 0
    rw [Nat.zero_add] at r
    exact r

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

theorem decimal_eq (a b : DD) : number a = number b ↔ a = b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨c,d⟩
  simp only [RegSyntax.number,Prod.mk.injEq,← Fin.val_inj]
  omega

theorem decimal_bound (a : DD) : number a < 100 := by
  unfold RegSyntax.number
  omega

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 0 through 5 is independently editable. -/
abbrev Fields0 := ((((D × D) × (D × D)) × ((D × D) × (D × D))) × (((DD × D) × (DD × D)) × ((DD × DD) × (D × (DD × DD)))))

def codec0 : Codec Fields0 :=
  (pair (pair (pair (pair (frame "    bb0: {\n        _" RegSyntax.digit "")
    (frame " = Instant::now() -> [return: bb1, unwind unreachable];\n    }\n\n    bb1: {\n        _" RegSyntax.digit ""))
    (pair (frame " = copy ((*_" RegSyntax.digit "")
    (frame ").2: u64);\n        _" RegSyntax.digit "")))
    (pair (pair (frame " = Duration::from_millis(move _" RegSyntax.digit "")
    (frame ") -> [return: bb2, unwind unreachable];\n    }\n\n    bb2: {\n        _" RegSyntax.digit ""))
    (pair (frame " = Nfa::start_subset(copy _" RegSyntax.digit "")
    (frame ") -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _" RegSyntax.digit ""))))
    (pair (pair (pair (frame " = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];\n    }\n\n    bb4: {\n        _" RegSyntax.two "")
    (frame " = &mut _" RegSyntax.digit ""))
    (pair (frame ";\n        _" RegSyntax.two "")
    (frame " = &_" RegSyntax.digit "")))
    (pair (pair (frame ";\n        _" RegSyntax.two "")
    (frame " = <Vec<usize> as Clone>::clone(move _" RegSyntax.two ""))
    (pair (frame ") -> [return: bb5, unwind unreachable];\n    }\n\n    bb5: {\n        _" RegSyntax.digit "")
    (pair (frame " = HashSet::<Vec<usize>>::insert(move _" RegSyntax.two "")
    (frame ", move _" RegSyntax.two ") -> [return: bb6, unwind unreachable];\n    }\n\n"))))))

def pin0 : Fields0 :=
  ((((4, 6), (3, 5)), ((6, 7), (1, 8))), ((((1, 0), 8), ((1, 2), 7)), (((1, 1), (1, 2)), (9, ((1, 0), (1, 1))))))

def rows0 (x : Fields0) : List (List Nat) :=
  [[(x.1.1.1.1.val)],
   [(x.1.1.1.2.val), (x.1.1.2.1.val), (x.1.1.2.2.val), (x.1.2.1.1.val)],
   [(x.1.2.1.2.val), (x.1.2.2.1.val)],
   [(x.1.2.2.2.val)],
   [(number x.2.1.1.1), (x.2.1.1.2.val), (number x.2.1.2.1), (x.2.1.2.2.val), (number x.2.2.1.1), (number x.2.2.1.2)],
   [(x.2.2.2.1.val), (number x.2.2.2.2.1), (number x.2.2.2.2.2)]]

theorem rows0_inj (x y : Fields0) : rows0 x = rows0 y ↔ x = y := by
  simp only [rows0,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows0_layout : rows0 pin0 =
    [layout 0, layout 1, layout 2, layout 3, layout 4, layout 5] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 6 through 11 is independently editable. -/
abbrev Fields1 := (((DD × (DD × D)) × ((DD × DD) × (DD × DD))) × ((DD × (DD × DD)) × ((DD × DD) × (DD × DD))))

def codec1 : Codec Fields1 :=
  (pair (pair (pair (frame "    bb6: {\n        _" RegSyntax.two "")
    (pair (frame " = const 0_usize;\n        _" RegSyntax.two "")
    (frame " = core::str::<impl str>::chars(copy _" RegSyntax.digit "")))
    (pair (pair (frame ") -> [return: bb7, unwind unreachable];\n    }\n\n    bb7: {\n        _" RegSyntax.two "")
    (frame " = <Chars<'_> as IntoIterator>::into_iter(move _" RegSyntax.two ""))
    (pair (frame ") -> [return: bb8, unwind unreachable];\n    }\n\n    bb8: {\n        _" RegSyntax.two "")
    (frame " = move _" RegSyntax.two ""))))
    (pair (pair (frame ";\n        goto -> bb9;\n    }\n\n    bb9: {\n        _" RegSyntax.two "")
    (pair (frame " = &mut _" RegSyntax.two "")
    (frame ";\n        _" RegSyntax.two "")))
    (pair (pair (frame " = <Chars<'_> as Iterator>::next(copy _" RegSyntax.two "")
    (frame ") -> [return: bb10, unwind unreachable];\n    }\n\n    bb10: {\n        _" RegSyntax.two ""))
    (pair (frame " = discriminant(_" RegSyntax.two "")
    (frame ");\n        switchInt(move _" RegSyntax.two ") -> [0: bb13, 1: bb12, otherwise: bb11];\n    }\n\n    bb11: {\n        unreachable;\n    }\n\n")))))

def pin1 : Fields1 :=
  ((((1, 3), ((1, 5), 2)), (((1, 4), (1, 5)), ((1, 6), (1, 4)))), (((1, 8), ((1, 6), (1, 7))), (((1, 8), (1, 9)), ((1, 7), (1, 9)))))

def rows1 (x : Fields1) : List (List Nat) :=
  [[(number x.1.1.1), (number x.1.1.2.1), (x.1.1.2.2.val)],
   [(number x.1.2.1.1), (number x.1.2.1.2)],
   [(number x.1.2.2.1), (number x.1.2.2.2)],
   [(number x.2.1.1), (number x.2.1.2.1), (number x.2.1.2.2), (number x.2.2.1.1)],
   [(number x.2.2.1.2), (number x.2.2.2.1), (number x.2.2.2.2)],
   []]

theorem rows1_inj (x y : Fields1) : rows1 x = rows1 y ↔ x = y := by
  simp only [rows1,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows1_layout : rows1 pin1 =
    [layout 6, layout 7, layout 8, layout 9, layout 10, layout 11] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 12 through 15 is independently editable. -/
abbrev Fields2 := ((((DD × DD) × (DD × D)) × ((DD × DD) × (DD × (D × DD)))) × (((DD × DD) × (DD × DD)) × ((D × DD) × (DD × (DD × DD)))))

def codec2 : Codec Fields2 :=
  (pair (pair (pair (pair (frame "    bb12: {\n        _" RegSyntax.two "")
    (frame " = copy ((_" RegSyntax.two ""))
    (pair (frame " as Some).0: char);\n        _" RegSyntax.two "")
    (frame " = &_" RegSyntax.digit "")))
    (pair (pair (frame ";\n        _" RegSyntax.two "")
    (frame " = Instant::elapsed(move _" RegSyntax.two ""))
    (pair (frame ") -> [return: bb14, unwind unreachable];\n    }\n\n    bb13: {\n        _" RegSyntax.two "")
    (pair (frame " = &_" RegSyntax.digit "")
    (frame ";\n        _" RegSyntax.two "")))))
    (pair (pair (pair (frame " = Instant::elapsed(move _" RegSyntax.two "")
    (frame ") -> [return: bb35, unwind unreachable];\n    }\n\n    bb14: {\n        _" RegSyntax.two ""))
    (pair (frame " = &_" RegSyntax.two "")
    (frame ";\n        _" RegSyntax.two "")))
    (pair (pair (frame " = &_" RegSyntax.digit "")
    (frame ";\n        _" RegSyntax.two ""))
    (pair (frame " = <Duration as PartialOrd>::ge(move _" RegSyntax.two "")
    (pair (frame ", move _" RegSyntax.two "")
    (frame ") -> [return: bb15, unwind unreachable];\n    }\n\n    bb15: {\n        switchInt(move _" RegSyntax.two ") -> [0: bb20, otherwise: bb16];\n    }\n\n"))))))

def pin2 : Fields2 :=
  (((((2, 0), (1, 7)), ((2, 4), 4)), (((2, 3), (2, 4)), ((6, 5), (4, (6, 4))))), ((((6, 5), (2, 2)), ((2, 3), (2, 5))), ((5, (2, 1)), ((2, 2), ((2, 5), (2, 1))))))

def rows2 (x : Fields2) : List (List Nat) :=
  [[(number x.1.1.1.1), (number x.1.1.1.2), (number x.1.1.2.1), (x.1.1.2.2.val), (number x.1.2.1.1), (number x.1.2.1.2)],
   [(number x.1.2.2.1), (x.1.2.2.2.1.val), (number x.1.2.2.2.2), (number x.2.1.1.1)],
   [(number x.2.1.1.2), (number x.2.1.2.1), (number x.2.1.2.2), (x.2.2.1.1.val), (number x.2.2.1.2), (number x.2.2.2.1), (number x.2.2.2.2.1)],
   [(number x.2.2.2.2.2)]]

theorem rows2_inj (x y : Fields2) : rows2 x = rows2 y ↔ x = y := by
  simp only [rows2,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows2_layout : rows2 pin2 =
    [layout 12, layout 13, layout 14, layout 15] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 16 through 19 is independently editable. -/
abbrev Fields3 := ((((DD × (DD × DD)) × (DD × (D × DD))) × ((DD × (DD × DD)) × (DD × (D × DD)))) × (((DD × (DD × DD)) × (DD × (DD × D))) × ((DD × (DD × DD)) × (DD × (DD × DD)))))

def codec3 : Codec Fields3 :=
  (pair (pair (pair (pair (frame "    bb16: {\n        _" RegSyntax.two "")
    (pair (frame " = BackendStatus::Timeout;\n        _" RegSyntax.two "")
    (frame " = std::option::Option::<std::string::String>::None;\n        _" RegSyntax.two "")))
    (pair (frame " = std::option::Option::<std::string::String>::None;\n        _" RegSyntax.two "")
    (pair (frame " = &_" RegSyntax.digit "")
    (frame ";\n        _" RegSyntax.two ""))))
    (pair (pair (frame " = HashSet::<Vec<usize>>::len(move _" RegSyntax.two "")
    (pair (frame ") -> [return: bb17, unwind unreachable];\n    }\n\n    bb17: {\n        _" RegSyntax.two "")
    (frame " = copy _" RegSyntax.two "")))
    (pair (frame ";\n        _" RegSyntax.two "")
    (pair (frame " = &_" RegSyntax.digit "")
    (frame ";\n        _" RegSyntax.two "")))))
    (pair (pair (pair (frame " = Instant::elapsed(move _" RegSyntax.two "")
    (pair (frame ") -> [return: bb18, unwind unreachable];\n    }\n\n    bb18: {\n        _" RegSyntax.two "")
    (frame " = &_" RegSyntax.two "")))
    (pair (frame ";\n        _" RegSyntax.two "")
    (pair (frame " = Duration::as_millis(move _" RegSyntax.two "")
    (frame ") -> [return: bb19, unwind unreachable];\n    }\n\n    bb19: {\n        _" RegSyntax.digit ""))))
    (pair (pair (frame " = BackendResult { status: move _" RegSyntax.two "")
    (pair (frame ", witness: move _" RegSyntax.two "")
    (frame ", relation: move _" RegSyntax.two "")))
    (pair (frame ", visited_states: move _" RegSyntax.two "")
    (pair (frame ", generated_transitions: move _" RegSyntax.two "")
    (frame ", analysis_ms: move _" RegSyntax.two ", witness_extraction_ms: const 0_u128 };\n        goto -> bb47;\n    }\n\n"))))))

def pin3 : Fields3 :=
  (((((2, 6), ((2, 7), (2, 8))), ((3, 0), (8, (2, 9)))), (((3, 0), ((3, 1), (1, 3))), ((3, 5), (4, (3, 4))))), ((((3, 5), ((3, 3), (3, 4))), ((3, 2), ((3, 3), 0))), (((2, 6), ((2, 7), (2, 8))), ((2, 9), ((3, 1), (3, 2))))))

def rows3 (x : Fields3) : List (List Nat) :=
  [[(number x.1.1.1.1), (number x.1.1.1.2.1), (number x.1.1.1.2.2), (number x.1.1.2.1), (x.1.1.2.2.1.val), (number x.1.1.2.2.2), (number x.1.2.1.1)],
   [(number x.1.2.1.2.1), (number x.1.2.1.2.2), (number x.1.2.2.1), (x.1.2.2.2.1.val), (number x.1.2.2.2.2), (number x.2.1.1.1)],
   [(number x.2.1.1.2.1), (number x.2.1.1.2.2), (number x.2.1.2.1), (number x.2.1.2.2.1)],
   [(x.2.1.2.2.2.val), (number x.2.2.1.1), (number x.2.2.1.2.1), (number x.2.2.1.2.2), (number x.2.2.2.1), (number x.2.2.2.2.1), (number x.2.2.2.2.2)]]

theorem rows3_inj (x y : Fields3) : rows3 x = rows3 y ↔ x = y := by
  simp only [rows3,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows3_layout : rows3 pin3 =
    [layout 16, layout 17, layout 18, layout 19] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 35 through 38 is independently editable. -/
abbrev Fields4 := (((DD × (DD × DD)) × (DD × (DD × D))) × ((DD × (DD × DD)) × (D × (DD × DD))))

def codec4 : Codec Fields4 :=
  (pair (pair (pair (frame "    bb35: {\n        _" RegSyntax.two "")
    (pair (frame " = &_" RegSyntax.two "")
    (frame ";\n        _" RegSyntax.two "")))
    (pair (frame " = Duration::as_millis(move _" RegSyntax.two "")
    (pair (frame ") -> [return: bb36, unwind unreachable];\n    }\n\n    bb36: {\n        _" RegSyntax.two "")
    (frame " = &_" RegSyntax.digit ""))))
    (pair (pair (frame ";\n        _" RegSyntax.two "")
    (pair (frame " = <Vec<usize> as Deref>::deref(copy _" RegSyntax.two "")
    (frame ") -> [return: bb37, unwind unreachable];\n    }\n\n    bb37: {\n        _" RegSyntax.two "")))
    (pair (frame " = Nfa::is_accepting(copy _" RegSyntax.digit "")
    (pair (frame ", copy _" RegSyntax.two "")
    (frame ") -> [return: bb38, unwind unreachable];\n    }\n\n    bb38: {\n        switchInt(move _" RegSyntax.two ") -> [0: bb43, otherwise: bb39];\n    }\n\n")))))

def pin4 : Fields4 :=
  ((((6, 3), ((6, 4), (6, 2))), ((6, 3), ((6, 8), 7))), (((6, 7), ((6, 8), (6, 6))), (1, ((6, 7), (6, 6)))))

def rows4 (x : Fields4) : List (List Nat) :=
  [[(number x.1.1.1), (number x.1.1.2.1), (number x.1.1.2.2), (number x.1.2.1)],
   [(number x.1.2.2.1), (x.1.2.2.2.val), (number x.2.1.1), (number x.2.1.2.1)],
   [(number x.2.1.2.2), (x.2.2.1.val), (number x.2.2.2.1)],
   [(number x.2.2.2.2)]]

theorem rows4_inj (x y : Fields4) : rows4 x = rows4 y ↔ x = y := by
  simp only [rows4,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows4_layout : rows4 pin4 =
    [layout 35, layout 36, layout 37, layout 38] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 39 through 42 is independently editable. -/
abbrev Fields5 := ((((DD × DD) × (D × (DD × DD))) × ((DD × (DD × DD)) × (DD × (DD × DD)))) × (((D × (DD × DD)) × (DD × (DD × D))) × ((DD × (DD × DD)) × (DD × (DD × DD)))))

def codec5 : Codec Fields5 :=
  (pair (pair (pair (pair (frame "    bb39: {\n        _" RegSyntax.two "")
    (frame " = BackendStatus::Found;\n        _" RegSyntax.two ""))
    (pair (frame " = <str as ToOwned>::to_owned(copy _" RegSyntax.digit "")
    (pair (frame ") -> [return: bb40, unwind unreachable];\n    }\n\n    bb40: {\n        _" RegSyntax.two "")
    (frame " = std::option::Option::<std::string::String>::Some(move _" RegSyntax.two ""))))
    (pair (pair (frame ");\n        _" RegSyntax.two "")
    (pair (frame " = const report::relation::IN_LANGUAGE;\n        _" RegSyntax.two "")
    (frame " = <str as ToOwned>::to_owned(move _" RegSyntax.two "")))
    (pair (frame ") -> [return: bb41, unwind unreachable];\n    }\n\n    bb41: {\n        _" RegSyntax.two "")
    (pair (frame " = std::option::Option::<std::string::String>::Some(move _" RegSyntax.two "")
    (frame ");\n        _" RegSyntax.two "")))))
    (pair (pair (pair (frame " = &_" RegSyntax.digit "")
    (pair (frame ";\n        _" RegSyntax.two "")
    (frame " = HashSet::<Vec<usize>>::len(move _" RegSyntax.two "")))
    (pair (frame ") -> [return: bb42, unwind unreachable];\n    }\n\n    bb42: {\n        _" RegSyntax.two "")
    (pair (frame " = copy _" RegSyntax.two "")
    (frame ";\n        _" RegSyntax.digit ""))))
    (pair (pair (frame " = BackendResult { status: move _" RegSyntax.two "")
    (pair (frame ", witness: move _" RegSyntax.two "")
    (frame ", relation: move _" RegSyntax.two "")))
    (pair (frame ", visited_states: move _" RegSyntax.two "")
    (pair (frame ", generated_transitions: move _" RegSyntax.two "")
    (frame ", analysis_ms: copy _" RegSyntax.two ", witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n"))))))

def pin5 : Fields5 :=
  (((((6, 9), (7, 1)), (2, ((7, 0), (7, 1)))), (((7, 4), ((7, 3), (7, 4))), ((7, 2), ((7, 3), (7, 6))))), (((8, ((7, 5), (7, 6))), ((7, 7), ((1, 3), 0))), (((6, 9), ((7, 0), (7, 2))), ((7, 5), ((7, 7), (6, 2))))))

def rows5 (x : Fields5) : List (List Nat) :=
  [[(number x.1.1.1.1), (number x.1.1.1.2), (x.1.1.2.1.val)],
   [(number x.1.1.2.2.1), (number x.1.1.2.2.2), (number x.1.2.1.1), (number x.1.2.1.2.1), (number x.1.2.1.2.2)],
   [(number x.1.2.2.1), (number x.1.2.2.2.1), (number x.1.2.2.2.2), (x.2.1.1.1.val), (number x.2.1.1.2.1), (number x.2.1.1.2.2)],
   [(number x.2.1.2.1), (number x.2.1.2.2.1), (x.2.1.2.2.2.val), (number x.2.2.1.1), (number x.2.2.1.2.1), (number x.2.2.1.2.2), (number x.2.2.2.1), (number x.2.2.2.2.1), (number x.2.2.2.2.2)]]

theorem rows5_inj (x y : Fields5) : rows5 x = rows5 y ↔ x = y := by
  simp only [rows5,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows5_layout : rows5 pin5 =
    [layout 39, layout 40, layout 41, layout 42] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

/-- Each occurrence in blocks 43 through 49 is independently editable. -/
abbrev Fields6 := ((((DD × DD) × (DD × (DD × D))) × ((DD × DD) × (DD × (DD × D)))) × (((DD × DD) × (DD × (DD × DD))) × ((DD × D) × (D × (D × D)))))

def codec6 : Codec Fields6 :=
  (pair (pair (pair (pair (frame "    bb43: {\n        _" RegSyntax.two "")
    (frame " = BackendStatus::Exhausted;\n        _" RegSyntax.two ""))
    (pair (frame " = std::option::Option::<std::string::String>::None;\n        _" RegSyntax.two "")
    (pair (frame " = std::option::Option::<std::string::String>::None;\n        _" RegSyntax.two "")
    (frame " = &_" RegSyntax.digit ""))))
    (pair (pair (frame ";\n        _" RegSyntax.two "")
    (frame " = HashSet::<Vec<usize>>::len(move _" RegSyntax.two ""))
    (pair (frame ") -> [return: bb44, unwind unreachable];\n    }\n\n    bb44: {\n        _" RegSyntax.two "")
    (pair (frame " = copy _" RegSyntax.two "")
    (frame ";\n        _" RegSyntax.digit "")))))
    (pair (pair (pair (frame " = BackendResult { status: move _" RegSyntax.two "")
    (frame ", witness: move _" RegSyntax.two ""))
    (pair (frame ", relation: move _" RegSyntax.two "")
    (pair (frame ", visited_states: move _" RegSyntax.two "")
    (frame ", generated_transitions: move _" RegSyntax.two ""))))
    (pair (pair (frame ", analysis_ms: copy _" RegSyntax.two "")
    (frame ", witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n    bb45: {\n        drop(_" RegSyntax.digit ""))
    (pair (frame ") -> [return: bb46, unwind unreachable];\n    }\n\n    bb46: {\n        drop(_" RegSyntax.digit "")
    (pair (frame ") -> [return: bb49, unwind unreachable];\n    }\n\n    bb47: {\n        drop(_" RegSyntax.digit "")
    (frame ") -> [return: bb48, unwind unreachable];\n    }\n\n    bb48: {\n        drop(_" RegSyntax.digit ") -> [return: bb49, unwind unreachable];\n    }\n\n    bb49: {\n        return;\n    }\n}\n"))))))

def pin6 : Fields6 :=
  (((((7, 8), (7, 9)), ((8, 0), ((8, 2), 8))), (((8, 1), (8, 2)), ((8, 3), ((1, 3), 0)))), ((((7, 8), (7, 9)), ((8, 0), ((8, 1), (8, 3)))), (((6, 2), 8), (7, (8, 7)))))

def rows6 (x : Fields6) : List (List Nat) :=
  [[(number x.1.1.1.1), (number x.1.1.1.2), (number x.1.1.2.1), (number x.1.1.2.2.1), (x.1.1.2.2.2.val), (number x.1.2.1.1), (number x.1.2.1.2)],
   [(number x.1.2.2.1), (number x.1.2.2.2.1), (x.1.2.2.2.2.val), (number x.2.1.1.1), (number x.2.1.1.2), (number x.2.1.2.1), (number x.2.1.2.2.1), (number x.2.1.2.2.2), (number x.2.2.1.1)],
   [(x.2.2.1.2.val)],
   [(x.2.2.2.1.val)],
   [(x.2.2.2.2.1.val)],
   [(x.2.2.2.2.2.val)],
   []]

theorem rows6_inj (x y : Fields6) : rows6 x = rows6 y ↔ x = y := by
  simp only [rows6,List.cons.injEq,decimal_eq,Fin.val_inj,Prod.ext_iff,and_assoc,
    and_true]

theorem rows6_layout : rows6 pin6 =
    [layout 43, layout 44, layout 45, layout 46, layout 47, layout 48, layout 49] := rfl

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

abbrev Image := (((Fields0 × Fields1) × (Fields2 × Fields3)) × ((RegSyntax.Wiring × Fields4) × (Fields5 × Fields6)))

def middle : Codec RegSyntax.Wiring :=
  (pair (pair (pair RegSyntax.c20
    (pair RegSyntax.c21
    RegSyntax.c22))
    (pair (pair RegSyntax.c23
    RegSyntax.c24)
    (pair RegSyntax.c25
    RegSyntax.c26)))
    (pair (pair (pair RegSyntax.c27
    RegSyntax.c28)
    (pair RegSyntax.c29
    RegSyntax.c30))
    (pair (pair RegSyntax.c31
    RegSyntax.c32)
    (pair RegSyntax.c33
    RegSyntax.c34))))

def grammar : Codec Image :=
  frame "fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {\n    debug nfa => _1;\n    debug input => _2;\n    debug config => _3;\n    let mut _0: analysis::BackendResult;\n    let _4: std::time::Instant;\n    let mut _6: u64;\n    let _9: bool;\n    let mut _10: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _11: std::vec::Vec<usize>;\n    let mut _12: &std::vec::Vec<usize>;\n    let mut _14: std::str::Chars<'_>;\n    let mut _15: std::str::Chars<'_>;\n    let mut _17: std::option::Option<char>;\n    let mut _18: &mut std::str::Chars<'_>;\n    let mut _19: isize;\n    let mut _21: bool;\n    let mut _22: &std::time::Duration;\n    let _23: std::time::Duration;\n    let mut _24: &std::time::Instant;\n    let mut _25: &std::time::Duration;\n    let mut _26: analysis::BackendStatus;\n    let mut _27: std::option::Option<std::string::String>;\n    let mut _28: std::option::Option<std::string::String>;\n    let mut _29: usize;\n    let mut _30: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _31: usize;\n    let mut _32: u128;\n    let mut _33: &std::time::Duration;\n    let _34: std::time::Duration;\n    let mut _35: &std::time::Instant;\n    let mut _36: (usize, bool);\n    let _38: &[usize];\n    let _39: &std::vec::Vec<usize>;\n    let mut _40: bool;\n    let mut _41: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let _42: &std::vec::Vec<usize>;\n    let mut _43: bool;\n    let mut _44: usize;\n    let mut _45: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _46: usize;\n    let mut _47: analysis::BackendStatus;\n    let mut _48: std::option::Option<std::string::String>;\n    let mut _49: std::option::Option<std::string::String>;\n    let mut _50: usize;\n    let mut _51: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _52: usize;\n    let mut _53: u128;\n    let mut _54: &std::time::Duration;\n    let _55: std::time::Duration;\n    let mut _56: &std::time::Instant;\n    let _57: bool;\n    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _59: std::vec::Vec<usize>;\n    let mut _60: &std::vec::Vec<usize>;\n    let mut _61: std::vec::Vec<usize>;\n    let mut _63: &std::time::Duration;\n    let _64: std::time::Duration;\n    let mut _65: &std::time::Instant;\n    let mut _66: bool;\n    let _67: &[usize];\n    let _68: &std::vec::Vec<usize>;\n    let mut _69: analysis::BackendStatus;\n    let mut _70: std::option::Option<std::string::String>;\n    let mut _71: std::string::String;\n    let mut _72: std::option::Option<std::string::String>;\n    let mut _73: std::string::String;\n    let mut _74: &str;\n    let mut _75: usize;\n    let mut _76: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _77: usize;\n    let mut _78: analysis::BackendStatus;\n    let mut _79: std::option::Option<std::string::String>;\n    let mut _80: std::option::Option<std::string::String>;\n    let mut _81: usize;\n    let mut _82: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _83: usize;\n    scope 1 {\n        debug started => _4;\n        let _5: std::time::Duration;\n        scope 2 {\n            debug deadline => _5;\n            let mut _7: std::vec::Vec<usize>;\n            scope 3 {\n                debug subset => _7;\n                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;\n                scope 4 {\n                    debug seen => _8;\n                    let mut _13: usize;\n                    scope 5 {\n                        debug generated => _13;\n                        let mut _16: std::str::Chars<'_>;\n                        let _62: u128;\n                        scope 6 {\n                            debug iter => _16;\n                            let _20: char;\n                            scope 7 {\n                                debug ch => _20;\n                                let _37: std::vec::Vec<usize>;\n                                scope 8 {\n                                    debug next => _37;\n                                }\n                            }\n                        }\n                        scope 9 {\n                            debug analysis_ms => _62;\n                        }\n                    }\n                }\n            }\n        }\n    }\n\n"
    (pair (pair (pair codec0
    codec1)
    (pair codec2
    codec3))
    (pair (pair middle
    codec4)
    (pair codec5
    codec6))) ""

def original : Image := (((pin0, pin1), (pin2, pin3)), ((RegSyntax.original, pin4), (pin5, pin6)))

def listing := printCode grammar original

theorem parse_image (s : String) (x : Image) :
    decode grammar s = some x ↔ s = printCode grammar x := decode_iff _ _ _

theorem print_parse (x : Image) : decode grammar (printCode grammar x) = some x :=
  roundtrip _ _

end RegexRel.Outer

namespace RegexRel.Outer

def lower (x : Image) : Plan
  | 0 => (rows0 x.1.1.1).getD 0 []
  | 1 => (rows0 x.1.1.1).getD 1 []
  | 2 => (rows0 x.1.1.1).getD 2 []
  | 3 => (rows0 x.1.1.1).getD 3 []
  | 4 => (rows0 x.1.1.1).getD 4 []
  | 5 => (rows0 x.1.1.1).getD 5 []
  | 6 => (rows1 x.1.1.2).getD 0 []
  | 7 => (rows1 x.1.1.2).getD 1 []
  | 8 => (rows1 x.1.1.2).getD 2 []
  | 9 => (rows1 x.1.1.2).getD 3 []
  | 10 => (rows1 x.1.1.2).getD 4 []
  | 11 => (rows1 x.1.1.2).getD 5 []
  | 12 => (rows2 x.1.2.1).getD 0 []
  | 13 => (rows2 x.1.2.1).getD 1 []
  | 14 => (rows2 x.1.2.1).getD 2 []
  | 15 => (rows2 x.1.2.1).getD 3 []
  | 16 => (rows3 x.1.2.2).getD 0 []
  | 17 => (rows3 x.1.2.2).getD 1 []
  | 18 => (rows3 x.1.2.2).getD 2 []
  | 19 => (rows3 x.1.2.2).getD 3 []
  | 35 => (rows4 x.2.1.2).getD 0 []
  | 36 => (rows4 x.2.1.2).getD 1 []
  | 37 => (rows4 x.2.1.2).getD 2 []
  | 38 => (rows4 x.2.1.2).getD 3 []
  | 39 => (rows5 x.2.2.1).getD 0 []
  | 40 => (rows5 x.2.2.1).getD 1 []
  | 41 => (rows5 x.2.2.1).getD 2 []
  | 42 => (rows5 x.2.2.1).getD 3 []
  | 43 => (rows6 x.2.2.2).getD 0 []
  | 44 => (rows6 x.2.2.2).getD 1 []
  | 45 => (rows6 x.2.2.2).getD 2 []
  | 46 => (rows6 x.2.2.2).getD 3 []
  | 47 => (rows6 x.2.2.2).getD 4 []
  | 48 => (rows6 x.2.2.2).getD 5 []
  | 49 => (rows6 x.2.2.2).getD 6 []
  | _ => []

def chargedCode (x : Image) := RegSyntax.lower x.2.1.1

theorem tables : lower original = layout ∧ chargedCode original = RegSyntax.code := by
  constructor
  · funext pc
    match pc with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | 8 => rfl
    | 9 => rfl
    | 10 => rfl
    | 11 => rfl
    | 12 => rfl
    | 13 => rfl
    | 14 => rfl
    | 15 => rfl
    | 16 => rfl
    | 17 => rfl
    | 18 => rfl
    | 19 => rfl
    | 20 => rfl
    | 21 => rfl
    | 22 => rfl
    | 23 => rfl
    | 24 => rfl
    | 25 => rfl
    | 26 => rfl
    | 27 => rfl
    | 28 => rfl
    | 29 => rfl
    | 30 => rfl
    | 31 => rfl
    | 32 => rfl
    | 33 => rfl
    | 34 => rfl
    | 35 => rfl
    | 36 => rfl
    | 37 => rfl
    | 38 => rfl
    | 39 => rfl
    | 40 => rfl
    | 41 => rfl
    | 42 => rfl
    | 43 => rfl
    | 44 => rfl
    | 45 => rfl
    | 46 => rfl
    | 47 => rfl
    | 48 => rfl
    | 49 => rfl
    | _ + 50 => rfl
  · rfl

end RegexRel.Outer

namespace RegexRel.Outer

theorem faithful (x y : Image) (h : lower x = lower y) (mid : x.2.1.1 = y.2.1.1) :
    x = y := by
  have h0 : x.1.1.1 = y.1.1.1 := by
    apply (rows0_inj _ _).mp
    exact congrArg (fun f : Plan => [f 0, f 1, f 2, f 3, f 4, f 5]) h
  have h1 : x.1.1.2 = y.1.1.2 := by
    apply (rows1_inj _ _).mp
    exact congrArg (fun f : Plan => [f 6, f 7, f 8, f 9, f 10, f 11]) h
  have h2 : x.1.2.1 = y.1.2.1 := by
    apply (rows2_inj _ _).mp
    exact congrArg (fun f : Plan => [f 12, f 13, f 14, f 15]) h
  have h3 : x.1.2.2 = y.1.2.2 := by
    apply (rows3_inj _ _).mp
    exact congrArg (fun f : Plan => [f 16, f 17, f 18, f 19]) h
  have h4 : x.2.1.2 = y.2.1.2 := by
    apply (rows4_inj _ _).mp
    exact congrArg (fun f : Plan => [f 35, f 36, f 37, f 38]) h
  have h5 : x.2.2.1 = y.2.2.1 := by
    apply (rows5_inj _ _).mp
    exact congrArg (fun f : Plan => [f 39, f 40, f 41, f 42]) h
  have h6 : x.2.2.2 = y.2.2.2 := by
    apply (rows6_inj _ _).mp
    exact congrArg (fun f : Plan => [f 43, f 44, f 45, f 46, f 47, f 48, f 49]) h
  exact Prod.ext (Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3))
    (Prod.ext (Prod.ext mid h4) (Prod.ext h5 h6))

end RegexRel.Outer

namespace RegexRel.Outer

set_option maxRecDepth 80000 in
set_option maxHeartbeats 3000000 in
theorem listing_eq : listing = RegSyntax.listing := by decide +kernel

theorem compiler_eq : listing = MirBlocks.listing :=
  listing_eq.trans RegContract.same_listing

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

def load (s : String) : Option Image :=
  if s = listing then decode grammar s else none

theorem accepts (s : String) (x : Image) :
    load s = some x ↔ s = MirBlocks.listing ∧ x = original := by
  rw [← compiler_eq]
  by_cases h : s = listing
  · subst s
    have r : decode grammar listing = some original := print_parse _
    simp only [load,↓reduceIte,r,Option.some.injEq,true_and]
    exact eq_comm
  · simp [load,h]

theorem rejected (s : String) : load s = none ↔ s ≠ MirBlocks.listing := by
  constructor
  · intro h e
    rw [(accepts _ original).mpr ⟨e,rfl⟩] at h
    contradiction
  · intro h
    rw [← compiler_eq] at h
    exact ite_eq_right h

end RegexRel.Outer

namespace RegexRel.Outer

open SliceGrammar
open RegSyntax (D DD digit two number)

theorem reroute (x : Image) (fixed : x.2.1.1 = RegSyntax.original) (h : x ≠ original) :
    decode grammar (printCode grammar x) = some x ∧
    (∃ pc, lower x pc ≠ layout pc) ∧ load (printCode grammar x) = none := by
  have diff : printCode grammar x ≠ MirBlocks.listing := by
    rw [← compiler_eq]
    exact fun e => h (unique grammar e)
  refine ⟨print_parse x,?_,(rejected _).mpr diff⟩
  by_contra! equ
  exact h (faithful x original ((funext equ).trans tables.1.symm) fixed)

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw ms)
open RustPublicParsedMatch (sourceWord)


def interpret (text : String) (c : Context) : Option Raw :=
  (load text).bind fun x => execute (lower x) (chargedCode x) c

theorem compatible (text : String) (c : Context) :
    interpret text c = RegContract.interpretListing text c := by
  by_cases h : text = MirBlocks.listing
  · have hg := (RegContract.gates text).mpr ((MirBlocks.load_iff _ _).mpr ⟨h,rfl⟩)
    rw [interpret,(accepts text original).mpr ⟨h,rfl⟩,Option.bind_some,tables.1,tables.2,
        execute_eq,RegContract.interpretListing,hg,Option.bind_some,RegSyntax.code]
  · rw [interpret,(rejected _).mpr h,RegContract.mismatch h]
    rfl

theorem exact_input {text : String} {c : Context} {r : Raw}
    (h : interpret text c = some r) : text = MirBlocks.listing := by
  obtain ⟨x,p,_⟩ := Option.bind_eq_some_iff.mp h
  exact ((accepts _ _).mp p).1

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw Regs ms maxWord)
open MirTrace (State Ends step)
open MirContract (Valid cost)
open MirLoop (expected)

theorem drive_sound {α : Type} {m : MirTrace.Machine α} {s z : State α} {xs : List Nat} {n : Nat}
    (h : MirContract.drive m n s = some (xs,z)) : Ends m s xs z ∧ xs.length ≤ n := by
  induction n generalizing s xs z with
  | zero =>
    rw [MirContract.drive] at h
    split at h
    · rename_i ret
      cases h
      exact ⟨⟨rfl,ret⟩,Nat.le_refl 0⟩
    · contradiction
  | succ n ih =>
    rw [MirContract.drive] at h
    split at h
    · rename_i ret
      cases h
      exact ⟨⟨rfl,ret⟩,Nat.zero_le _⟩
    · obtain ⟨u,next,tailRun⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ys,t⟩,rest,out⟩ := Option.bind_eq_some_iff.mp tailRun
      cases out
      obtain ⟨⟨r,ret⟩,len⟩ := ih rest
      exact ⟨⟨MirTrace.cons_iff.mpr ⟨rfl,u,next,r⟩,ret⟩,Nat.succ_le_succ len⟩

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw Regs ms maxWord)
open MirTrace (State Ends step)
open MirContract (Valid cost)
open MirLoop (expected)

theorem within (text : String) (c : Context) (n : Nat) (xs : List Nat) (z : State Regs) :
    MirContract.execute text c n = some (xs,z) ↔ Valid text c xs z ∧ xs.length ≤ n := by
  constructor
  · intro h
    obtain ⟨p,img,run⟩ := Option.bind_eq_some_iff.mp h
    have result := drive_sound run
    exact ⟨⟨p,img,result.1⟩,result.2⟩
  · rintro ⟨⟨p,img,path⟩,budget⟩
    exact Option.bind_eq_some_iff.mpr ⟨p,img,MirContract.drives path budget⟩

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw Regs ms maxWord)
open MirTrace (State Ends step)
open MirContract (Valid cost)
open MirLoop (expected)

theorem threshold_trace {text : String} {c : Context} {xs : List Nat} {z : State Regs}
    (unique : ∀ ys t, Valid text c ys t ↔ ys = xs ∧ t = z) (n : Nat) :
    MirContract.execute text c n = if xs.length ≤ n then some (xs,z) else none := by
  split
  · exact (within _ _ _ _ _).mpr ⟨(unique _ _).mpr ⟨rfl,rfl⟩,by assumption⟩
  · rename_i short
    cases e : MirContract.execute text c n with
    | none => rfl
    | some pair =>
      obtain ⟨ys,t⟩ := pair
      have ⟨valid,len⟩ := (within _ _ _ _ _).mp e
      have same := ((unique ys t).mp valid).1
      exact False.elim (short (same ▸ len))

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals (Context Raw Regs ms maxWord)
open MirTrace (State Ends step)
open MirContract (Valid cost)
open MirLoop (expected)

theorem tight {text : String} {c : Context} {xs : List Nat} {r : RustNfaMatch.Report}
    (exactCost : MirCost.Exact r xs)
    (unique : ∀ ys t, Valid text c ys t ↔ ys = xs ∧ t = MirLocals.halt (expected c r)) :
    (∀ n, MirContract.execute text c n =
      if cost r ≤ n then some (xs,MirLocals.halt (expected c r)) else none) ∧
    (∀ n, MirContract.execute text c n = none ↔ n < cost r) := by
  have eq : xs.length = cost r := exactCost.2.2.2.2.2.1
  have all := threshold_trace unique
  rw [eq] at all
  refine ⟨all,fun n => ?_⟩
  rw [all]
  by_cases h : cost r ≤ n
  · rw [ite_eq_left h]
    exact ⟨(fun e => nomatch e),fun lt => False.elim (Nat.not_lt.mpr h lt)⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => Nat.lt_of_not_ge h,fun _ => rfl⟩

end RegexRel.Outer

namespace RegexRel.Outer

open MirLocals MirLoop MirCost MirContract
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)

open SlicePublic (Fits)

theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (nanos : Nat → Nat) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr)
    (fits : s.length ≤ maxWord) :
    ∃ g start keys r xs,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      (let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
       let o := AnalysisGateway.project g.states.length cap d s r
       interpret text c = some (expected c r) ∧
       Exact r xs ∧ MirContract.execute text c (cost r) = some (xs,halt (expected c r)) ∧
       (∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r)) ∧
       (∀ n, MirContract.execute text c n =
          if cost r ≤ n then some (xs,halt (expected c r)) else none) ∧
       (∀ n, MirContract.execute text c n = none ↔ n < cost r) ∧
       AnalysisContract.check (extract cs ns a t) debug policy resources pattern s cap d (clock nanos) =
         .ok (some (.returned "in_process_automata" o)) ∧
       Earliest cap d 0 (tests (clock nanos) 0 {start} keys.tail)
         r.position.cursor (AnalysisExecute.reason r.stop) ∧
       MatchExactAdmission.Charges s.length r ∧
       o.visited = (expected c r).visited ∧ o.generated = (expected c r).generated ∧
       (o.witness = some ⟨s,"in_language",s.length⟩ ↔ (expected c r).witness = some s) ∧
       AnalysisContract.Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos))) := by
  obtain ⟨g,start,keys,r,xs,built,firstKey,route,ran,counts,driven,all,reported,earliest,charges,
    vis,gen,wit,answers⟩ :=
    RegContract.contract cs ns a t text ok image debug policy resources pattern s cap d nanos
      out sameWord positiveWord repeatFits parsed room fits
  let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
  have runFull : interpret text c = some (expected c r) := (compatible text c).trans ran
  have bound := tight (c := c) (text := text) counts all
  exact ⟨g,start,keys,r,xs,built,firstKey,route,runFull,counts,driven,all,bound.1,bound.2,
    reported,earliest,charges,vis,gen,wit,answers⟩

end RegexRel.Outer
