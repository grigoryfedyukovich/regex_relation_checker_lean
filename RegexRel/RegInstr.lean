module

public import RegexRel.RegFile

@[expose] public section
namespace RegexRel.RegInstr

open RegFile

inductive Instr where
  | assign (dst : Nat) (a : Arg)
  | ref (dst src : Nat) (isMut : Bool)
  | addOne (dst : Nat) (a : Arg)
  | derefKey (dst : Nat) (a : Arg)
  | step (dst : Nat) (nfa input ch : Arg)
  | contains (dst : Nat) (t k : Arg)
  | len (dst : Nat) (t : Arg)
  | cap (dst : Nat) (cfg : Arg)
  | ge (dst : Nat) (a b : Arg)
  | clone (dst : Nat) (k : Arg)
  | insert (dst : Nat) (t k : Arg)
  | limit (dst : Nat)
  | absent (dst : Nat)
  | elapsed (dst : Nat) (timer : Arg)
  | millis (dst : Nat) (duration : Arg)
  | pack (dst : Nat) (status witness relation visited gen time : Arg)
  | drop (src : Nat)
  deriving DecidableEq

/-- Operands are evaluated from left to right. Each further read sees
the store left by the previous move. Absent or ill-shaped reads stop. -/
def exec (op : Instr) (s : Store) : Option Store := do
  match op with
  | .assign d a =>
    let (v,u) ← fetch s a
    return write u d v
  | .ref d n exclusiveAccess => borrow s d n exclusiveAccess
  | .addOne d a =>
    let (.word n,u) ← fetch s a | none
    return write u d (.pair ((n+1) % (2^64)) (decide (2^64 ≤ n+1)))
  | .derefKey d a =>
    let (.ptr false n,u) ← fetch s a | none
    let .key _ ← u n | none
    return write u d (.slice n)
  | .step d g src ch =>
    let (.graph graph slots,u) ← fetch s g | none
    let (.slice n,v) ← fetch u src | none
    let (.scalar c,w) ← fetch v ch | none
    let .key key ← w n | none
    let next ← RustNfaStep.step graph slots key c
    return write w d (.key next)
  | .contains d table key =>
    let (tp,u) ← fetch s table
    let (kp,v) ← fetch u key
    let .keys t ← deref v tp | none
    let .key k ← deref v kp | none
    return write v d (.bit (decide (k ∈ t)))
  | .len d table =>
    let (tp,u) ← fetch s table
    let .keys t ← deref u tp | none
    return write u d (.word t.card)
  | .cap d cfg =>
    let (.config n,u) ← fetch s cfg | none
    return write u d (.word n)
  | .ge d a b =>
    let (.word i,u) ← fetch s a | none
    let (.word j,v) ← fetch u b | none
    return write v d (.bit (decide (j ≤ i)))
  | .clone d key =>
    let (p,u) ← fetch s key
    let .key k ← deref u p | none
    return write u d (.key k)
  | .insert d table key =>
    let (p,u) ← fetch s table
    let (.key k,v) ← fetch u key | none
    let .keys t ← deref v p | none
    let w ← replace v (.keys (insert k t)) p
    return write w d (.bit (decide (k ∉ t)))
  | .limit d => return write s d .limit
  | .absent d => return write s d .absent
  | .elapsed d timer =>
    let (p,u) ← fetch s timer
    let .timer n ← deref u p | none
    return write u d (.duration n)
  | .millis d duration =>
    let (p,u) ← fetch s duration
    let .duration n ← deref u p | none
    return write u d (.word (n/1000000))
  | .pack d status witness relation visited gen time =>
    let (.limit,u) ← fetch s status | none
    let (.absent,v) ← fetch u witness | none
    let (.absent,w) ← fetch v relation | none
    let (.word l,x) ← fetch w visited | none
    let (.word n,y) ← fetch x gen | none
    let (.word ms,z) ← fetch y time | none
    return write z d (.report l n ms)
  | .drop i =>
    let _ ← s i
    return clear s i

inductive Exit where
  | jump (target : Nat)
  | branch (a : Arg) (no yes : Nat)
  | checked (pair diagnostic target : Nat)
  deriving DecidableEq

structure Block where
  body : List Instr
  term : Exit
  deriving DecidableEq

abbrev Point := Nat × Store
abbrev Code := Nat → Option Block

/-- A successful assertion consumes the flag field and leaves its sibling
as the only remaining component. The diagnostic is used only on abort. -/
def leave (exit : Exit) (s : Store) : Option Point := do
  match exit with
  | .jump pc => return (pc,s)
  | .branch a no yes =>
    let (.bit b,t) ← fetch s a | none
    return (if b then yes else no,t)
  | .checked i _ target =>
    let .pair n false ← s i | none
    return (target,write s i (.word n))

def many : List Instr → Store → Option Store
  | [], s => some s
  | op :: xs, s => (exec op s).bind (many xs)

def eval (b : Block) (s : Store) := (many b.body s).bind (leave b.term)
def tick (p : Code) (pc : Nat) (s : Store) := (p pc).bind fun b => eval b s

theorem many_append (xs ys : List Instr) (s : Store) :
    many (xs ++ ys) s = (many xs s).bind (many ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih =>
    rw [List.cons_append,many,many]
    cases exec op s with
    | none => rfl
    | some t => exact ih t

theorem move_twice {s : Store} {i d j : Nat} (ne : i ≠ d) :
    many [.assign d (.take i),.assign j (.take i)] s = none := by
  cases h : s i <;> simp [many,exec,fetch,write,clear,h,ne]

theorem wrong_permission (s : Store) (d i j n : Nat)
    (shared : s i = some (.ptr false n)) :
    exec (.insert d (.take i) (.take j)) s = none := by
  simp only [exec,fetch,shared,Option.map_some,Option.bind_eq_bind,Option.bind_some]
  cases clear s i j with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    simp only [Option.map_some, Option.bind_some]
    cases deref (clear (clear s i) j) (.ptr false n) with
    | none => rfl
    | some val => cases val <;> rfl

theorem moved_branch {s : Store} {i b} (ok : s i = some (.bit b)) (no yes : Nat) :
    leave (.branch (.take i) no yes) s = some (if b then yes else no, clear s i) := by
  simp [leave,fetch,ok]

end RegexRel.RegInstr
