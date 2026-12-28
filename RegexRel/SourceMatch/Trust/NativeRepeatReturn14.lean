module

public import RegexRel.SourceMatch.Trust.NativeFrame14
public import RegexRel.SourceMatch.Trust.NativeLoan14

/-! The repetition frame receives the atom's Result in slot 4. The moves
into ControlFlow and its projected payload use the same place and byte
span. On either unquantified branch the drop flag is cleared before the
owner moves to slot 0. A quantified branch stops with slot 2 still live. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatReturn14

open NativeFrame14 (Stack Region Cell setCell init fetch)
open NativeLoan14 (Place)

structure Expr where
  place : Place
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

abbrev AtomResult (err : Type) := Except err Expr
abbrev Look := Option (Nat × Char)

inductive Value (receiver err : Type) where
  | self (r : receiver)
  | shared (r : receiver)
  | expr (x : Expr)
  | result (x : AtomResult err)
  | flow (x : AtomResult err)
  | residual (e : err)
  | look (x : Look)
  | flag (b : Bool)
  | word (n : Nat)
  | scalar (c : Char)
  deriving Repr

structure Checkpoint (receiver err state : Type) where
  block : Nat
  state : state
  stack : Stack (Value receiver err)

variable {receiver err state : Type}

abbrev Peek (state receiver : Type) := state → receiver → Option (state × Look)

def copyable : Value receiver err → Bool
  | .self _ | .flag _ | .word _ | .scalar _ => true
  | _ => false

def inspect (cap : Nat) (f : Region) (s : Stack α) (j : Nat) : Option α := do
  let addr ← f.locate cap j
  (s addr).value

def transfer (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (src dst : Nat)
    (convert : Value receiver err → Option (Value receiver err)) : Option (Stack (Value receiver err)) := do
  let (v,t) ← fetch cap f copyable s (.move src)
  let w ← convert v
  init cap f t dst w

def flag (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (b : Bool) :
    Option (Stack (Value receiver err)) := do
  let a ← f.locate cap 88
  let some (.flag _) := (s a).value | none
  return setCell s a (.initialized (.flag b))

def resultTag : AtomResult err → Nat
  | .ok _ => 0
  | .error _ => 1

def branch (cap : Nat) (f : Region) (s : Stack (Value receiver err)) :
    Option (Nat × Stack (Value receiver err)) := do
  let s ← transfer cap f s 4 3 fun
    | .result r => some (.flow r)
    | _ => none
  let .flow r ← inspect cap f s 3 | none
  let s ← init cap f s 5 (.word (resultTag r))
  let (.word tag,s) ← fetch cap f copyable s (.move 5) | none
  return (tag,s)

def beforePeek (cap : Nat) (f : Region) (s : Stack (Value receiver err)) :
    Option (receiver × Stack (Value receiver err)) := do
  let s ← transfer cap f s 3 7 fun
    | .flow (.ok x) => some (.expr x)
    | _ => none
  let s ← flag cap f s true
  let s ← transfer cap f s 7 2 fun
    | .expr x => some (.expr x)
    | _ => none
  let .self r ← inspect cap f s 1 | none
  let s ← init cap f s 12 (.shared r)
  let (.shared r,s) ← fetch cap f copyable s (.move 12) | none
  return (r,s)

def inspectLook (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (look : Look) :
    Option (Nat × Stack (Value receiver err)) := do
  let s ← init cap f s 11 (.look look)
  let .look v ← inspect cap f s 11 | none
  let s ← init cap f s 13 (.word (if v.isSome then 1 else 0))
  let (.word tag,s) ← fetch cap f copyable s (.move 13) | none
  return (tag,s)

def scalarTarget (c : Char) : Nat :=
  if c = '*' then 13 else if c = '+' then 12 else if c = '?' then 11 else if c = '{' then 10 else 9

def someLook (cap : Nat) (f : Region) (s : Stack (Value receiver err)) :
    Option (Nat × Stack (Value receiver err)) := do
  let .look (some (offset,c)) ← inspect cap f s 11 | none
  let s ← init cap f s 9 (.word offset)
  let s ← init cap f s 10 (.scalar c)
  let (.scalar c,s) ← fetch cap f copyable s (.copy 10) | none
  return (scalarTarget c,s)

def clearDrop (cap : Nat) (f : Region) (s : Stack (Value receiver err)) :
    Option (Stack (Value receiver err)) := do
  let (.flag false,s) ← fetch cap f copyable s (.copy 88) | none
  flag cap f s false

def plain (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (scratch : Nat) :
    Option (Stack (Value receiver err)) := do
  let s ← flag cap f s false
  let s ← transfer cap f s 2 scratch fun
    | .expr x => some (.expr x)
    | _ => none
  let s ← transfer cap f s scratch 0 fun
    | .expr x => some (.result (.ok x))
    | _ => none
  clearDrop cap f s

def early (cap : Nat) (f : Region) (s : Stack (Value receiver err)) :
    Option (Stack (Value receiver err)) := do
  let s ← transfer cap f s 3 6 fun
    | .flow (.error e) => some (.residual e)
    | _ => none
  -- The call row spells the by-value residual operand copy _6. Read
  -- it in place. The identity conversion retains its sole payload in _0.
  let .residual e ← inspect cap f s 6 | none
  let a ← f.locate cap 6
  let s ← init cap f (setCell s a .moved) 0 (.result (.error e))
  flag cap f s false

/-- Continue at bb1 with the completed atom call. The peek callback is used
once on success. A quantifier returns a checkpoint at the entry of its
selected arm, with the copied offset and character in slots 9 and 10. -/
def resume (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (current : state)
    (peek : Peek state receiver) : Option (Checkpoint receiver err state) := do
  let (tag,s) ← branch cap f s
  match tag with
  | 0 =>
    let (r,s) ← beforePeek cap f s
    let (current,look) ← peek current r
    let (tag,s) ← inspectLook cap f s look
    match tag with
    | 0 => return ⟨59,current,← plain cap f s 8⟩
    | 1 =>
      let (target,s) ← someLook cap f s
      if target = 9 then return ⟨59,current,← plain cap f s 35⟩
      else return ⟨target,current,s⟩
    | _ => none
  | 1 => return ⟨59,current,← early cap f s⟩
  | _ => none

/-- Start at bb0 and consume the child's physical return slot via the shared
stack call model. The body receives the local projection of the new frame. -/
def execute (cap : Nat) (f atom : Region) (s : Stack (Value receiver err)) (current : state)
    (body : state → Stack (Value receiver err) → Option (state × Stack (Value receiver err)))
    (peek : Peek state receiver) : Option (Checkpoint receiver err state) := do
  let s ← init cap f s 88 (.flag false)
  let (current,s) ← NativeFrame14.call cap f atom copyable body current s [.copy 1] 4
  resume cap f s current peek

def rows : List (Nat × String) :=
  [(54805,"    bb0: {"),
   (54806,"        _88 = const false;"),
   (54807,"        _4 = Parser::<'_>::parse_atom(copy _1) -> [return: bb1, unwind unreachable];"),
   (54808,"    }"),
   (54810,"    bb1: {"),
   (54811,"        _3 = <Result<Expr, FrontendError> as Try>::branch(move _4) -> [return: bb2, unwind unreachable];"),
   (54812,"    }"),
   (54814,"    bb2: {"),
   (54815,"        _5 = discriminant(_3);"),
   (54816,"        switchInt(move _5) -> [0: bb4, 1: bb5, otherwise: bb3];"),
   (54817,"    }"),
   (54819,"    bb3: {"),
   (54820,"        unreachable;"),
   (54821,"    }"),
   (54823,"    bb4: {"),
   (54824,"        _7 = move ((_3 as Continue).0: ast::Expr);"),
   (54825,"        _88 = const true;"),
   (54826,"        _2 = move _7;"),
   (54827,"        _12 = &(*_1);"),
   (54828,"        _11 = Parser::<'_>::peek(move _12) -> [return: bb6, unwind unreachable];"),
   (54829,"    }"),
   (54831,"    bb5: {"),
   (54832,"        _6 = move ((_3 as Break).0: std::result::Result<!, parser::FrontendError>);"),
   (54833,"        _0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _6) -> [return: bb58, unwind unreachable];"),
   (54834,"    }"),
   (54836,"    bb6: {"),
   (54837,"        _13 = discriminant(_11);"),
   (54838,"        switchInt(move _13) -> [1: bb7, 0: bb8, otherwise: bb3];"),
   (54839,"    }"),
   (54841,"    bb7: {"),
   (54842,"        _9 = copy (((_11 as Some).0: (usize, char)).0: usize);"),
   (54843,"        _10 = copy (((_11 as Some).0: (usize, char)).1: char);"),
   (54844,"        switchInt(copy _10) -> [42: bb13, 43: bb12, 63: bb11, 123: bb10, otherwise: bb9];"),
   (54845,"    }"),
   (54847,"    bb8: {"),
   (54848,"        _88 = const false;"),
   (54849,"        _8 = move _2;"),
   (54850,"        _0 = Result::<Expr, FrontendError>::Ok(move _8);"),
   (54851,"        goto -> bb61;"),
   (54852,"    }"),
   (54854,"    bb9: {"),
   (54855,"        _88 = const false;"),
   (54856,"        _35 = move _2;"),
   (54857,"        _0 = Result::<Expr, FrontendError>::Ok(move _35);"),
   (54858,"        goto -> bb61;"),
   (54859,"    }"),
   (54861,"    bb10: {"),
   (54862,"        _31 = Parser::<'_>::parse_braced_quantifier(copy _1) -> [return: bb20, unwind unreachable];"),
   (54863,"    }"),
   (54865,"    bb11: {"),
   (54866,"        _26 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"),
   (54867,"    }"),
   (54869,"    bb12: {"),
   (54870,"        _22 = Parser::<'_>::bump(copy _1) -> [return: bb16, unwind unreachable];"),
   (54871,"    }"),
   (54873,"    bb13: {"),
   (54874,"        _18 = Parser::<'_>::bump(copy _1) -> [return: bb14, unwind unreachable];"),
   (54875,"    }"),
   (55108,"    bb58: {"),
   (55109,"        _88 = const false;"),
   (55110,"        goto -> bb59;"),
   (55111,"    }"),
   (55113,"    bb59: {"),
   (55114,"        return;"),
   (55115,"    }"),
   (55117,"    bb60: {"),
   (55118,"        drop(_2) -> [return: bb58, unwind unreachable];"),
   (55119,"    }"),
   (55121,"    bb61: {"),
   (55122,"        switchInt(copy _88) -> [0: bb58, otherwise: bb60];"),
   (55123,"    }")]

def checked (lines : List String) : Bool :=
  rows.all fun (line,row) => lines[line-1]? == some row

structure Image (lines : List String) : Type where
  bound : checked lines = true

def load (lines : List String) : Option (Image lines) :=
  if h : checked lines = true then some ⟨h⟩ else none

theorem Image.captures (im : Image lines) (row : Nat × String) (mem : row ∈ rows) :
    lines[row.1-1]? = some row.2 :=
  eq_of_beq (List.all_eq_true.mp im.bound row mem)

def Image.resume (_im : Image lines) (cap : Nat) (f : Region) (s : Stack (Value receiver err))
    (current : state) (peek : Peek state receiver) : Option (Checkpoint receiver err state) :=
  NativeRepeatReturn14.resume cap f s current peek

/-- Every source and scratch slot belongs to the bounded repetition frame. -/
def scratch : List Nat := [0,2,3,5,6,7,8,9,10,11,12,13,35]

structure Ready (cap : Nat) (f : Region) (s : Stack (Value receiver err)) (r : receiver)
    (result : AtomResult err) : Prop where
  fits : f.within cap
  slots : 89 ≤ f.slots
  self : s (f.base+1) = .initialized (.self r)
  result : s (f.base+4) = .initialized (.result result)
  flag : s (f.base+88) = .initialized (.flag false)
  vacant : ∀ j, ∀ (_mem : j ∈ scratch), (s (f.base+j)).value = none

abbrev Patch (α : Type) := List (Nat × Cell α)

def patch (f : Region) (s : Stack α) : Patch α → Stack α
  | [] => s
  | (k,v) :: rest => patch f (setCell s (f.base+k) v) rest

def tagged (f : Region) (s : Stack (Value receiver err)) (result : AtomResult err) :
    Stack (Value receiver err) :=
  patch f s [(4,.moved),(3,.initialized (.flow result)),(5,.moved)]

def readyToPeek (f : Region) (s : Stack (Value receiver err)) (x : Expr) :
    Stack (Value receiver err) :=
  patch f (tagged f s (.ok x))
    [(3,.moved),(7,.moved),(88,.initialized (.flag true)),(2,.initialized (.expr x)),(12,.moved)]

def looked (f : Region) (s : Stack (Value receiver err)) (x : Expr) (look : Look) :
    Stack (Value receiver err) :=
  patch f (readyToPeek f s x) [(11,.initialized (.look look)),(13,.moved)]

def projected (f : Region) (s : Stack (Value receiver err)) (x : Expr) (off : Nat) (c : Char) :
    Stack (Value receiver err) :=
  patch f (looked f s x (some (off,c))) [(9,.initialized (.word off)),(10,.initialized (.scalar c))]

def finish (f : Region) (s : Stack (Value receiver err)) (x : Expr) (k : Nat) :
    Stack (Value receiver err) :=
  patch f s [(2,.moved),(k,.moved),(0,.initialized (.result (.ok x))),(88,.initialized (.flag false))]

def reduced (f : Region) (s : Stack (Value receiver err)) (e : err) :
    Stack (Value receiver err) :=
  patch f (tagged f s (.error e))
    [(3,.moved),(6,.moved),(0,.initialized (.result (.error e))),(88,.initialized (.flag false))]

theorem Ready.locates {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {result : AtomResult err} (h : Ready cap f s r result) (j : Nat) (inside : j < 89) :
    f.locate cap j = some (f.base+j) :=
  NativeFrame14.locate_of_within h.fits (Nat.lt_of_lt_of_le inside h.slots)

theorem patch_outside (f : Region) (s : Stack α) (writes : Patch α) (q : Nat)
    (away : ∀ j, ∀ (_mem : j ∈ writes.map Prod.fst), q ≠ f.base+j) :
    patch f s writes q = s q := by
  induction writes generalizing s with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨j,v⟩ := head
    rw [patch, ih _ (fun k mem => away k (by simp [mem]))]
    simp [setCell,away j (by simp)]

private theorem replace_replace (s : Stack α) (q : Nat) (a b : Cell α) :
    setCell (setCell s q a) q b = setCell s q b := by
  funext j
  by_cases eq : j = q <;> simp [setCell,eq]

private theorem replace_swap (s : Stack α) (q j : Nat) (a b : Cell α) (diff : q ≠ j) :
    setCell (setCell s q a) j b = setCell (setCell s j b) q a := by
  funext k
  by_cases eq : k = q <;> by_cases eq' : k = j <;> simp_all [setCell]

@[local simp] private theorem initialized_value (v : α) : (Cell.initialized v).value = some v := rfl

private theorem branch_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {v : AtomResult err} (h : Ready cap f s r v) :
    branch cap f s = some (resultTag v,tagged f s v) := by
  have vacant3 := h.vacant 3 (by decide)
  have vacant5 := h.vacant 5 (by decide)
  simp [branch,transfer,inspect,fetch,init,tagged,patch,h.locates 3 (by decide),
    h.locates 4 (by decide),h.locates 5 (by decide), h.result,
    setCell, vacant3,vacant5,replace_replace]

private theorem beforePeek_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {x : Expr} (h : Ready cap f s r (.ok x)) :
    beforePeek cap f (tagged f s (.ok x)) = some (r,readyToPeek f s x) := by
  have vacant2 := h.vacant 2 (by decide)
  have vacant7 := h.vacant 7 (by decide)
  have vacant12 := h.vacant 12 (by decide)
  simp [beforePeek,transfer,inspect,flag,fetch,init,readyToPeek,tagged,patch,
    h.locates 1 (by decide),h.locates 2 (by decide), h.locates 3 (by decide),
    h.locates 7 (by decide),h.locates 12 (by decide),h.locates 88 (by decide),
    h.self,h.flag,setCell,vacant2,vacant7,vacant12,replace_replace]
  funext j
  by_cases same : j = f.base+7 <;> simp [same,setCell]

private theorem inspectLook_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {x : Expr} (h : Ready cap f s r (.ok x)) (look : Look) :
    inspectLook cap f (readyToPeek f s x) look =
      some ((if look.isSome then 1 else 0),looked f s x look) := by
  have vacant11 := h.vacant 11 (by decide)
  have vacant13 := h.vacant 13 (by decide)
  simp [inspectLook,inspect,fetch,init,looked,readyToPeek,tagged,patch,
    h.locates 11 (by decide),h.locates 13 (by decide),setCell,vacant11,vacant13,replace_replace]

private theorem someLook_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {x : Expr} (h : Ready cap f s r (.ok x)) (off : Nat) (c : Char) :
    someLook cap f (looked f s x (some (off,c))) = some (scalarTarget c,projected f s x off c) := by
  have vacant9 := h.vacant 9 (by decide)
  have vacant10 := h.vacant 10 (by decide)
  simp [someLook,inspect,fetch,init,copyable,projected,looked,readyToPeek,tagged,patch,
    h.locates 9 (by decide),h.locates 10 (by decide),h.locates 11 (by decide),
    setCell,vacant9,vacant10]

private theorem plain_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {x : Expr} (k : Nat) (zero : f.locate cap 0 = some f.base)
    (two : f.locate cap 2 = some (f.base+2)) (pc : f.locate cap 88 = some (f.base+88))
    (tmp : f.locate cap k = some (f.base+k)) (apart : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 88)
    (atom : s (f.base+2) = .initialized (.expr x)) (live : s (f.base+88) = .initialized (.flag true))
    (out : (s f.base).value = none) (openTmp : (s (f.base+k)).value = none) :
    plain cap f s k = some (finish f s x k) := by
  have k2 : k ≠ 2 := apart.2.1
  have k88 : k ≠ 88 := apart.2.2
  simp [plain,flag,transfer,fetch,init,clearDrop,finish,patch,copyable,zero,two,pc,tmp,
    setCell,atom,live,out,openTmp,apart.1,k2,k88,Ne.symm k88,replace_replace]
  funext j
  by_cases istmp : j = f.base+k <;> by_cases isflag : j = f.base+88 <;> simp [istmp,isflag,setCell]

private theorem early_exact {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {e : err} (h : Ready cap f s r (.error e)) :
    early cap f (tagged f s (.error e)) = some (reduced f s e) := by
  have vacant0 : (s f.base).value = none := by simpa using h.vacant 0 (by decide)
  have vacant6 := h.vacant 6 (by decide)
  simp [early,transfer,inspect,flag,fetch,init,reduced,tagged,patch,
    h.locates 0 (by decide),h.locates 3 (by decide),h.locates 6 (by decide),
    h.locates 88 (by decide),h.flag,setCell,vacant0,vacant6,replace_replace]

theorem residual {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {e : err} (h : Ready cap f s r (.error e)) (current : state) (peek : Peek state receiver) :
    resume cap f s current peek = some ⟨59,current,reduced f s e⟩ := by
  simp [resume,branch_exact h,resultTag,early_exact h]

/-- A successful peek leaves the atom live in slot 2 until the selected
arm consumes it. Both unquantified arms store the original Expr in slot 0. -/
def onLook (f : Region) (s : Stack (Value receiver err)) (x : Expr) (after : state) :
    Look → Checkpoint receiver err state
  | none => ⟨59,after,finish f (looked f s x none) x 8⟩
  | some (off,c) =>
    if scalarTarget c = 9 then ⟨59,after,finish f (projected f s x off c) x 35⟩
    else ⟨scalarTarget c,after,projected f s x off c⟩

theorem returned {cap : Nat} {f : Region} {s : Stack (Value receiver err)}
    {r : receiver} {x : Expr} (h : Ready cap f s r (.ok x)) (current after : state) (peek : Peek state receiver)
    (look : Look) (read : peek current r = some (after,look)) :
    resume cap f s current peek = some (onLook f s x after look) := by
  have zero : f.locate cap 0 = some f.base := by simpa using h.locates 0 (by decide)
  have two := h.locates 2 (by decide)
  have pc := h.locates 88 (by decide)
  have open0 : (s f.base).value = none := by simpa using h.vacant 0 (by decide)
  cases look with
  | none =>
    simp only [resume,branch_exact h,resultTag,beforePeek_exact h,read,inspectLook_exact h,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Bind.bind,onLook]
    have vacant8 := h.vacant 8 (by decide)
    have ran := plain_exact (s := looked f s x none) (x := x) 8 zero two pc (h.locates 8 (by decide))
      (by decide) (by simp [looked,readyToPeek,patch,setCell])
      (by simp [looked,readyToPeek,patch,setCell])
      (by simp [looked,readyToPeek,tagged,patch,setCell,open0])
      (by simp [looked,readyToPeek,tagged,patch,setCell,vacant8])
    simp [ran]
  | some pair =>
    obtain ⟨off,c⟩ := pair
    simp only [resume,branch_exact h,resultTag,beforePeek_exact h,read,inspectLook_exact h,
      Option.isSome_some, ↓reduceIte, Option.bind_some, Bind.bind,onLook,someLook_exact h]
    have vacant35 := h.vacant 35 (by decide)
    have ran := plain_exact (s := projected f s x off c) (x := x) 35 zero two pc (h.locates 35 (by decide))
      (by decide) (by simp [projected,looked,readyToPeek,patch,setCell])
      (by simp [projected,looked,readyToPeek,patch,setCell])
      (by simp [projected,looked,readyToPeek,tagged,patch,setCell,open0])
      (by simp [projected,looked,readyToPeek,tagged,patch,setCell,vacant35])
    split <;> simp [ran]


def lookTarget : Look → Nat
  | none => 9
  | some (_,c) => scalarTarget c

theorem scalarTarget_cases (c : Char) : scalarTarget c ∈ [9,10,11,12,13] := by
  unfold scalarTarget
  repeat' first | split | simp

theorem onLook_state (f : Region) (s : Stack (Value receiver err)) (x : Expr)
    (after : state) (look : Look) :
    (onLook f s x after look).state = after := by
  cases look with
  | none => rfl
  | some item =>
    obtain ⟨off,c⟩ := item
    simp only [onLook]
    split <;> rfl

theorem onLook_plain (f : Region) (s : Stack (Value receiver err)) (x : Expr)
    (after : state) (look : Look) (bare : lookTarget look = 9) :
    let o := onLook f s x after look
    o.block = 59 ∧ o.stack f.base = .initialized (.result (.ok x)) ∧
      o.stack (f.base+2) = .moved ∧ o.stack (f.base+3) = .moved ∧
      o.stack (f.base+4) = .moved ∧ o.stack (f.base+7) = .moved ∧
      o.stack (f.base+88) = .initialized (.flag false) := by
  cases look with
  | none => simp [onLook,finish,looked,readyToPeek,tagged,patch,setCell]
  | some item =>
    obtain ⟨off,c⟩ := item
    change scalarTarget c = 9 at bare
    simp [onLook,bare,finish,projected,looked,readyToPeek,tagged,patch,setCell]

theorem onLook_quantifier (f : Region) (s : Stack (Value receiver err)) (x : Expr)
    (after : state) (off : Nat) (c : Char) (quantifier : scalarTarget c ≠ 9) :
    let o := onLook f s x after (some (off,c))
    o.block = scalarTarget c ∧ o.stack f.base = s f.base ∧
      o.stack (f.base+2) = .initialized (.expr x) ∧ o.stack (f.base+3) = .moved ∧
      o.stack (f.base+4) = .moved ∧ o.stack (f.base+7) = .moved ∧
      o.stack (f.base+9) = .initialized (.word off) ∧
      o.stack (f.base+10) = .initialized (.scalar c) ∧
      o.stack (f.base+88) = .initialized (.flag true) := by
  simp [onLook,quantifier,projected,looked,readyToPeek,tagged,patch,setCell]

theorem reduced_cells (f : Region) (s : Stack (Value receiver err)) (e : err) :
    let t := reduced f s e
    t f.base = .initialized (.result (.error e)) ∧ t (f.base+2) = s (f.base+2) ∧
      t (f.base+3) = .moved ∧ t (f.base+4) = .moved ∧ t (f.base+6) = .moved ∧
      t (f.base+88) = .initialized (.flag false) := by
  simp [reduced,tagged,patch,setCell]

def changedLocals : List Nat := 4 :: 88 :: scratch

theorem onLook_frame (f : Region) (s : Stack (Value receiver err)) (x : Expr)
    (after : state) (look : Look) (q : Nat)
    (away : ∀ j, ∀ (_mem : j ∈ changedLocals), q ≠ f.base+j) :
    (onLook f s x after look).stack q = s q := by
  have unchanged (j : Nat) (mem : j ∈ changedLocals) : q ≠ f.base+j := away j mem
  have zero : q ≠ f.base := by simpa using unchanged 0 (by decide)
  cases look with
  | none =>
    simp [onLook,finish,looked,readyToPeek,tagged,patch,setCell,zero,
      unchanged 2 (by decide),unchanged 3 (by decide),unchanged 4 (by decide),
      unchanged 5 (by decide),unchanged 7 (by decide),unchanged 8 (by decide),
      unchanged 11 (by decide),unchanged 12 (by decide),unchanged 13 (by decide),
      unchanged 88 (by decide)]
  | some item =>
    obtain ⟨off,c⟩ := item
    simp only [onLook]
    split <;>
      simp [finish,projected,looked,readyToPeek,tagged,patch,setCell,zero,
        unchanged 2 (by decide),unchanged 3 (by decide),unchanged 4 (by decide),
        unchanged 5 (by decide),unchanged 7 (by decide),unchanged 9 (by decide),
        unchanged 10 (by decide),unchanged 11 (by decide),unchanged 12 (by decide),
        unchanged 13 (by decide),unchanged 35 (by decide),unchanged 88 (by decide)]

theorem reduced_frame (f : Region) (s : Stack (Value receiver err)) (e : err) (q : Nat)
    (away : ∀ j, ∀ (_mem : j ∈ changedLocals), q ≠ f.base+j) :
    reduced f s e q = s q := by
  have zero : q ≠ f.base := by simpa using away 0 (by decide)
  simp [reduced,tagged,patch,setCell,zero,away 3 (by decide),away 4 (by decide),
    away 5 (by decide),away 6 (by decide),away 88 (by decide)]

end RegexRel.SourceMatch.Trust.NativeRepeatReturn14
