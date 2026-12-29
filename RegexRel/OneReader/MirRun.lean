import RegexRel.OneReader.MirReader
/-! One interpreter for what `MirReader` reads. Memory is a table of values
addressed by store paths. Box checks also observe the address word supplied
by the Box callee contract. They have no allocator or machine-memory model.
External operations and first-party callees are a parameter. -/
namespace RegexRel.OneReader

inductive Val where
  | nat (n : Nat) | bool (b : Bool) | str (s : String)
  | int (n : Int) | char (c : Char)
  | node (tag : String) (fields : List Val)
  | ref (root : Nat) (path : List Nat)
  | dynRef (trait : String) (root : Nat) (path : List Nat)
  | boxPointer (ty : String) (address root : Nat) (path : List Nat)
  | rawPointer (alignment address root : Nat) (path : List Nat)
  | erasedPointer (address : Nat)
  | released
  deriving Repr, Inhabited, BEq
abbrev Store := Nat → Val
def Store.set (s : Store) (r : Nat) (v : Val) : Store := fun x => if x = r then v else s x

/-! ### Core code: the reader's output with names shortened and types dropped -/
inductive Step where
  | deref | field (n : Nat) | variant (tag : String) | index (local_ : Nat)
  deriving DecidableEq, Repr
structure Loc where
  base : Nat
  path : List Step
  deriving DecidableEq, Repr
inductive Arg where
  | at (p : Loc) | nat (n : Nat) | bool (b : Bool) | str (s : String) | unit | named (c : String)
  | int (n : Int) | char (c : Char) | alignment (ty : String) | size (ty : String)
  deriving DecidableEq, Repr
inductive Cast where
  | integer (width : Nat) (signed : Bool)
  | unsize (trait : String) | boxDeref (ty : String) | erasePointer | pointerAddress
  deriving DecidableEq, Repr
inductive Rhs where
  | use (a : Arg) | ref (p : Loc) | disc (p : Loc) | op (name : String) (args : List Arg)
  | wordOp (name : String) (width : Nat) (left right : Arg)
  | cast (kind : Cast) (arg : Arg)
  | make (tag : String) (args : List Arg)
  deriving DecidableEq, Repr
inductive End where
  | goto (n : Nat) | ret | stop
  | drop (dest : Loc) (next : Nat)
  | switch (a : Arg) (arms : List (Nat × Nat)) (other : Option Nat)
  | check (want : Bool) (a : Arg) (next : Nat)
  | call (dest : Loc) (callee : String) (args : List Arg) (next : Nat)
  deriving DecidableEq, Repr
structure Code where
  body : List (Loc × Rhs)
  last : End
  deriving DecidableEq, Repr

def tag (s : String) : String :=
  let base := if s.endsWith ">" then (s.splitOn "::<").headD s else s
  (base.splitOn "::").getLast?.getD base
def Place.core (p : Place) : Option Loc := do
  return ⟨p.base, ← p.path.mapM fun q => match q with
    | .deref => some .deref | .field n _ => some (.field n) | .variant v => some (.variant v)
    | .index i => some (.index i) | .constIndex _ => none⟩

def intType : String → Option (Nat × Bool)
  | "u8" => some (8, false) | "i8" => some (8, true)
  | "u16" => some (16, false) | "i16" => some (16, true)
  | "u32" => some (32, false) | "i32" => some (32, true)
  | "u64" | "usize" => some (64, false) | "i64" | "isize" => some (64, true)
  | "u128" => some (128, false) | "i128" => some (128, true)
  | _ => none

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexValue (digits : List Char) : Option Nat :=
  digits.foldlM (fun n c => (hexDigit c).map (n * 16 + ·)) 0

def rustChar (s : String) : Option Char := do
  let literal ← (drop? "'" s).bind (cut? "'")
  match literal.toList with
  | ['\\', '0'] => some '\x00'
  | ['\\', 'n'] => some '\n'
  | ['\\', 'r'] => some '\r'
  | ['\\', 't'] => some '\t'
  | ['\\', c] => Option.guard (fun c => c == '\\' || c == '\'' || c == '"') c
  | ['\\', 'x', a, b] => do
    let n ← hexValue [a, b]
    if n < 128 then some (Char.ofNat n) else none
  | '\\' :: 'u' :: '{' :: rest => do
    let '}' :: digits := rest.reverse | none
    if digits.isEmpty || digits.length > 6 then none else
      let n ← hexValue digits.reverse
      if n ≤ 0x10ffff && (n < 0xd800 || 0xdfff < n) then some (Char.ofNat n) else none
  | [c] => Option.guard (fun c => c != '\\' && c != '\'' && c != '\n' && c != '\r' && c != '\t') c
  | _ => none

def layoutName (ty property : String) : String :=
  "<" ++ ty ++ " as std::mem::SizedTypeProperties>::" ++ property

def integerConstant (n ty : String) : Option Arg := do
  let (width, signed) ← intType ty
  if signed then
    let n ← n.toInt?
    let limit : Int := 2 ^ (width - 1)
    if -limit ≤ n && n < limit then some (.int n) else none
  else
    let n ← n.toNat?
    if n < 2 ^ width then some (.nat n) else none

def constant (t : String) : Arg :=
  if t = "true" then .bool true else if t = "false" then .bool false else if t = "()" then .unit else
  if let some c := rustChar t then .char c else
  if let some ty := (drop? "<" t).bind (cut? " as std::mem::SizedTypeProperties>::ALIGN") then .alignment ty else
  if let some ty := (drop? "<" t).bind (cut? " as std::mem::SizedTypeProperties>::SIZE") then .size ty else
  match cut? "\"" t, t.splitOn "_" with
  | some r, _ => .str ((drop? "\"" r).getD r)
  | _, [n,ty] => (integerConstant n ty).getD (.named t)
  | _, _ => .named t
def Operand.core : Operand → Option Arg
  | .copy _ p | .move p => p.core.map .at
  | .const t =>
    if t.startsWith "'" then (rustChar t).map .char else
    match t.splitOn "_" with
    | [n, ty] => if (intType ty).isSome then integerConstant n ty else some (constant t)
    | _ => some (constant t)
  | .item n => some (.named n)

def Cast.core (ty kind : String) : Option Cast :=
  match kind with
  | "IntToInt" => (intType ty).map fun (width, signed) => .integer width signed
  | "PointerCoercion(Unsize, Implicit)" =>
    if ty == "&dyn regexrel::RelationBackend" || ty == "&dyn analysis::RelationBackend" then
      (drop? "&dyn " ty).map .unsize else none
  | "BoxDerefTransmute" => (drop? "*const " ty).map .boxDeref
  | "PtrToPtr" => if ty == "*const ()" then some .erasePointer else none
  | "Transmute" => if ty == "usize" then some .pointerAddress else none
  | _ => none

/-- Bare locals get their type from the MIR declarations when available.
MIR also prints field and scalar literal types inline. -/
def Operand.typeHint (locals : Nat → Option String) : Operand → Option String
  | .const t => match constant t with
    | .alignment _ | .size _ => some "usize"
    | .nat _ | .int _ => (t.splitOn "_").getLast?
    | .char _ => some "char"
    | .bool _ => some "bool"
    | _ => none
  | .copy _ p | .move p => match p.path.getLast? with
    | none => locals p.base
    | some (.field _ ty) => some ty
    | _ => none
  | .item _ => none

def unsignedWidth (ty : String) : Option Nat := do
  let (width, false) ← intType ty | none
  return width

def opCore (locals : Nat → Option String) (name : String) (args : List Operand) : Option Rhs := do
  let lowered ← args.mapM Operand.core
  match args, lowered with
  | [a, b], [left, right] =>
    if name ∈ ["AddWithOverflow", "SubWithOverflow", "Sub"] then do
      let hints := [a, b].filterMap (Operand.typeHint locals)
      let width :: rest ← hints.mapM unsignedWidth | none
      if rest.all (· == width) then some (.wordOp name width left right) else none
    else if name ∈ ["Eq", "Ne", "Lt", "Le", "Gt", "Ge", "BitAnd"] then
      some (.op name lowered)
    else none
  | [_], [_] => if name ∈ ["Not", "PtrMetadata"] then some (.op name lowered) else none
  | _, _ => none

def Rvalue.coreTyped (locals : Nat → Option String) : Rvalue → Option Rhs
  | .use a => a.core.map .use | .ref .shared p | .ref .mut_ p => p.core.map .ref
  | .ref .rawConst _ | .ref .rawMut _ => none
  | .discriminant p => p.core.map .disc
  | .op n xs => opCore locals n xs
  | .make .array _ xs => do return .make "[]" (← xs.mapM (·.2.core))
  | .make _ n xs => do return .make (tag n) (← xs.mapM (·.2.core))
  | .cast a ty kind => do return .cast (← Cast.core ty kind) (← a.core)

def Rvalue.core : Rvalue → Option Rhs := Rvalue.coreTyped (fun _ => none)
def Term.core : Term → Option End
  | .goto n => some (.goto n) | .ret => some .ret | .unreachable => some .stop
  | .drop p n => do return .drop (← p.core) n
  | .switch a arms => do
    let ("otherwise", fallback) :: rev ← pure arms.reverse | none
    let pairs ← rev.reverse.mapM fun (key, dst) => do
      let n ← key.toNat?
      guard (toString n == key)
      return (n, dst)
    guard ((pairs.map Prod.fst).eraseDups.length == pairs.length)
    return .switch (← a.core) pairs (some fallback)
  | .check w a _ _ n => do return .check w (← a.core) n
  | .call d c xs (some n) => do return .call (← d.core) c (← xs.mapM (·.core)) n
  | .call _ _ _ none => some .stop
/-- One block of text, with optional type declarations for bare locals. -/
def blockTyped (locals : Nat → Option String) (b : List String × String) : Option Code := do
  let assignments ← b.1.mapM fun s => do
    let a ← assign s
    return (← a.dest.core, ← a.value.coreTyped locals)
  return ⟨assignments, ← (← term b.2).core⟩

def block (b : List String × String) : Option Code := blockTyped (fun _ => none) b

/-- Lower using the MIR local declarations to resolve machine-word widths
where the instruction text does not carry an inline type. -/
def compileTyped (locals : Nat → Option String) (text : List (List String × String)) : Option (List Code) :=
  text.mapM (blockTyped locals)

def compile (text : List (List String × String)) : Option (List Code) :=
  compileTyped (fun _ => none) text

/-! ### Execution -/
def sub : Val → List Nat → Option Val
  | v, [] => some v
  | .node _ fs, i :: p => (fs[i]?).bind (sub · p)
  | _, _ :: _ => none
def put (w : Val) : Val → List Nat → Option Val
  | _, [] => some w
  | .node t fs, i :: p => do return .node t (fs.set i (← put w (← fs[i]?) p))
  | _, _ :: _ => none

/-- Contracts of the world outside the body. Slice callees supply paths to
sequence nodes tagged `"slice"`. Box callees supply a `boxPointer` in field 0,
with the exact MIR pointee type, address word and live store path. The layout
constants use their full MIR names. The caller provides the Rust layout and
address correspondence. A deferred trait call receives `dynRef`; its
contract uses the trait name and concrete receiver at that path to dispatch. -/
structure World where
  tagNumber : String → Nat
  const : String → Option Val
  call : String → List Val → Store → Option (Val × Store)

def layoutAlignment (w : World) (ty : String) : Option Nat := do
  let .nat n ← w.const (layoutName ty "ALIGN") | none
  if 0 < n && n < 2 ^ 64 && Nat.land n (n - 1) == 0 then some n else none

def layoutSize (w : World) (ty : String) : Option Nat := do
  let .nat n ← w.const (layoutName ty "SIZE") | none
  if n < 2 ^ 64 then some n else none

/-- Resolve a concrete receiver for a contract, including its trait metadata
for a dynamic receiver. -/
def receiver (s : Store) : Val → Option (Option String × Val)
  | .ref r p => (sub (s r) p).map (none, ·)
  | .dynRef trait r p => (sub (s r) p).map (some trait, ·)
  | _ => none

def walk (s : Store) : Nat × List Nat → Step → Option (Nat × List Nat)
  | (r,q), .field n => some (r, q ++ [n])
  | (r,q), .deref => match sub (s r) q with
    | some (.ref r q) => some (r,q)
    | some (.rawPointer alignment address r q) =>
      if alignment > 0 && address > 0 && address % alignment == 0 &&
          (sub (s r) q).isSome then some (r,q) else none
    | _ => none
  | (r,q), .variant v => match sub (s r) q with | some (.node t _) => if t = v then some (r,q) else none | _ => none
  | (r,q), .index local_ => do
    let .nat index := s local_ | none
    let .node kind fields ← sub (s r) q | none
    if (kind == "[]" || kind == "slice") && index < fields.length then
      some (r, q ++ [index]) else none
def locate (s : Store) (p : Loc) : Option (Nat × List Nat) := p.path.foldlM (walk s) (p.base,[])
def load (s : Store) (p : Loc) : Option Val := (locate s p).bind fun (r,q) => sub (s r) q
def store (s : Store) (p : Loc) (v : Val) : Option Store := (locate s p).bind fun (r,q) => (put v (s r) q).map (s.set r)
def Arg.eval (w : World) (s : Store) : Arg → Option Val
  | .at p => load s p | .nat n => some (.nat n) | .bool b => some (.bool b) | .str t => some (.str t)
  | .unit => some (.node "()" []) | .named c => w.const c
  | .int n => some (.int n) | .char c => some (.char c)
  | .alignment ty => (layoutAlignment w ty).map .nat | .size ty => (layoutSize w ty).map .nat

def Cast.eval (w : World) (s : Store) (kind : Cast) (val : Val) : Option Val := do
  match kind, val with
  | .integer width signed, val =>
    if width ∉ [8, 16, 32, 64, 128] then none else
      let n ← match val with
        | .nat n => some (Int.ofNat n)
        | .int n => some n
        | .char c => some (Int.ofNat c.toNat)
        | .bool b => some (Int.ofNat b.toNat)
        | _ => none
      let bound : Int := 2 ^ width
      let result := n % bound
      if signed then some (.int (if result < bound / 2 then result else result - bound))
      else some (.nat result.toNat)
  | .unsize trait, .ref root path => do
    let .node _ _ ← sub (s root) path | none
    return .dynRef trait root path
  | .boxDeref ty, .boxPointer sourceTy address root path =>
    if ty == sourceTy && address < 2 ^ 64 && (sub (s root) path).isSome then
      return .rawPointer (← layoutAlignment w ty) address root path
    else none
  | .erasePointer, .rawPointer _ address _ _ => some (.erasedPointer address)
  | .pointerAddress, .erasedPointer address =>
    if address < 2 ^ 64 then some (.nat address) else none
  | _, _ => none

def truth : Val → Option Nat | .nat n => some n | .bool b => some b.toNat | _ => none

def wordBinary (name : String) (width a b : Nat) : Option Val :=
  let bound := 2 ^ width
  if width ∈ [8, 16, 32, 64, 128] && a < bound && b < bound then
    match name with
    | "Sub" => some (.nat ((a + bound - b) % bound))
    | "AddWithOverflow" => some (.node "" [.nat ((a + b) % bound), .bool (decide (bound ≤ a + b))])
    | "SubWithOverflow" => some (.node "" [.nat ((a + bound - b) % bound), .bool (decide (a < b))])
    | _ => none
  else none

def binary (name : String) (a b : Nat) : Option Val := match name with
  | "Eq" => some (.bool (a == b)) | "Ne" => some (.bool (a != b)) | "Lt" => some (.bool (decide (a < b)))
  | "Le" => some (.bool (decide (a ≤ b))) | "Gt" => some (.bool (decide (b < a))) | "Ge" => some (.bool (decide (b ≤ a)))
  | "BitAnd" => some (.nat (Nat.land a b))
  | _ => wordBinary name 64 a b

def compareInt (name : String) (a b : Int) : Option Val := match name with
  | "Eq" => some (.bool (a == b)) | "Ne" => some (.bool (a != b)) | "Lt" => some (.bool (decide (a < b)))
  | "Le" => some (.bool (decide (a ≤ b))) | "Gt" => some (.bool (decide (b < a))) | "Ge" => some (.bool (decide (b ≤ a)))
  | _ => none

def compareUnsigned (name : String) (a b : Nat) : Option Val :=
  if name ∈ ["Eq", "Ne", "Lt", "Le", "Gt", "Ge"] then binary name a b else none

def binaryValue (name : String) : Val → Val → Option Val
  | .nat a, .nat b => binary name a b
  | .bool a, .bool b =>
    if name == "BitAnd" then some (.bool (a && b)) else compareUnsigned name a.toNat b.toNat
  | .char a, .char b => compareUnsigned name a.toNat b.toNat
  | .int a, .int b => compareInt name a b
  | _, _ => none

def unaryValue (s : Store) (name : String) : Val → Option Val
  | .bool b => if name == "Not" then some (.bool !b) else none
  | .ref r p => if name == "PtrMetadata" then do
      let .node "slice" elems ← sub (s r) p | none
      return .nat elems.length
    else none
  | _ => none

def Rhs.eval (w : World) (s : Store) : Rhs → Option Val
  | .use a => a.eval w s
  | .ref p => (locate s p).map fun (r,q) => .ref r q
  | .disc p => match load s p with | some (.node t _) => some (.nat (w.tagNumber t)) | _ => none
  | .cast kind a => (a.eval w s).bind (kind.eval w s)
  | .wordOp n width a b => do
    let .nat left ← a.eval w s | none
    let .nat right ← b.eval w s | none
    wordBinary n width left right
  | .op n [a,b] => do binaryValue n (← a.eval w s) (← b.eval w s)
  | .op n [a] => (a.eval w s).bind (unaryValue s n)
  | .op _ _ => none
  | .make t xs => do return .node t (← xs.mapM (·.eval w s))
def assignAll (w : World) (s : Store) (b : List (Loc × Rhs)) : Option Store :=
  b.foldlM (fun s (p,r) => (r.eval w s).bind (store s p)) s
/-- A destructor sees the resolved place and its pre-drop value.
It can release a guard or record freed ownership. The marker is overwritten
by a later assignment. Ordinary read liveness is a separate E4-V obligation. -/
def dropArgs (s : Store) (d : Loc) : Option (List Val) := do
  let (r,q) ← locate s d
  return [.ref r q, ← sub (s r) q]

def finishDrop (s : Store) (d : Loc) (n : Nat) : Val × Store → Option (Nat × Store)
  | (.node "()" [],t) => do
    let (r,q) ← locate s d
    return (n, t.set r (← put .released (t r) q))
  | _ => none

def End.next (w : World) (s : Store) : End → Option (Nat × Store)
  | .goto n => some (n,s) | .ret | .stop => none
  | .switch a arms other => do
    let n ← (a.eval w s).bind truth
    match arms.find? (·.1 == n) with | some x => some (x.2,s) | none => other.map (·,s)
  | .check want a n => do if (← (a.eval w s).bind truth) = want.toNat then some (n,s) else none
  | .drop d n => do
    let args ← dropArgs s d
    (w.call "@drop" args s).bind (finishDrop s d n)
  | .call d c xs n => do
    let (v,s) ← w.call c (← xs.mapM (·.eval w s)) s
    return (n, ← store s d v)
/-- Runs to `return`. `none` is a panic, a stuck step or too little fuel. -/
def run (w : World) (g : List Code) : Nat → Nat → Store → Option Store
  | 0, _, _ => none
  | fuel + 1, pc, s => do
    let c ← g[pc]?
    let s ← assignAll w s c.body
    if c.last = .ret then some s else
    let (pc,s) ← c.last.next w s
    run w g fuel pc s

/-- From `pc` with store `s`, the body returns in a store that satisfies `P`. -/
def Returns (w : World) (g : List Code) (pc : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ n t, P t ∧ ∀ k, run w g (n + k) pc s = some t
def advance (w : World) (c : Code) (s : Store) : Option (Nat × Store) := (assignAll w s c.body).bind (c.last.next w)

theorem Returns.done {w g pc s t P} {c : Code} (at_ : g[pc]? = some c) (last : c.last = .ret)
    (body : assignAll w s c.body = some t) (post : P t) : Returns w g pc s P :=
  ⟨1,t,post,fun k => by simp [Nat.add_comm 1 k,run,at_,last,body]⟩
theorem Returns.back {w g pc s next t P} {c : Code} (at_ : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) (rest : Returns w g next t P) : Returns w g pc s P := by
  obtain ⟨n,u,post,rest⟩ := rest
  refine ⟨n+1,u,post,fun k => ?_⟩
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,moved⟩ := moved
  rw [show n + 1 + k = (n + k) + 1 by omega]
  simp [run,at_,live,body,moved,rest k]

/-- Execute one block. The arguments are the callee contracts and known facts. -/
macro "block" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,dropArgs,finishDrop,truth,
      binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))
/-- Execute blocks until `return`. Loop-free bodies need nothing else. -/
macro "execute" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (repeat block [$h,*]) <;>
  (refine Returns.done rfl rfl (by simp [assignAll] <;> rfl) ?_))
end RegexRel.OneReader
