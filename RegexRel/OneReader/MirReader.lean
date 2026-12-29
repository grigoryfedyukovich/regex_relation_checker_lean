/-! One reader for every MIR instruction in the 168 first-party bodies on the
certified routes. Core Lean only. `Assign.show` and `Term.show` print an
instruction back, so a driver can check that nothing was dropped. -/
namespace RegexRel.OneReader

/-! ### Syntax -/
inductive Proj where
  | deref | field (n : Nat) (ty : String) | variant (name : String)
  | index (local_ : Nat) | constIndex (text : String)
  deriving DecidableEq, Repr
structure Place where
  base : Nat
  path : List Proj
  deriving DecidableEq, Repr
inductive Operand where
  | copy (retag : Bool) (p : Place) | move (p : Place) | const (text : String) | item (name : String)
  deriving DecidableEq, Repr
inductive RefKind where
  | shared | mut_ | rawConst | rawMut
  deriving DecidableEq, Repr
/-- How the fields of a constructed value are written. -/
inductive Shape where
  | unit | paren | brace | array | tuple
  deriving DecidableEq, Repr
inductive Rvalue where
  | use (a : Operand) | ref (k : RefKind) (p : Place) | cast (a : Operand) (ty kind : String)
  | discriminant (p : Place) | op (name : String) (args : List Operand)
  | make (shape : Shape) (name : String) (fields : List (String × Operand))
  deriving DecidableEq, Repr
structure Assign where
  dest : Place
  value : Rvalue
  deriving DecidableEq, Repr
inductive Term where
  | goto (n : Nat) | ret | unreachable
  | switch (a : Operand) (arms : List (String × Nat))
  | check (expected : Bool) (a : Operand) (message : List Operand) (text : String) (next : Nat)
  | drop (p : Place) (next : Nat)
  | call (dest : Place) (callee : String) (args : List Operand) (next : Option Nat)
  deriving DecidableEq, Repr

/-! ### Reader -/
def digits : List Char → List Char × List Char := List.span Char.isDigit
def nat? (cs : List Char) : Option Nat := if cs = [] then none else (String.ofList cs).toNat?
def drop? (pre s : String) : Option String := if s.startsWith pre then some (s.drop pre.length).copy else none
def cut? (suf s : String) : Option String := if s.endsWith suf then some (s.dropEnd suf.length).copy else none

/-- Copy a string literal, including its closing quote. -/
def quoted : List Char → List Char → List Char × List Char
  | acc, '\\' :: c :: r => quoted (c :: '\\' :: acc) r
  | acc, '"' :: r => ('"' :: acc, r)
  | acc, c :: r => quoted (c :: acc) r
  | acc, [] => (acc, [])

theorem quoted_shorter : ∀ acc r, (quoted acc r).2.length ≤ r.length := by
  intro acc r
  fun_induction quoted acc r <;> simp_all <;> omega

/-- Text up to the bracket that closes the current level, outside literals. -/
def close (d : Nat) (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => have := quoted_shorter ('"' :: acc) r
                close d (quoted ('"' :: acc) r).1 (quoted ('"' :: acc) r).2
  | '\'' :: '\\' :: c :: '\'' :: r => close d ('\'' :: c :: '\\' :: '\'' :: acc) r
  | '\'' :: c :: '\'' :: r => close d ('\'' :: c :: '\'' :: acc) r
  | c :: r =>
    if c ∈ ['(','[','{'] then close (d+1) (c :: acc) r
    else if c ∈ [')',']','}'] then (if d = 0 then some (acc.reverse, r) else close (d-1) (c :: acc) r)
    else close d (c :: acc) r
  termination_by r => r.length
  decreasing_by all_goals simp_all <;> omega

/-- Split at top-level commas. Angle brackets nest except in `->`. -/
def pieces (d : Nat) (acc : List Char) : List Char → List String
  | [] => if acc = [] then [] else [String.ofList acc.reverse]
  | '"' :: r => have := quoted_shorter ('"' :: acc) r
                pieces d (quoted ('"' :: acc) r).1 (quoted ('"' :: acc) r).2
  | '\'' :: '\\' :: c :: '\'' :: r => pieces d ('\'' :: c :: '\\' :: '\'' :: acc) r
  | '\'' :: c :: '\'' :: r => pieces d ('\'' :: c :: '\'' :: acc) r
  | ',' :: ' ' :: r => if d = 0 then String.ofList acc.reverse :: pieces 0 [] r else pieces d (' ' :: ',' :: acc) r
  | c :: r =>
    if c ∈ ['(','[','{','<'] then pieces (d+1) (c :: acc) r
    else if c ∈ [')',']','}'] ∨ (c = '>' ∧ acc.head? ≠ some '-') then pieces (d-1) (c :: acc) r
    else pieces d (c :: acc) r
  termination_by r => r.length
  decreasing_by all_goals simp_all <;> omega

def suffix (p : Place) : List Char → Option (Place × List Char)
  | '[' :: '_' :: r => let (n,r) := digits r
    match r with | ']' :: r => do return (⟨p.base, p.path ++ [.index (← nat? n)]⟩, r) | _ => none
  | '[' :: r => do let (t,r) ← close 0 [] r; return (⟨p.base, p.path ++ [.constIndex (String.ofList t)]⟩, r)
  | r => some (p, r)

def place : Nat → List Char → Option (Place × List Char)
  | 0, _ => none
  | _ + 1, '_' :: r => let (n,r) := digits r; do suffix ⟨← nat? n, []⟩ r
  | fuel + 1, '(' :: '*' :: r => do
    let (p, ')' :: r) ← place fuel r | none
    suffix ⟨p.base, p.path ++ [.deref]⟩ r
  | fuel + 1, '(' :: r => do
    let (p,r) ← place fuel r
    match r with
    | '.' :: r => let (n, ':' :: ' ' :: r) := digits r | none
                  let (t,r) ← close 0 [] r
                  suffix ⟨p.base, p.path ++ [.field (← nat? n) (String.ofList t)]⟩ r
    | ' ' :: 'a' :: 's' :: ' ' :: r =>
                  let (v,r) ← close 0 [] r
                  suffix ⟨p.base, p.path ++ [.variant (String.ofList v)]⟩ r
    | _ => none
  | _, _ => none

def wholePlace (s : String) : Option Place := do
  let (p,[]) ← place 16 s.toList | none
  return p

/-- A place operand and whatever follows it. -/
def placeOperand (s : String) : Option (Operand × String) := do
  let go := fun (f : Place → Operand) (t : String) => do
    let (p,r) ← place 16 t.toList
    return (f p, String.ofList r)
  if let some t := drop? "no_retag copy " s then go (.copy false) t
  else if let some t := drop? "copy " s then go (.copy true) t
  else if let some t := drop? "move " s then go .move t
  else none

/-- `items` allows a bare function name, which MIR passes as an argument. -/
def operand (items : Bool) (s : String) : Option Operand :=
  match placeOperand s with
  | some (a,"") => some a
  | some _ => none
  | none => match drop? "const " s with
    | some t => some (.const t)
    | none => if items ∧ s ≠ "" ∧ s.toList.all (fun c => c.isAlphanum ∨ c ∈ ['_',':','<','>',' ']) then some (.item s) else none

def operands (items : Bool) (s : String) : Option (List Operand) := (pieces 0 [] s.toList).mapM (operand items)

/-- The name and the last parenthesis group. Tries every opening parenthesis,
from the left, until the rest is one closed group. -/
def lastGroup (pre : List Char) : List Char → Option (String × String)
  | '(' :: r => match close 0 [] r with
    | some (a,[]) => some (String.ofList pre.reverse, String.ofList a)
    | _ => lastGroup ('(' :: pre) r
  | c :: r => lastGroup (c :: pre) r
  | [] => none

def operators : List String := ["Eq","Ne","Lt","Le","Gt","Ge","Add","Sub","Mul","Div","Rem","BitAnd","BitOr","BitXor",
  "AddWithOverflow","SubWithOverflow","MulWithOverflow","Not","Neg","PtrMetadata","Offset","Cmp","Shl","Shr"]

def named (s : String) : Option (String × Operand) := do
  let f :: rest := s.splitOn ": " | none
  if rest = [] then none else return (f, ← operand false (": ".intercalate rest))


def rvalue (s : String) : Option Rvalue :=
  match placeOperand s with
  | some (a,"") => some (.use a)
  | some (a,r) => do
    let t ← drop? " as " r
    let (ty,kind) ← lastGroup [] t.toList
    return .cast a (← cut? " " ty) kind
  | none =>
    if let some t := drop? "const " s then
      match t.splitOn " as " with
      | [lit, suffix] =>
        if (lit.startsWith "'" && lit.endsWith "'") ||
            (!lit.isEmpty && lit.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')) then do
          let (ty, kind) ← lastGroup [] suffix.toList
          return .cast (.const lit) (← cut? " " ty) kind
        else some (.use (.const t))
      | _ => some (.use (.const t))
    else if let some p := drop? "&raw const " s then (wholePlace p).map (.ref .rawConst)
    else if let some p := drop? "&raw mut " s then (wholePlace p).map (.ref .rawMut)
    else if let some p := drop? "&mut " s then (wholePlace p).map (.ref .mut_)
    else if let some p := drop? "&" s then (wholePlace p).map (.ref .shared)
    else if let some p := (drop? "discriminant(" s).bind (cut? ")") then (wholePlace p).map .discriminant
    else if let some a := (drop? "[" s).bind (cut? "]") then (operands false a).map fun xs => .make .array "" (xs.map fun x => ("",x))
    else if let some t := cut? " }" s then do
      let (h :: r) := t.splitOn " { " | none
      if r = [] then none else return .make .brace h (← (pieces 0 [] (" { ".intercalate r).toList).mapM named)
    else if s.endsWith ")" then do
      let (name,a) ← lastGroup [] s.toList
      if name = "" then
        match a.toList.reverse with
        | ',' :: r => return .make .tuple "," [("", ← operand false (String.ofList r.reverse))]
        | _ => return .make .tuple "" ((← operands false a).map fun x => ("",x))
      else if name ∈ operators then return .op name (← operands false a)
      else return .make .paren name ((← operands false a).map fun x => ("",x))
    else if (s.toList.head?.map (·.isAlpha)).getD false then some (.make .unit s [])
    else none

def assign (s : String) : Option Assign := do
  let l :: r :: more := s.splitOn " = " | none
  return ⟨← wholePlace l, ← rvalue (← cut? ";" (" = ".intercalate (r :: more)))⟩

def label (s : String) : Option Nat := (drop? "bb" s).bind String.toNat?

def term (s : String) : Option Term := do
  if s = "return;" then return .ret
  if s = "unreachable;" then return .unreachable
  if let some t := drop? "goto -> " s then return .goto (← label (← cut? ";" t))
  if let some t := cut? " -> unwind unreachable;" s then
    let l :: r :: more := t.splitOn " = " | none
    let (name,a) ← lastGroup [] (" = ".intercalate (r :: more)).toList
    return .call (← wholePlace l) name (← operands true a) none
  let body ← cut? "];" s
  let l :: targets := body.splitOn " -> [" | none
  let targets := " -> [".intercalate targets
  if let some a := (drop? "switchInt(" l).bind (cut? ")") then
    return .switch (← operand false a) (← (targets.splitOn ", ").mapM fun x => do
      let [k,v] := x.splitOn ": " | none
      return (k, ← label v))
  if let some a := (drop? "assert(" l).bind (cut? ")") then
    let next ← label (← (drop? "success: " targets).bind (cut? ", unwind unreachable"))
    let c :: m :: rest := pieces 0 [] a.toList | none
    let (want,c) := match drop? "!" c with | some c => (false,c) | none => (true,c)
    return .check want (← operand false c) (← rest.mapM (operand false)) m next
  let next ← label (← (drop? "return: " targets).bind (cut? ", unwind unreachable"))
  if let some p := (drop? "drop(" l).bind (cut? ")") then return .drop (← wholePlace p) next
  let d :: r :: more := l.splitOn " = " | none
  let (name,a) ← lastGroup [] (" = ".intercalate (r :: more)).toList
  return .call (← wholePlace d) name (← operands true a) (some next)

/-! ### Printer -/
def Place.show (p : Place) : String := p.path.foldl (fun s q => match q with
  | .deref => s!"(*{s})" | .field n t => s!"({s}.{n}: {t})" | .variant v => s!"({s} as {v})"
  | .index i => s!"{s}[_{i}]" | .constIndex t => s!"{s}[{t}]") s!"_{p.base}"
def Operand.show : Operand → String
  | .copy r p => (if r then "copy " else "no_retag copy ") ++ p.show | .move p => "move " ++ p.show
  | .const t => "const " ++ t | .item n => n
def list (xs : List Operand) : String := ", ".intercalate (xs.map Operand.show)
def Rvalue.show : Rvalue → String
  | .use a => a.show
  | .ref k p => (match k with | .shared => "&" | .mut_ => "&mut " | .rawConst => "&raw const " | .rawMut => "&raw mut ") ++ p.show
  | .cast a t k => s!"{a.show} as {t} ({k})"
  | .discriminant p => s!"discriminant({p.show})"
  | .op n xs => s!"{n}({list xs})"
  | .make .unit n _ => n
  | .make .paren n xs => s!"{n}({list (xs.map (·.2))})"
  | .make .array _ xs => s!"[{list (xs.map (·.2))}]"
  | .make .tuple n xs => s!"({list (xs.map (·.2))}{n})"
  | .make .brace n xs => n ++ " { " ++ ", ".intercalate (xs.map fun (f,a) => s!"{f}: {a.show}") ++ " }"
def Assign.show (a : Assign) : String := s!"{a.dest.show} = {a.value.show};"
def Term.show : Term → String
  | .goto n => s!"goto -> bb{n};" | .ret => "return;" | .unreachable => "unreachable;"
  | .switch a arms => s!"switchInt({a.show}) -> [{", ".intercalate (arms.map fun (k,v) => s!"{k}: bb{v}")}];"
  | .check w a m t n => s!"assert({if w then "" else "!"}{a.show}, {", ".intercalate (t :: m.map Operand.show)}) -> [success: bb{n}, unwind unreachable];"
  | .drop p n => s!"drop({p.show}) -> [return: bb{n}, unwind unreachable];"
  | .call d c xs (some n) => s!"{d.show} = {c}({list xs}) -> [return: bb{n}, unwind unreachable];"
  | .call d c xs none => s!"{d.show} = {c}({list xs}) -> unwind unreachable;"

end RegexRel.OneReader
