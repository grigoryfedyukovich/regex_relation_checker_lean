module

public import RegexRel.SourceMatch.Trust.MirExprVector14

/-! Actual logical vector finalization of parse_concat/parse_alt. The
last and length operands are returned by scoped shared calls on one
live vector. Singleton pop supplies the returned Expr; multiple-child
construction consumes the actual vector. The decoded branch and span
projection from ParserSequence13 determine the selected constructor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirExprFinalize14

open RustAstAdapter (Expr)
open MirExprVector14
open ParserSequence13 (Code Project)

def finishConcat (c : Code) (owner start : Nat) (xs : List Expr) : Option Expr := do
  let v ← create owner xs
  let (afterLast,tail) ← last v
  let stop := (tail.map c.concatProjection.run).getD start
  let (afterLen,count) ← len afterLast
  match c.concatCount.target count with
  | 24 => return .empty ⟨start,start⟩
  | 23 =>
    let (_,item) ← pop afterLen
    item
  | 22 =>
    let (_,parts) ← takeAll afterLen
    return .concat parts (c.concatOrder.run start stop)
  | _ => none

def finishAlt (c : Code) (owner start : Nat) (first : Expr) (later : List Expr) : Option Expr := do
  let v ← create owner (first::later)
  let (afterLast,tail) ← last v
  let stop := (tail.map c.altProjection.run).getD start
  let (afterLen,count) ← len afterLast
  match c.altCount.branch.run count c.altCount.value with
  | 29 =>
    let (_,item) ← pop afterLen
    item
  | 32 =>
    let (_,parts) ← takeAll afterLen
    return .alt parts (c.altOrder.run start stop)
  | _ => none

theorem concat_transfer (c : Code) (owner start : Nat) (xs : List Expr) :
    finishConcat c owner start xs = ParserSequence13.finishConcat c start xs := by
  let v := initialized owner xs
  have free : v.loans = [] := initialized_free owner xs
  have contents : v.contents = some xs.reverse := initialized_contents owner xs
  have step1 := last_published v xs free contents
  have step2 := len_published (inspected v) xs free contents
  have step3 := pop_published (inspected (inspected v)) xs free contents
  have step4 := move_exact (inspected (inspected v)) xs free contents
  unfold finishConcat ParserSequence13.finishConcat ParserSequence13.endByte
  rw [create_exact]
  simp only [Bind.bind,Option.bind_some]
  change (do
    let (afterLast,tail) ← last v
    let stop := (tail.map c.concatProjection.run).getD start
    let (afterLen,count) ← len afterLast
    match c.concatCount.target count with
    | 24 => return .empty ⟨start,start⟩
    | 23 => let (_,item) ← pop afterLen; item
    | 22 => let (_,parts) ← takeAll afterLen; return .concat parts (c.concatOrder.run start stop)
    | _ => none : Option Expr) = _
  rw [step1]
  simp only [Bind.bind,Option.bind_some]
  rw [step2]
  simp only [Bind.bind,Option.bind_some]
  split <;> simp_all [step3,step4]

theorem alt_transfer (c : Code) (owner start : Nat) (first : Expr) (later : List Expr) :
    finishAlt c owner start first later = ParserSequence13.finishAlt c start first later := by
  let xs := first::later
  let v := initialized owner xs
  have free : v.loans = [] := initialized_free owner xs
  have contents : v.contents = some xs.reverse := initialized_contents owner xs
  have step1 := last_published v xs free contents
  have step2 := len_published (inspected v) xs free contents
  have step3 := pop_published (inspected (inspected v)) xs free contents
  have step4 := move_exact (inspected (inspected v)) xs free contents
  unfold finishAlt ParserSequence13.finishAlt ParserSequence13.endByte
  rw [create_exact]
  simp only [Bind.bind,Option.bind_some]
  change (do
    let (afterLast,tail) ← last v
    let stop := (tail.map c.altProjection.run).getD start
    let (afterLen,count) ← len afterLast
    match c.altCount.branch.run count c.altCount.value with
    | 29 => let (_,item) ← pop afterLen; item
    | 32 => let (_,parts) ← takeAll afterLen; return .alt parts (c.altOrder.run start stop)
    | _ => none : Option Expr) = _
  rw [step1]
  simp only [Bind.bind,Option.bind_some]
  rw [step2]
  simp only [Bind.bind,Option.bind_some]
  split <;> simp_all [xs,step3,step4]

end RegexRel.SourceMatch.Trust.MirExprFinalize14
