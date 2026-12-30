import RegexRel.OneReader.ClassParserCode
import RegexRel.OneReader.CursorModel

/-! Checked first-party lookahead and span joining used by the class parser.
The only external services in either child body are the three standard
library slice operations and the two unsigned order operations. -/
namespace RegexRel.OneReader.ClassParser

open ClassParserCode
open ParserGroupCode
open RustParserStream
open LinkedBodies (ParserState)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def blank : Store := fun _ => .released

def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n,path⟩
def loc (n : Nat) : Loc := ⟨n,[]⟩

def span (lo hi : Nat) : Val := .node "Span" [.nat lo,.nat hi]
def expr (kind : Val) (lo hi : Nat) : Val := .node "Expr" [kind,span lo hi]
def ok (v : Val) : Val := .node "Ok" [v]
def err (v : Val) : Val := .node "Err" [v]
def opt : Option Val → Val
  | none => .node "None" []
  | some v => .node "Some" [v]

def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

def putRef (s : Store) (r : Val) (v : Val) : Option Store := do
  let .ref n path := r | none
  return s.set n (← put v (s n) path)

def lookaheadWorld : World := ⟨fun _ => 0,fun _ => none, fun name args s =>
  match name,args with
  | "<Vec<(usize, char)> as Deref>::deref",[v@(.ref ..)] => do
    let .node "slice" _ ← readRef s v | none
    return (v,s)
  | "core::slice::<impl [(usize, char)]>::get::<usize>",[v@(.ref r p),.nat n] => do
    let .node "slice" xs ← readRef s v | none
    return (opt (xs[n]?.map fun _ => .ref r (p ++ [n])),s)
  | "std::option::Option::<&(usize, char)>::copied",[.node "None" []] =>
    some (opt none,s)
  | "std::option::Option::<&(usize, char)>::copied",[.node "Some" [r]] => do
    return (opt (some (←readRef s r)),s)
  | _,_ => none⟩

def lookaheadCode : List Code :=
  [⟨[(loc 5,.ref ⟨1,[.deref,.field 1]⟩)],.call (loc 4) "<Vec<(usize, char)> as Deref>::deref" [arg 5] 1⟩,
   ⟨[(loc 7,.use (arg 1 [.deref,.field 2])),(loc 8,.wordOp "AddWithOverflow" 64 (arg 7) (arg 2))],.check false (arg 8 [.field 1]) 2⟩,
   ⟨[(loc 6,.use (arg 8 [.field 0]))], .call (loc 3) "core::slice::<impl [(usize, char)]>::get::<usize>" [arg 4,arg 6] 3⟩,
   ⟨[], .call (loc 0) "std::option::Option::<&(usize, char)>::copied" [arg 3] 4⟩,
   ⟨[], .ret⟩]

#guard decide (lookahead.lower = some lookaheadCode)

def lookaheadCheck (img : Array String) : Bool :=
  lookahead.check img && decide (lookahead.lower = some lookaheadCode)

def lookaheadFrame (p : ParserState) (n : Nat) : Store :=
  ((blank.set 10 p.encoded).set 1 (.ref 10 [])).set 2 (.nat n)

def runLookahead (img : Array String) (owner : Val) (n : Nat) : Option Val :=
  if !lookaheadCheck img then none else
    (run lookaheadWorld lookaheadCode 5 0 (((blank.set 10 owner).set 1 (.ref 10 [])).set 2 (.nat n))).map (· 0)

theorem add_exact (a b : Nat) (fits : a+b < 2^64) :
    wordBinary "AddWithOverflow" 64 a b = some (.node "" [.nat (a+b),.bool false]) := by
  change a+b < 18446744073709551616 at fits
  have ha : a < 18446744073709551616 := by omega
  have hb : b < 18446744073709551616 := by omega
  simp [wordBinary,ha,hb,Nat.not_le_of_gt fits,Nat.mod_eq_of_lt fits]

/-- Step one block without expanding the remaining execution. -/
theorem runStep {w : World} {g : List Code} {pc next fuel : Nat} {s t : Store} {c : Code}
    (at_ : g[pc]? = some c) (live : c.last ≠ .ret)
    (step : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  simp only [advance,Option.bind_eq_some_iff] at step
  obtain ⟨middle,body,tail⟩ := step
  simp [run,at_,body,live,tail]

theorem lookahead_exact {img : Array String} (checked : lookaheadCheck img = true)
    (p : ParserState) (n : Nat) (fits : p.pos+n < 2^64) :
    runLookahead img p.encoded n = some (opt p.chars[p.pos+n]?) := by
  unfold runLookahead
  rw [checked]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let s := lookaheadFrame p n
  change (run lookaheadWorld lookaheadCode 5 0 s).map (· 0) = _
  let t := (s.set 5 (.ref 10 [1])).set 4 (.ref 10 [1])
  have h0 : advance lookaheadWorld lookaheadCode[0] s = some (1,t) := by
    rfl
  rw [runStep (fuel := 4) (c := lookaheadCode[0]) rfl (by decide) h0]
  let u := (t.set 7 (.nat p.pos)).set 8 (.node "" [.nat (p.pos+n),.bool false])
  have h1 : advance lookaheadWorld lookaheadCode[1] t = some (2,u) := by
    simp [advance,lookaheadCode,loc,arg,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,Store.set,s,t,u,lookaheadFrame,LinkedBodies.ParserState.encoded,
      End.next,truth,add_exact _ _ fits]
  rw [runStep (fuel := 3) (c := lookaheadCode[1]) rfl (by decide) h1]
  let v := (u.set 6 (.nat (p.pos+n))).set 3 (opt (p.chars[p.pos+n]?.map fun _ => .ref 10 [1,p.pos+n]))
  have h2 : advance lookaheadWorld lookaheadCode[2] u = some (3,v) := by
    rfl
  rw [runStep (fuel := 2) (c := lookaheadCode[2]) rfl (by decide) h2]
  have h3 : advance lookaheadWorld lookaheadCode[3] v =
    some (4,v.set 0 (opt p.chars[p.pos+n]?)) := by
    cases found : p.chars[p.pos+n]? with
    | none =>
      simp [advance,lookaheadCode,loc,arg,lookaheadWorld,assignAll,Rhs.eval,Arg.eval,load,store,
        locate,walk,sub,put,Store.set,s,t,u,v,lookaheadFrame,LinkedBodies.ParserState.encoded,
        readRef,End.next,opt,found]
    | some entry =>
      simp [advance,lookaheadCode,loc,arg,lookaheadWorld,assignAll,Rhs.eval,Arg.eval,load,store,
        locate,walk,sub,put,Store.set,s,t,u,v,lookaheadFrame,LinkedBodies.ParserState.encoded,
        readRef,End.next,opt,found]
  rw [runStep (fuel := 1) (c := lookaheadCode[3]) rfl (by decide) h3]
  rfl

theorem peekN_exact {img : Array String} (checked : lookaheadCheck img = true)
    (input : String) (pos n : Nat) (cfg : Val) (fits : pos+n < 2^64) :
    runLookahead img (Cursor.parser input pos cfg).encoded n =
      some (Cursor.result (peekN input pos n)) := by
  rw [lookahead_exact checked (Cursor.parser input pos cfg) n fits]
  simp only [Cursor.parser, peekN, peek, List.getElem?_map]
  cases (charIndices input)[pos+n]? <;> rfl

def spanJoinWorld : World := ⟨fun _ => 0,fun _ => none,fun name args s =>
  match name,args with
  | "<usize as Ord>::min",[.nat a,.nat b] => some (.nat (min a b),s)
  | "<usize as Ord>::max",[.nat a,.nat b] => some (.nat (max a b),s)
  | _,_ => none⟩

def spanJoinCode : List Code :=
 [⟨[(loc 4,.use (arg 1 [.field 0])),(loc 5,.use (arg 2 [.field 0]))],
   .call (loc 3) "<usize as Ord>::min" [arg 4,arg 5] 1⟩,
  ⟨[(loc 7,.use (arg 1 [.field 1])),(loc 8,.use (arg 2 [.field 1]))],
   .call (loc 6) "<usize as Ord>::max" [arg 7,arg 8] 2⟩,
  ⟨[(loc 0,.make "Span" [arg 3,arg 6])],.ret⟩]

#guard decide (spanJoin.lower = some spanJoinCode)

def spanJoinCheck (img : Array String) : Bool :=
  spanJoin.check img && decide (spanJoin.lower = some spanJoinCode)

def runSpanJoin (img : Array String) (l r : Val) : Option Val := do
  if !spanJoinCheck img then none else
    let t ← run spanJoinWorld spanJoinCode 3 0 ((blank.set 1 l).set 2 r)
    return t 0

theorem spanJoin_exact {img : Array String} (checked : spanJoinCheck img = true)
    (a b c d : Nat) :
    runSpanJoin img (span a b) (span c d) = some (span (min a c) (max b d)) := by
  unfold runSpanJoin
  rw [checked]
  rfl

end RegexRel.OneReader.ClassParser
