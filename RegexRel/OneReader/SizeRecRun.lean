import RegexRel.OneReader.SizeRecCode
import RegexRel.SourceMatch.SizeCount

/-! All five bodies run through OneReader. Internal calls use decreasing
call fuel and restore the caller's locals. Array iteration maintains its
live cursor and passes a reference to the selected AST child. The byte
addresses of AST boxes are abstract aligned address tokens in this model. -/
namespace RegexRel.OneReader.SizeRec

open RustAstAdapter (Expr)
open SourceMatch.Size (Refusal)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

def depthLimit : Nat := SourceMatch.Size.maxAstDepth
def word : Nat := 2^64
def ok (n : Nat) : Val := .node "Ok" [.nat n]
def err (e : Refusal) : Val := .node "Err" [.node (match e with | .depthLimit => "DepthLimit" | .stateLimit => "StateLimit") []]
def outcome : Except Refusal Nat → Val
  | .ok n => ok n
  | .error e => err e

def optionWord : Option Nat → Val
  | none => .node "None" []
  | some n => .node "Some" [.nat n]
def checkedWord (n : Nat) : Val := optionWord (if n < word then some n else none)
def zstName := "ZeroSized: {closure@src/nfa.rs:377:27: 377:35}"
def tagNumber : String → Nat
  | "Ok" | "Continue" | "None" | "Empty" => 0
  | "Err" | "Break" | "Some" | "Literal" => 1
  | "CharSet" => 2
  | "Concat" => 3
  | "Alt" => 4
  | "Repeat" => 5
  | "AnchorStart" => 6
  | "AnchorEnd" => 7
  | _ => 1000

def constant : String → Option Val
  | "nfa::MAX_AST_DEPTH" => some (.nat depthLimit)
  | "<ast::Expr as std::mem::SizedTypeProperties>::ALIGN" => some (.nat 8)
  | "ZeroSized: {closure@src/nfa.rs:377:27: 377:35}" => some (.node "closure" [])
  | _ => none

def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

def branch : Val → Option Val
  | .node "Ok" [v] => some (.node "Continue" [v])
  | v@(.node "Err" [_]) => some (.node "Break" [v])
  | _ => none

def residual : Val → Option Val
  | v@(.node "Err" [_]) => some v
  | _ => none

def errOr : Val → Val → Option Val
  | .node "None" [], err => some (.node "Err" [err])
  | .node "Some" [v], _ => some (.node "Ok" [v])
  | _, _ => none

def withStore (s : Store) (o : Option Val) : Option (Val × Store) :=
  o.map (·,s)

def frame (s : Store) (args : List Val) : Store :=
  (args.zipIdx 1).foldl (fun t (v,i) => t.set i v) s

/-- Calling a compiled body extracts its return slot. All local frame writes
are discarded. The admitted internal sized AST calls are read-only. -/
def invoke (w : World) (code : List Code) (fuel : Nat) (args : List Val)
    (s : Store) : Option (Val × Store) :=
  (run w code fuel 0 (frame s args)).map fun result => (result 0,s)

def lib (inner : String → List Val → Store → Option (Val × Store)) :
    String → List Val → Store → Option (Val × Store)
  | "Vec::<Expr>::is_empty", [r], s => do
    let .node "slice" values ← readRef s r | none
    return (.bool values.isEmpty,s)
  | "<Vec<Expr> as Deref>::deref", [r], s => do
    let .node "slice" _ ← readRef s r | none
    return (r,s)
  | "<&[Expr] as IntoIterator>::into_iter", [r], s => do
    let .node "slice" _ ← readRef s r | none
    return (.node "Iter" [r,.nat 0],s)
  | "<std::slice::Iter<'_, Expr> as Iterator>::next", [r@(.ref root path)], s => do
    let .node "Iter" [.ref r2 p2,.nat j] ← readRef s r | none
    let .node "slice" values ← sub (s r2) p2 | none
    if j < values.length then
      let updated ← put (.node "Iter" [.ref r2 p2,.nat (j+1)]) (s root) path
      return (.node "Some" [.ref r2 (p2 ++ [j])], s.set root updated)
    else return (.node "None" [],s)
  | "<usize as Ord>::max", [.nat a,.nat b], s => some (.nat (max a b),s)
  | "core::num::<impl usize>::saturating_sub", [.nat a,.nat b], s => some (.nat (a-b),s)
  | "core::num::<impl usize>::checked_add", [.nat a,.nat b], s => some (checkedWord (a+b),s)
  | "core::num::<impl usize>::checked_mul", [.nat a,.nat b], s => some (checkedWord (a*b),s)
  | "<Result<usize, NfaBuildError> as Try>::branch", [v], s => withStore s (branch v)
  | "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual", [v], s =>
    withStore s (residual v)
  | "std::option::Option::<usize>::ok_or::<NfaBuildError>", [o,e], s => withStore s (errOr o e)
  | "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>", [o,c],s =>
    match o with
    | .node "None" [] => some (o,s)
    | .node "Some" [value] => inner "count_states::{closure#0}" [c,value] s
    | _ => none
  | "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>", [o,c],s =>
    match o with
    | .node "None" [] => some (o,s)
    | .node "Some" [value] => inner "count_states::{closure#1}" [c,value] s
    | _ => none
  | n,args,s => inner n args s

/-- Calls within the size family dispatch to their full lowered body. A
nested call has a fresh budget for its blocks and strictly less call fuel.
The loop budget for sum_states follows the length of the supplied slice. -/
def world : Nat → World
  | 0 => ⟨tagNumber,constant,lib (fun _ _ _ => none)⟩
  | fuel + 1 => ⟨tagNumber,constant,lib fun name args s =>
      let w := world fuel
      match name,args with
      | "count_states",[r@(.ref _ _),.nat cap,.nat d] => invoke w countCode 49 [r,.nat cap,.nat d] s
      | "sum_states",[.nat own,r@(.ref _ _),.nat cap,.nat d] => do
        let .node "slice" values ← readRef s r | none
        invoke w sumCode (19*(values.length+1)) [.nat own,r,.nat cap,.nat d] s
      | "count_states::{closure#0}",[c,.nat n] => invoke w addJointsCode 2 [c,.nat n] s
      | "count_states::{closure#1}",[c,.nat n] => invoke w addPairCode 2 [c,.nat n] s
      | _,_ => none⟩

/- The single tree owner contains the boxed payloads and the vector children
at the paths selected by the captured MIR. Box address tokens are aligned and
nonzero. Their values carry no assertion about the native machine address. -/
mutual
  def encode (owner : Nat) (path : List Nat) : Expr → Val
    | .empty _ => .node "Expr" [.node "Empty" []]
    | .literal _ _ => .node "Expr" [.node "Literal" []]
    | .charSet _ _ => .node "Expr" [.node "CharSet" []]
    | .anchorStart _ => .node "Expr" [.node "AnchorStart" []]
    | .anchorEnd _ => .node "Expr" [.node "AnchorEnd" []]
    | .concat parts _ => .node "Expr" [.node "Concat" [.node "slice" (encodeList owner (path++[0,0]) 0 parts)]]
    | .alt parts _ => .node "Expr" [.node "Alt" [.node "slice" (encodeList owner (path++[0,0]) 0 parts)]]
    | .repeat body lo hi _ =>
      .node "Expr" [
        .node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 owner (path++[1])],.nat lo,optionWord hi],
        encode owner (path++[1]) body]
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)
  def encodeList (owner : Nat) (path : List Nat) (start : Nat) : List Expr → List Val
    | [] => []
    | child::rest => encode owner (path++[start]) child :: encodeList owner path (start+1) rest
  termination_by es => sizeOf es
  decreasing_by all_goals (simp_wf <;> omega)
end

def initial (e : Expr) : Store := Store.set (fun _ => .released) 100 (encode 100 [] e)

def count (e : Expr) (cap depth fuel : Nat) : Option Val :=
  (invoke (world fuel) countCode 49 [.ref 100 [],.nat cap,.nat depth] (initial e)).map Prod.fst

def requiredRun (e : Expr) (cap fuel : Nat) : Option Val :=
  (invoke (world fuel) requiredCode 2 [.ref 100 [],.nat cap] (initial e)).map Prod.fst

def execute (img : Array String) (e : Expr) (cap fuel : Nat) : Option Val :=
  if check img && cap < word then requiredRun e cap fuel else none

end RegexRel.OneReader.SizeRec
