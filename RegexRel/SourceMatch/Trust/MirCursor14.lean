module

public import RegexRel.SourceMatch.Trust.MirBorrow14
public import RegexRel.RustParserStream

/-! Local-frame dataflow of Parser::new, peek and peek_n. A cursor owns the
materialized UTF-8 index. Vector, slice and item references carry the
same scoped owner handle; copied Option entries are read from that live
owner, not supplied by the caller. Config is an opaque immutable handle
payload: these methods do not inspect any of its fields. The standard
library's char_indices, collect, deref, get and copied operations are
interpreted by their logical value contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCursor14

open MirFrame14
open MirBorrow14 (Cell Ref Kind active read)
open RustParserStream (Entry)

structure Cursor (cfg : Type) where
  input : String
  entries : List Entry
  pos : Nat
  config : cfg

inductive Value (cfg : Type) where
  | input (text : String)
  | config (data : cfg)
  | iterator (remaining : List Entry)
  | vector (entries : List Entry)
  | parser (s : Cursor cfg)
  | parserRef (r : Ref)
  | vecRef (r : Ref)
  | sliceRef (r : Ref)
  | optionalRef (r : Ref) (index : Option Nat)
  | optionalEntry (entry : Option Entry)
  | entry (value : Entry)
  | closure
  | localRef (slot : Nat)
  | index (n : Nat)
  | optionalIndex (n : Option Nat)
  | sum (n : Nat) (overflow : Bool)
  | flag (b : Bool)

def copyable : Value cfg → Bool
  | .iterator _ | .vector _ | .parser _ => false
  | .parserRef r | .vecRef r | .sliceRef r | .optionalRef r _ =>
      decide (r.loan.kind = .shared)
  | _ => true

abbrev Locals (cfg : Type) := Frame (Value cfg)

def createArgs (input : String) (data : cfg) : Locals cfg := args [.input input,.config data]

def charIndices (f : Locals cfg) : Option (Value cfg) := do
  let .input text ← f 1 | none
  return .iterator (RustParserStream.charIndices text)

/-- Contract of collecting the actual iterator supplied as _1. -/
def collectIndices (f : Locals cfg) : Option (Value cfg) := do
  let .iterator items ← f 1 | none
  return .vector items

def assemble (f : Locals cfg) : Option (Locals cfg) := do
  let (.input input,g) ← fetch copyable f (.copy 1) | none
  let (.vector items,h) ← fetch copyable g (.move 3) | none
  let (.config data,j) ← fetch copyable h (.copy 2) | none
  init j 0 (.parser ⟨input,items,0,data⟩)

def newBody (f : Locals cfg) : Option (Value cfg) := do
  let g ← call copyable charIndices f [.copy 1] 4
  let h ← call copyable collectIndices g [.move 4] 3
  let j ← assemble h
  let (ret,_) ← fetch copyable j (.move 0)
  return ret

def initial (input : String) (data : cfg) : Cursor cfg :=
  ⟨input,RustParserStream.charIndices input,0,data⟩

theorem new_exact (input : String) (data : cfg) :
    newBody (createArgs input data) = some (.parser (initial input data)) := by
  simp [newBody,createArgs,call,collect,charIndices,collectIndices,assemble,fetch,
    copyable,args,install,put,init,empty,initial]

/-- A reference is valid only while its owner token is active. -/
def receiver (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Ref × Cursor cfg) := do
  let .parserRef r ← f 1 | none
  let s ← read c r
  return (r,s)

def vectorBorrow (c : Cell (Cursor cfg)) (f : Locals cfg) (dest : Nat) : Option (Locals cfg) := do
  let (r,_) ← receiver c f
  if r.loan.kind = .shared then init f dest (.vecRef r) else none

def derefVec (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let .vecRef r ← f 1 | none
  let _ ← read c r
  return .sliceRef r

def cursorIndex (c : Cell (Cursor cfg)) (f : Locals cfg) (dest : Nat) : Option (Locals cfg) := do
  let (_,s) ← receiver c f
  init f dest (.index s.pos)

/-- A slice_get result identifies an actual in-bounds item in its owner.
The returned reference never contains an independently supplied Entry. -/
def getItem (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let .sliceRef r ← f 1 | none
  let .index i ← f 2 | none
  let s ← read c r
  return .optionalRef r (if i < s.entries.length then some i else none)

def copiedItem (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let .optionalRef r i ← f 1 | none
  let s ← read c r
  return .optionalEntry (i.bind (fun j => s.entries[j]?))

def peekArgs (r : Ref) : Locals cfg := args [.parserRef r]

def peekBody (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let g ← vectorBorrow c f 4
  let h ← call copyable (derefVec c) g [.move 4] 3
  let i ← cursorIndex c h 5
  let j ← call copyable (getItem c) i [.copy 3,.move 5] 2
  let k ← call copyable (copiedItem c) j [.move 2] 0
  let (ret,_) ← fetch copyable k (.move 0)
  return ret

private theorem selected (xs : List Entry) (i : Nat) :
    (if i < xs.length then some i else none).bind (fun j => xs[j]?) = xs[i]? := by
  by_cases inside : i < xs.length
  · simp [inside]
  · simp [inside]

theorem peek_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) :
    peekBody c (peekArgs r) = some (.optionalEntry s.entries[s.pos]?) := by
  simp [peekBody,peekArgs,vectorBorrow,receiver,derefVec,cursorIndex,getItem,copiedItem,
    call,collect,fetch,copyable,args,install,put,init,empty,live,shared,selected]

theorem peek_requires_live (c : Cell (Cursor cfg)) (r : Ref) (dead : read c r = none) :
    peekBody c (peekArgs r) = none := by
  simp [peekBody,peekArgs,vectorBorrow,receiver,args,install,put,dead]

def aheadArgs (r : Ref) (distance : Nat) : Locals cfg := args [.parserRef r,.index distance]

def checkedAdd (f : Locals cfg) (dest left right : Nat) : Option (Locals cfg) := do
  let (.index a,g) ← fetch copyable f (.copy left) | none
  let (.index b,h) ← fetch copyable g (.copy right) | none
  init h dest (.sum ((a+b) % (2^64)) (decide (2^64 ≤ a+b)))

/-- Successful assert consumes the overflow component; the following
    move takes the arithmetic result. The tuple is then no longer live. -/
def assertMove (f : Locals cfg) (tuple dest : Nat) : Option (Locals cfg) := do
  let .sum n false ← f tuple | none
  init (put f tuple none) dest (.index n)

def aheadBody (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let g ← vectorBorrow c f 5
  let h ← call copyable (derefVec c) g [.move 5] 4
  let i ← cursorIndex c h 7
  let j ← checkedAdd i 8 7 2
  let k ← assertMove j 8 6
  let l ← call copyable (getItem c) k [.copy 4,.move 6] 3
  let m ← call copyable (copiedItem c) l [.move 3] 0
  let (ret,_) ← fetch copyable m (.move 0)
  return ret

theorem ahead_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (distance : Nat)
    (live : read c r = some s) (shared : r.loan.kind = .shared) :
    aheadBody c (aheadArgs r distance) =
      if s.pos + distance < 2^64 then some (.optionalEntry s.entries[s.pos+distance]?) else none := by
  by_cases fits : s.pos + distance < 18446744073709551616
  · have noOverflow : ¬ 18446744073709551616 ≤ s.pos + distance := Nat.not_le.mpr fits
    simp [aheadBody,aheadArgs,vectorBorrow,receiver,derefVec,cursorIndex,getItem,copiedItem,
      checkedAdd,assertMove,call,collect,fetch,copyable,args,install,put,init,empty,
      live,shared,selected,fits,noOverflow,Nat.mod_eq_of_lt fits]
  · have overflow : 18446744073709551616 ≤ s.pos + distance := Nat.le_of_not_gt fits
    simp [aheadBody,aheadArgs,vectorBorrow,receiver,derefVec,cursorIndex,
      checkedAdd,assertMove,call,collect,fetch,copyable,args,install,put,init,empty,
      live,shared,fits,overflow]

end RegexRel.SourceMatch.Trust.MirCursor14
