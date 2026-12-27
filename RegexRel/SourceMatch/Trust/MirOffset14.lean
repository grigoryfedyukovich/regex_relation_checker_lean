module

public import RegexRel.SourceMatch.Trust.MirCursor14

/-! Parser::current_offset and its actual first-party callback. The
Option::map contract applies the callback only to a returned Some tuple,
and the fallback is the length of the receiver's own input reference. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirOffset14

open MirFrame14
open MirCursor14
open MirBorrow14 (Cell Ref read Kind)
open RustParserStream (Entry)

/-- The closure's sole instruction is projection of the first component
    of _2, rather than the scalar or a position supplied independently. -/
def callback (f : Locals cfg) : Option (Value cfg) := do
  let .closure ← f 1 | none
  let .entry e ← f 2 | none
  let g ← init f 0 (.index e.offset)
  let (ret,_) ← fetch copyable g (.move 0)
  return ret

theorem callback_exact (e : Entry) :
    callback (args [.closure,.entry e] : Locals cfg) = some (.index e.offset) := by
  simp [callback,args,install,put,empty,init,fetch,copyable]

def optionMap (f : Locals cfg) : Option (Value cfg) := do
  let .optionalEntry item ← f 1 | none
  match item with
  | none => some (.optionalIndex none)
  | some e => do
    let .index n ← callback (args [.closure,.entry e] : Locals cfg) | none
    return .optionalIndex (some n)

theorem map_exact (item : Option Entry) :
    optionMap (args [.optionalEntry item] : Locals cfg) =
      some (.optionalIndex (item.map Entry.offset)) := by
  cases item <;> simp [optionMap,args,install,put,empty,callback,init,fetch,copyable]

def inputProjection (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Locals cfg) := do
  let (_,s) ← receiver c f
  init f 5 (.input s.input)

def strLen (f : Locals cfg) : Option (Value cfg) := do
  let .input s ← f 1 | none
  return .index s.utf8ByteSize

def unwrapOr (f : Locals cfg) : Option (Value cfg) := do
  let .optionalIndex n ← f 1 | none
  let .index fallback ← f 2 | none
  return .index (n.getD fallback)

def body (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Value cfg) := do
  let g ← call copyable (peekBody c) f [.copy 1] 3
  -- The zero-sized closure constant is interpreted by optionMap, not
  -- as an independent run-time outcome.
  let h ← call copyable optionMap g [.move 3] 2
  let i ← inputProjection c h
  let j ← call copyable strLen i [.copy 5] 4
  let k ← call copyable unwrapOr j [.move 2,.move 4] 0
  let (ret,_) ← fetch copyable k (.move 0)
  return ret

theorem offset_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) :
    body c (peekArgs r) =
      some (.index ((s.entries[s.pos]?.map Entry.offset).getD s.input.utf8ByteSize)) := by
  have hp := peek_exact c r s live shared
  change peekBody c (put empty 1 (some (.parserRef r))) = _ at hp
  have hm := map_exact (cfg := cfg) s.entries[s.pos]?
  change optionMap (put empty 1 (some (.optionalEntry s.entries[s.pos]?))) = _ at hm
  simp [body,peekArgs,call,collect,fetch,copyable,args,install,put,init,empty,hp,hm,
    inputProjection,receiver,live,shared,strLen,unwrapOr]

end RegexRel.SourceMatch.Trust.MirOffset14
