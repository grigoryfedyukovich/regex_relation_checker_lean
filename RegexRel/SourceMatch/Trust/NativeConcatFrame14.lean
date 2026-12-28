module

public import RegexRel.SourceMatch.Trust.NativeParserStack14
public import RegexRel.SourceMatch.Trust.NativeRepeatReturnCursor14

/-! Concatenation's entry reads the offset and then looks ahead using the
same exclusive receiver. At bb9 the repetition call supplies its own
activation in the free suffix. The vector argument to the subsequent
library call is modeled by its identity and sequence of owned expressions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatFrame14

open NativeFrame14 (Stack Region Cell setCell splice argumentCells enter separate_excludes address_contains)
open NativeParserFrame14
open NativeRepeatReturn14 (Expr Value AtomResult copyable inspect transfer)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open NativeRepeatReturnCursor14 (project)
open RustParserStream (Entry currentOffset peek)
open RegexSourceLanguage (Policy)
open ParserSites (Fault)

abbrev InputCell := MirBorrow14.Cell (Cursor Policy)
abbrev Physical := NativeParserStack14.Store Ref Fault
abbrev Next (σ : Type) := NativeRepeatReturn14.Checkpoint Ref Fault (InputCell × σ)

def frame (base : Nat) : Region := ⟨base,concatSlots⟩
def childBase (base : Nat) : Nat := RegionEnd (frame base)

def Room (base capacity : Nat) : Prop := classRoom (childBase base) capacity

theorem frame_fits {base cap : Nat} (room : Room base cap) : (frame base).within cap := by
  change base+36 ≤ cap
  change base+36+89+94+100 ≤ cap at room
  omega

theorem separate (base : Nat) : (frame base).separate (repeatFrame (childBase base)) :=
  Or.inl (Nat.le_refl _)

/-- A left-to-right sequence of Expr owners. The vector's actual payload
and growth are an E3 library boundary at its captured push. -/
structure Parts where
  owner : Nat
  items : List Expr
  deriving Repr

structure EntryState where
  stack : Physical
  cell : InputCell
  receiver : Ref
  parts : Parts
  block : Nat

def offset (c : InputCell) (r : Ref) : Option (InputCell × Nat) := do
  guard (r.loan.kind = .exclusive)
  let (child,locked) ← MirBorrow14.reborrowShared c r
  let .index lo ← MirOffset14.body locked (MirCursor14.peekArgs child) | none
  let parent ← MirBorrow14.release locked child
  return (parent,lo)

theorem offset_exact (c : InputCell) (r : Ref) (cursor : Cursor Policy)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) :
    offset c r = some (inspected c,currentOffset cursor.input cursor.pos) := by
  have active : MirBorrow14.active c r = true := by
    unfold MirBorrow14.read at live
    split at live <;> [assumption; contradiction]
  have content : c.contents = some cursor := by simpa [MirBorrow14.read,active] using live
  have child : read (MirBorrow14.push c .shared) (MirBorrow14.handle c .shared) = some cursor :=
    (MirBorrow14.read_new c .shared).trans content
  have called := MirCursorModel14.offset_model _ _ cursor child rfl related
  simp [offset,exclusive,MirBorrow14.reborrowShared,active,content,called,
    MirBorrow14.child_release,inspected]

def put (s : Physical) (base slot : Nat) (value : Cell (Value Ref Fault)) : Physical :=
  setCell s (base+slot) value

def saved (base : Nat) (s : Physical) (r : Ref) (owner lo : Nat) (look : Option Entry) : Physical :=
  let entered := splice (frame base) s (argumentCells [.self r])
  let init := put (put (put entered base 3 .moved) base 2 (.initialized (.word lo)))
    base 4 (.initialized (.word owner))
  let before := put (put (put (put init base 35 (.initialized (.flag true))) base 6 .moved)
    base 5 (.initialized (.look (project look)))) base 7 .moved
  match look with
  | none => before
  | some e =>
    let haveChar := put (put before base 8 (.initialized (.scalar e.character))) base 9 .moved
    if e.character = ')' ∨ e.character = '|' then haveChar
    else put haveChar base 11 (.initialized (.word owner))

def target : Option Entry → Nat
  | none => 16
  | some e => if e.character = ')' ∨ e.character = '|' then 16 else 9

def prepare (cap base : Nat) (s : Physical) (r : Ref) (c : InputCell) (owner : Nat) :
    Option EntryState := do
  guard ((frame base).within cap)
  let entered ← enter (frame base) s [.self r]
  let .self recv ← inspect cap (frame base) entered 1 | none
  let (afterOffset,lo) ← offset c recv
  let seen ← MirClassCursor14.peek afterOffset recv
  return ⟨saved base s recv owner lo seen.item,seen.cell,recv,⟨owner,[]⟩,target seen.item⟩

theorem prepare_exact {cap base owner : Nat} {s : Physical} {r : Ref} {c : InputCell}
    {cursor : Cursor Policy} (room : Room base cap) (fresh : VacantAbove base cap s)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor) :
    prepare cap base s r c owner = some
      ⟨saved base s r owner (currentOffset cursor.input cursor.pos) (peek cursor.input cursor.pos),
        inspected (inspected c),r,⟨owner,[]⟩,target (peek cursor.input cursor.pos)⟩ := by
  have fits := frame_fits room
  have entered := enter_vacant (r := frame base) (vs := [.self r]) fits fresh
    (by change 1 < 36; decide)
  have slot : splice (frame base) s (argumentCells [.self r]) (base+1) = .initialized (.self r) :=
    NativeFrame14.splice_inside (by change 1 < 36; decide)
  have recv : inspect cap (frame base) (splice (frame base) s (argumentCells [.self r])) 1 =
      some (.self r) := by
    simp [inspect,NativeFrame14.locate_of_within fits (show 1 < 36 by decide),
      show (frame base).base = base from rfl,slot,Cell.value]
  have same : read (inspected c) r = some cursor := live
  simp [prepare,fits,entered,recv,offset_exact c r cursor live exclusive related,
    MirClassCursor14.peek_exact (inspected c) r cursor same exclusive related]

theorem saved_outside (base : Nat) (s : Physical) (r : Ref) (owner lo : Nat) (look : Option Entry) :
    AgreesOutside (frame base) s (saved base s r owner lo look) := by
  intro a off
  have sp := (agreesOutside_splice (frame base) s (argumentCells [.self r])) a off
  have neq : ∀ k, k < 36 → a ≠ base+k :=
    fun _ lt eq => off (eq ▸ NativeFrame14.address_contains lt)
  cases look with
  | none => simp [saved,put,setCell,neq,sp]
  | some e =>
    by_cases stop : e.character = ')' ∨ e.character = '|' <;>
      simp [saved,stop,put,setCell,neq,sp]

theorem saved_fresh {base cap owner lo : Nat} {s : Physical} {r : Ref} {look : Option Entry}
    (fresh : VacantAbove base cap s) : VacantAbove (childBase base) cap (saved base s r owner lo look) :=
  VacantAbove.preserve (fresh.after (Nat.le_add_right base 36)) (saved_outside base s r owner lo look)

theorem saved_receiver (base : Nat) (s : Physical) (r : Ref) (owner lo : Nat) (look : Option Entry) :
    saved base s r owner lo look (base+1) = .initialized (.self r) := by
  have first : splice (frame base) s (argumentCells [.self r]) (base+1) = .initialized (.self r) :=
    NativeFrame14.splice_inside (by change 1 < 36; decide)
  cases look with
  | none => simp [saved,put,setCell,first]
  | some e =>
    by_cases stop : e.character = ')' ∨ e.character = '|' <;>
      simp [saved,stop,put,setCell,first]

theorem saved_closed (base : Nat) (s : Physical) (r : Ref) (owner lo : Nat) (look : Option Entry) :
    saved base s r owner lo look (base+13) = .vacant := by
  have initial : splice (frame base) s (argumentCells [.self r]) (base+13) = .vacant :=
    NativeFrame14.splice_inside (by change 13 < 36; decide)
  cases look with
  | none => simp [saved,put,setCell,initial]
  | some e =>
    by_cases stop : e.character = ')' ∨ e.character = '|' <;>
      simp [saved,stop,put,setCell,initial]

/-- The child is selected only after both cursor calls and the delimiter
test. It receives the pre-repetition stack, so existing repetition
executors remain responsible for entering their activation. -/
abbrev Child (σ : Type) := Nat → Nat → Physical → Ref → InputCell → σ → Option (Next σ)

structure Returned (σ : Type) where
  stack : Physical
  cell : InputCell
  payload : σ
  parts : Parts
  block : Nat

def resume (cap base : Nat) (caller : Physical) (parts : Parts) (ret : Next σ) :
    Option (Returned σ) := do
  guard (ret.block = 59)
  let f := frame base
  let child := repeatFrame (childBase base)
  let back ← pop cap f child (installLocals child caller ret.stack) 13
  let stack ← transfer cap f back 13 12 fun
    | .result x => some (.flow x)
    | _ => none
  let .flow value ← inspect cap f stack 12 | none
  let stack ← NativeFrame14.init cap f stack 14 (.word (NativeRepeatReturn14.resultTag value))
  let (.word tag,stack) ← NativeFrame14.fetch cap f copyable stack (.move 14) | none
  match tag with
  | 0 =>
    let stack ← transfer cap f stack 12 16 fun
      | .flow (.ok expr) => some (.expr expr)
      | _ => none
    let (.word owner,stack) ← NativeFrame14.fetch cap f copyable stack (.move 11) | none
    guard (owner = parts.owner)
    let (.expr expr,stack) ← NativeFrame14.fetch cap f copyable stack (.move 16) | none
    let stack ← NativeFrame14.init cap f stack 10 (.flag true)
    return ⟨stack,ret.state.1,ret.state.2,{parts with items := parts.items ++ [expr]},3⟩
  | 1 =>
    let stack ← transfer cap f stack 12 15 fun
      | .flow (.error fault) => some (.residual fault)
      | _ => none
    let (.residual fault,stack) ← NativeFrame14.fetch cap f copyable stack (.move 15) | none
    let stack ← NativeFrame14.init cap f stack 0 (.result (.error fault))
    -- bb15 still owes the drop of the live Vec and all its old elements.
    return ⟨stack,ret.state.1,ret.state.2,parts,15⟩
  | _ => none

def run (child : Child σ) (cap base : Nat) (s : Physical) (r : Ref) (c : InputCell)
    (owner : Nat) (payload : σ) : Option (Returned σ) := do
  let entered ← prepare cap base s r c owner
  guard (entered.block = 9)
  let ret ← child (childBase base) cap entered.stack entered.receiver entered.cell payload
  resume cap base entered.stack entered.parts ret

theorem saved_repeat_entry {base cap owner lo : Nat} {s : Physical} {r : Ref} {look : Option Entry}
    (room : Room base cap) (fresh : VacantAbove base cap s) :
    push cap (frame base) (repeatFrame (childBase base)) copyable (saved base s r owner lo look) [1] =
      some (NativeParserStack14.repeatIn (childBase base) (saved base s r owner lo look) r) := by
  have fits := frame_fits room
  have recv := saved_receiver base s r owner lo look
  refine push_exact fits (repeat_fits room) rfl (saved_fresh fresh) (by change 1 < 89; decide) ?_
  simp [NativeFrame14.collect,
    fetch_copy_exact (copyable := copyable) fits (show 1 < 36 by decide) recv rfl]

theorem read_after_prepare {c : InputCell} {r : Ref} {cursor : Cursor Policy}
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) :
    read (inspected (inspected c)) r = some cursor ∧
    read (inspected (inspected c)) (MirBorrow14.handle (inspected c) .shared) = none ∧
    (inspected (inspected c)).next = c.next + 2 :=
  ⟨live,(NativeRepeatReturnCursor14.peek_restores (inspected c) r cursor live exclusive).2.1,rfl⟩

theorem run_exact {child : Child σ} {cap base owner : Nat} {s : Physical} {r : Ref} {c : InputCell}
    {cursor : Cursor Policy} (payload : σ) (room : Room base cap) (fresh : VacantAbove base cap s)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor) :
    let observed := peek cursor.input cursor.pos
    let stack := saved base s r owner (currentOffset cursor.input cursor.pos) observed
    run child cap base s r c owner payload =
      if target observed = 9 then
        (child (childBase base) cap stack r (inspected (inspected c)) payload).bind
          (resume cap base stack ⟨owner,[]⟩)
      else none := by
  unfold run
  rw [prepare_exact room fresh live exclusive related]
  dsimp only
  split <;> rename_i branch <;> simp [branch]

def scratch : List Nat := [0,10,12,13,14,15,16]

structure Ready (base : Nat) (caller : Physical) (parts : Parts) : Prop where
  free : ∀ j ∈ scratch, caller (base+j) = .vacant
  vector : caller (base+4) = .initialized (.word parts.owner)
  borrowed : caller (base+11) = .initialized (.word parts.owner)

theorem saved_ready {base owner lo : Nat} {s : Physical} {r : Ref} {look : Option Entry}
    (call : target look = 9) : Ready base (saved base s r owner lo look) ⟨owner,items⟩ := by
  cases look with
  | none => simp [target] at call
  | some e =>
    have noStop : ¬ (e.character = ')' ∨ e.character = '|') := by
      intro stop
      simp [target,stop] at call
    refine ⟨?_,by simp [saved,noStop,put,setCell],by simp [saved,noStop,put,setCell]⟩
    intro j mem
    simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at mem
    have initialVacant (j : Nat) (bound : j < 36) (other : j ≠ 1) :
        splice (frame base) s (argumentCells [.self r]) (base+j) = .vacant := by
      change splice (frame base) s (argumentCells [.self r]) ((frame base).base+j) = _
      rw [NativeFrame14.splice_inside (r := frame base) bound]
      cases j with
      | zero => rfl
      | succ j =>
        have ne : j ≠ 0 := by omega
        simp [argumentCells,ne]
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [saved,noStop,put,setCell] <;>
      first
      | exact initialVacant 0 (by decide) (by decide)
      | exact initialVacant 10 (by decide) (by decide)
      | exact initialVacant 12 (by decide) (by decide)
      | exact initialVacant 13 (by decide) (by decide)
      | exact initialVacant 14 (by decide) (by decide)
      | exact initialVacant 15 (by decide) (by decide)
      | exact initialVacant 16 (by decide) (by decide)

def branched (s : Physical) (base : Nat) (v : AtomResult Fault) : Physical :=
  let s := put s base 13 (.initialized (.result v))
  let s := put s base 13 .moved
  let s := put s base 12 (.initialized (.flow v))
  let s := put s base 14 (.initialized (.word (NativeRepeatReturn14.resultTag v)))
  put s base 14 .moved

def appended (s : Physical) (base : Nat) (expr : Expr) : Physical :=
  let s := put s base 12 .moved
  let s := put s base 16 (.initialized (.expr expr))
  let s := put s base 11 .moved
  let s := put s base 16 .moved
  put s base 10 (.initialized (.flag true))

def diagnostic (s : Physical) (base : Nat) (fault : Fault) : Physical :=
  let s := put s base 12 .moved
  let s := put s base 15 (.initialized (.residual fault))
  let s := put s base 15 .moved
  put s base 0 (.initialized (.result (.error fault)))

def after (base : Nat) (caller : Physical) (parts : Parts) (ret : Next σ)
    (v : AtomResult Fault) : Returned σ :=
  let s := branched (clear (repeatFrame (childBase base)) caller) base v
  match v with
  | .ok x => ⟨appended s base x,ret.state.1,ret.state.2,{parts with items := parts.items ++ [x]},3⟩
  | .error e => ⟨diagnostic s base e,ret.state.1,ret.state.2,parts,15⟩

theorem resume_exact {cap base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} (room : Room base cap) (ready : Ready base caller parts)
    (returnedBlock : ret.block = 59)
    (returnedValue : ret.stack (childBase base) = .initialized (.result v)) :
    resume cap base caller parts ret = some (after base caller parts ret v) := by
  let child := repeatFrame (childBase base)
  let input := installLocals child caller ret.stack
  let cleared := clear child caller
  have emptyAfter : clear child input = cleared := by
    funext addr
    by_cases inside : child.contains addr <;> simp [input,cleared,clear,installLocals,splice,inside]
  have insideChild : input child.base = .initialized (.result v) := by
    simpa [input,child,repeatFrame] using
      (installLocals_inside (r := child) (s := caller) (result := ret.stack)
        (slot := 0) (show 0 < 89 by decide)).trans returnedValue
  have outside : ∀ j, j < 36 → ¬ child.contains (base+j) :=
    fun _ fit => separate_excludes (separate base) (address_contains fit)
  have keep : ∀ j, j < 36 → cleared (base+j) = caller (base+j) :=
    fun j fit => clear_outside child caller _ (outside j fit)
  have openDest : (input (base+13)).value = none := by
    dsimp only [input]
    rw [installLocals_outside child caller ret.stack _ (outside 13 (by decide)),
      ready.free 13 (by decide : 13 ∈ scratch)]
    rfl
  have popped := pop_exact (frame_fits room) (repeat_fits room) rfl
    (show 13 < 36 by decide) (show 0 < 89 by decide) insideChild openDest
  rw [emptyAfter] at popped
  have fits := frame_fits room
  have loc : ∀ j, j < 36 → (frame base).locate cap j = some (base+j) :=
    fun _ h => NativeFrame14.locate_of_within fits h
  have v0 : clear (repeatFrame (childBase base)) caller base = .vacant :=
    (keep 0 (by decide)).trans (ready.free 0 (by decide : 0 ∈ scratch))
  have v10 := ready.free 10 (by decide : 10 ∈ scratch)
  have v12 := ready.free 12 (by decide : 12 ∈ scratch)
  have v14 := ready.free 14 (by decide : 14 ∈ scratch)
  have v15 := ready.free 15 (by decide : 15 ∈ scratch)
  have v16 := ready.free 16 (by decide : 16 ∈ scratch)
  have v11 := ready.borrowed
  have route0 := loc 0 (by decide)
  have route10 := loc 10 (by decide)
  have route11 := loc 11 (by decide)
  have route12 := loc 12 (by decide)
  have route13 := loc 13 (by decide)
  have route14 := loc 14 (by decide)
  have route15 := loc 15 (by decide)
  have route16 := loc 16 (by decide)
  unfold resume
  change (do
    guard (ret.block = 59)
    let back ← pop cap (frame base) child input 13
    _ ) = _
  rw [popped]
  cases v <;> simp [returnedBlock,after,branched,appended,diagnostic,transfer,inspect,
    NativeFrame14.fetch,NativeFrame14.init,NativeRepeatReturn14.resultTag,
    route0,route10,route11,route12,route13,route14,route15,route16,
    show (frame base).base = base from rfl,put,setCell,Cell.value,
    keep,v0,v10,v11,v12,v14,v15,v16,cleared,child]

theorem after_tracks {base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} :
    (after base caller parts ret v).cell = ret.state.1 ∧
    (after base caller parts ret v).payload = ret.state.2 ∧
    (after base caller parts ret v).parts.owner = parts.owner ∧
    (after base caller parts ret v).parts.items =
      parts.items ++ (match v with | .ok e => [e] | .error _ => []) := by
  cases v <;> simp [after]

theorem run_returned {child : Child σ} {cap base owner : Nat} {s : Physical} {r : Ref} {c : InputCell}
    {cursor : Cursor Policy} {payload : σ} {ret : Next σ} {v : AtomResult Fault}
    (room : Room base cap) (fresh : VacantAbove base cap s)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor)
    (invoked : target (peek cursor.input cursor.pos) = 9)
    (ran : child (childBase base) cap
      (saved base s r owner (currentOffset cursor.input cursor.pos) (peek cursor.input cursor.pos))
      r (inspected (inspected c)) payload = some ret)
    (block : ret.block = 59) (returned : ret.stack (childBase base) = .initialized (.result v)) :
    run child cap base s r c owner payload =
      some (after base
        (saved base s r owner (currentOffset cursor.input cursor.pos) (peek cursor.input cursor.pos))
        ⟨owner,[]⟩ ret v) := by
  rw [run_exact payload room fresh live exclusive related]
  rw [ite_eq_left invoked,ran]
  exact resume_exact room (saved_ready invoked) block returned

theorem after_outside {base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} :
    AgreesOutside (frame base) (clear (repeatFrame (childBase base)) caller)
      (after base caller parts ret v).stack := by
  intro addr outside
  have ne : ∀ j, j < 36 → addr ≠ base+j :=
    fun _ inside eq => outside (eq ▸ address_contains inside)
  have ne0 : addr ≠ base := ne 0 (by decide)
  cases v <;> simp [after,appended,diagnostic,branched,put,setCell,ne,ne0]

theorem after_preserves {base addr : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} (outside : ¬ (frame base).contains addr)
    (notChild : ¬ (repeatFrame (childBase base)).contains addr) :
    (after base caller parts ret v).stack addr = caller addr :=
  (after_outside addr outside).trans (clear_outside _ caller addr notChild)

theorem after_tail {base cap : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} (fresh : VacantAbove (childBase base) cap caller) :
    VacantAbove (childBase base) cap (after base caller parts ret v).stack := by
  intro addr above bounded
  have outside : ¬ (frame base).contains addr :=
    fun inside => (Nat.not_lt_of_ge above) inside.2
  rw [after_outside addr outside]
  by_cases inside : (repeatFrame (childBase base)).contains addr
  · simp [clear,splice,inside]
  · rw [clear_outside _ caller addr inside]
    exact fresh addr above bounded

theorem after_consumed (base : Nat) (caller : Physical) (parts : Parts) (ret : Next σ)
    (v : AtomResult Fault) :
    (after base caller parts ret v).stack (base+13) = .moved ∧
    match v with
    | .ok x => (after base caller parts ret v).block = 3 ∧
        (after base caller parts ret v).stack (base+16) = .moved ∧
        (after base caller parts ret v).parts.items = parts.items ++ [x]
    | .error e => (after base caller parts ret v).block = 15 ∧
        (after base caller parts ret v).stack base = .initialized (.result (.error e)) := by
  cases v <;> simp [after,appended,diagnostic,branched,put,setCell]

theorem after_saved {base slot : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {v : AtomResult Fault} (inside : slot < 36)
    (kept : slot ∉ [0,10,11,12,13,14,15,16]) :
    (after base caller parts ret v).stack (base+slot) = caller (base+slot) := by
  have childOut := separate_excludes (separate base) (address_contains inside)
  have same := clear_outside (repeatFrame (childBase base)) caller (base+slot) childOut
  have ne : ∀ k ∈ ([0,10,11,12,13,14,15,16] : List Nat), slot ≠ k :=
    fun _ mem eq => kept (eq.symm ▸ mem)
  cases v <;> simp [after,appended,diagnostic,branched,put,setCell,same,ne]

/-- On the first-member residual the vector is empty. Its normal drop
therefore only retires the vector slot. A nonempty vector still needs the
ownership-aware cleanup of its existing expressions. -/
def finishEmpty (cap base : Nat) (out : Returned σ) : Option (Returned σ) := do
  guard (out.block = 15 ∧ out.parts.items.isEmpty)
  let .word owner ← inspect cap (frame base) out.stack 4 | none
  guard (owner = out.parts.owner)
  let .flag true ← inspect cap (frame base) out.stack 35 | none
  return { out with
    block := 34
    stack := put (put out.stack base 4 .moved) base 35 (.initialized (.flag false)) }

theorem finishEmpty_exact {base cap owner : Nat} {out : Returned σ} (fits : (frame base).within cap)
    (block : out.block = 15) (empty : out.parts = ⟨owner,[]⟩)
    (ownerSlot : out.stack (base+4) = .initialized (.word owner))
    (flagSlot : out.stack (base+35) = .initialized (.flag true)) :
    finishEmpty cap base out = some { out with
      block := 34
      stack := put (put out.stack base 4 .moved) base 35 (.initialized (.flag false)) } := by
  simp [finishEmpty,block,empty,inspect,NativeFrame14.locate_of_within fits (show 4 < 36 by decide),
    NativeFrame14.locate_of_within fits (show 35 < 36 by decide),show (frame base).base = base from rfl,
    ownerSlot,flagSlot,Cell.value]

end RegexRel.SourceMatch.Trust.NativeConcatFrame14
