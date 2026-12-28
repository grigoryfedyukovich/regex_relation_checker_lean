module

public import RegexRel.SourceMatch.Trust.NativeConcatFrame14

/-! Follow the captured concat loop back from the vector push. The next
lookahead rereads the saved receiver and keeps the existing vector.
Before a new repetition call, retire the old result and unit
temporaries whose values were consumed by the previous iteration. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatLoop14

open NativeConcatFrame14 (Physical Returned Next Parts frame childBase Room Ready Child after put target)
open NativeFrame14 (Cell setCell)
open NativeParserFrame14 (VacantAbove AgreesOutside)
open NativeRepeatReturn14 (Expr inspect)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open NativeRepeatReturnCursor14 (project)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

def reusable (base : Nat) (s : Physical) : Bool :=
  (match s (base+10) with | .initialized (.flag true) => true | _ => false) &&
  ([11,12,13,14,16] : List Nat).all fun j =>
    match s (base+j) with | .moved => true | _ => false

/-- The previous peek and its branches leave only copyable observations
and consumed temporary handles in the slots overwritten by bb3–bb8. -/
def lookSlots (base : Nat) (s : Physical) : Bool :=
  match s (base+5), s (base+6), s (base+7), s (base+8), s (base+9) with
  | .initialized (.look _), .moved, .moved, .initialized (.scalar _), .moved => true
  | _, _, _, _, _ => false

theorem saved_lookSlots (base : Nat) (s : Physical) (r : Ref) (owner lo : Nat)
    {look : Option Entry} (call : target look = 9) :
    lookSlots base (NativeConcatFrame14.saved base s r owner lo look) = true := by
  cases look with
  | none => simp [target] at call
  | some e =>
    have live : ¬(e.character = ')' ∨ e.character = '|') := by
      intro stop
      simp [target,stop] at call
    simp [lookSlots,NativeConcatFrame14.saved,live,put,setCell]

/-- The previous call already moved these Expr and ControlFlow payloads.
Only the unit result in local 10 still occupies its scratch slot. -/
def recycled (base : Nat) (s : Physical) (owner : Nat) : Physical :=
  let s := put s base 10 .vacant
  let s := put s base 12 .vacant
  let s := put s base 13 .vacant
  let s := put s base 14 .vacant
  let s := put s base 16 .vacant
  put s base 11 (.initialized (.word owner))

def looked (base : Nat) (s : Physical) (owner : Nat) (look : Option Entry) : Physical :=
  let s := put (put (put s base 6 .moved)
    base 5 (.initialized (.look (project look)))) base 7 .moved
  match look with
  | none => s
  | some e =>
    let s := put (put s base 8 (.initialized (.scalar e.character))) base 9 .moved
    if target (some e) = 9 then recycled base s owner else s

def observed (base : Nat) (out : Returned σ) (look : Option Entry) : Returned σ :=
  { out with
    block := target look
    cell := inspected out.cell
    stack := looked base out.stack out.parts.owner look }

def step (cap base : Nat) (out : Returned σ) : Option (Ref × Returned σ) := do
  guard (out.block = 3 ∧ lookSlots base out.stack = true)
  let .self r ← inspect cap (frame base) out.stack 1 | none
  let .word owner ← inspect cap (frame base) out.stack 4 | none
  guard (owner = out.parts.owner)
  let observed ← MirClassCursor14.peek out.cell r
  let pc := target observed.item
  guard (pc ≠ 9 ∨ reusable base out.stack = true)
  return (r, { out with
    block := pc
    cell := observed.cell
    stack := looked base out.stack owner observed.item })

def checkedNext (child : Child σ) (cap base : Nat) (out : Returned σ) : Option (Returned σ) := do
  let (r,caller) ← step cap base out
  if caller.block = 9 then
    let ret ← child (childBase base) cap caller.stack r caller.cell caller.payload
    NativeConcatFrame14.resume cap base caller.stack caller.parts ret
  else some caller

theorem prior_reusable (base : Nat) (caller : Physical) (parts : Parts)
    (ret : Next σ) (x : Expr) :
    reusable base (after base caller parts ret (.ok x)).stack = true := by
  simp [reusable,after,NativeConcatFrame14.appended,NativeConcatFrame14.branched,put,setCell]

theorem looked_away {base slot owner : Nat} {s : Physical} {look : Option Entry}
    (saved : slot ∉ ([5,6,7,8,9,10,11,12,13,14,16] : List Nat)) :
    looked base s owner look (base+slot) = s (base+slot) := by
  have ne : ∀ j ∈ ([5,6,7,8,9,10,11,12,13,14,16] : List Nat), slot ≠ j :=
    fun _ mem eq => saved (eq.symm ▸ mem)
  cases look with
  | none => simp [looked,put,setCell,ne]
  | some e =>
    by_cases call : target (some e) = 9 <;> simp [looked,call,recycled,put,setCell,ne]

theorem looked_outside (base : Nat) (s : Physical) (owner : Nat) (look : Option Entry) :
    AgreesOutside (frame base) s (looked base s owner look) := by
  intro addr out
  have ne : ∀ j, j < 36 → addr ≠ base+j :=
    fun _ fits eq => out (eq ▸ NativeFrame14.address_contains fits)
  cases look with
  | none => simp [looked,put,setCell,ne]
  | some e =>
    by_cases call : target (some e) = 9 <;> simp [looked,call,recycled,put,setCell,ne]

theorem looked_ready {base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ} {x : Expr}
    {look : Option Entry} (prior : Ready base caller parts) (call : target look = 9) :
    Ready base (looked base (after base caller parts ret (.ok x)).stack parts.owner look)
      (after base caller parts ret (.ok x)).parts := by
  cases look with
  | none => simp [target] at call
  | some e =>
    let out := after base caller parts ret (.ok x)
    -- Local 0 is not written on a successful return.
    have zero : out.stack base = .vacant := by
      have outside := NativeFrame14.separate_excludes (NativeConcatFrame14.separate base)
        (NativeFrame14.address_contains (r := frame base) (k := 0) (show 0 < 36 by decide))
      have original := NativeParserFrame14.clear_outside _ caller (base+0) outside
      have vacant := prior.free 0 (by decide)
      simp [out,after,NativeConcatFrame14.appended,NativeConcatFrame14.branched,put,setCell,
        show NativeParserFrame14.clear (NativeParserFrame14.repeatFrame (childBase base)) caller base = .vacant
          from original.trans vacant]
    have fifteen : out.stack (base+15) = .vacant := by
      have outside := NativeFrame14.separate_excludes (NativeConcatFrame14.separate base)
        (NativeFrame14.address_contains (r := frame base) (k := 15) (show 15 < 36 by decide))
      have original := NativeParserFrame14.clear_outside _ caller (base+15) outside
      have vacant := prior.free 15 (by decide)
      simp [out,after,NativeConcatFrame14.appended,NativeConcatFrame14.branched,put,setCell,
        original.trans vacant]
    have vector := (NativeConcatFrame14.after_saved (v := .ok x) (ret := ret) (parts := parts) (slot := 4)
      (by decide) (by decide)).trans prior.vector
    refine ⟨?_,?_,?_⟩
    · intro j mem
      simp only [NativeConcatFrame14.scratch,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [looked,call,recycled,put,setCell,zero,fifteen,out]
    · rw [looked_away (slot := 4) (by decide)]
      exact vector
    · simp [looked,call,recycled,put,setCell,after]

theorem after_lookSlots {base : Nat} {caller : Physical} {parts : Parts}
    {ret : Next σ} {x : Expr} (ready : lookSlots base caller = true) :
    lookSlots base (after base caller parts ret (.ok x)).stack = true := by
  have keep (j : Nat) (inside : j < 36) (outside : j ∉ [0,10,11,12,13,14,15,16]) :=
    NativeConcatFrame14.after_saved (base := base) (caller := caller) (parts := parts)
      (ret := ret) (v := .ok x) (slot := j) inside outside
  unfold lookSlots
  rw [keep 5 (by decide) (by decide),keep 6 (by decide) (by decide),
    keep 7 (by decide) (by decide),keep 8 (by decide) (by decide),keep 9 (by decide) (by decide)]
  exact ready

theorem looked_lookSlots (base : Nat) (s : Physical) (owner : Nat) {look : Option Entry}
    (call : target look = 9) : lookSlots base (looked base s owner look) = true := by
  cases look with
  | none => simp [target] at call
  | some e => simp [lookSlots,looked,call,recycled,put,setCell]

theorem step_exact {base cap : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} {r : Ref} {cursor : Cursor Policy}
    (room : Room base cap) (prior : Ready base caller parts)
    (slots : lookSlots base caller = true)
    (receiver : caller (base+1) = .initialized (.self r))
    (live : read ret.state.1 r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) :
    let out := after base caller parts ret (.ok x)
    let look := peek cursor.input cursor.pos
    step cap base out = some (r,observed base out look) := by
  let out := after base caller parts ret (.ok x)
  have saveR : out.stack (base+1) = .initialized (.self r) :=
    (NativeConcatFrame14.after_saved (v := .ok x) (ret := ret) (parts := parts) (slot := 1)
      (by decide) (by decide)).trans receiver
  have saveV : out.stack (base+4) = .initialized (.word parts.owner) :=
    (NativeConcatFrame14.after_saved (v := .ok x) (ret := ret) (parts := parts) (slot := 4)
      (by decide) (by decide)).trans prior.vector
  have fit := NativeConcatFrame14.frame_fits room
  have getR : inspect cap (frame base) out.stack 1 = some (.self r) := by
    simp [inspect,NativeFrame14.locate_of_within fit (show 1 < 36 by decide),
      show (frame base).base = base from rfl,saveR,Cell.value]
  have getV : inspect cap (frame base) out.stack 4 = some (.word parts.owner) := by
    simp [inspect,NativeFrame14.locate_of_within fit (show 4 < 36 by decide),
      show (frame base).base = base from rfl,saveV,Cell.value]
  have priorSlots : lookSlots base out.stack = true := after_lookSlots slots
  have control : out.block = 3 := rfl
  have owner : out.parts.owner = parts.owner := rfl
  have cell : out.cell = ret.state.1 := rfl
  change step cap base out = _
  simp [step,control,priorSlots,getR,getV,owner,cell,prior_reusable base caller parts ret x,
    MirClassCursor14.peek_exact _ _ _ live exclusive related,out,observed]

theorem next_tail {base cap : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} {look : Option Entry} (fresh : VacantAbove (childBase base) cap caller) :
    VacantAbove (childBase base) cap
      (looked base (after base caller parts ret (.ok x)).stack parts.owner look) :=
  VacantAbove.preserve (NativeConcatFrame14.after_tail fresh) (looked_outside base _ parts.owner look)

theorem observed_retains (base : Nat) (out : Returned σ) (look : Option Entry) :
    (observed base out look).parts = out.parts ∧
    (observed base out look).payload = out.payload :=
  ⟨rfl,rfl⟩

theorem observed_live {base : Nat} {out : Returned σ} {look : Option Entry} {r : Ref}
    {cursor : Cursor Policy} (live : read out.cell r = some cursor)
    (exclusive : r.loan.kind = .exclusive) :
    read (observed base out look).cell r = some cursor ∧
    read (observed base out look).cell (MirBorrow14.handle out.cell .shared) = none ∧
    (observed base out look).cell.next = out.cell.next+1 :=
  let seen := NativeRepeatReturnCursor14.peek_restores out.cell r cursor live exclusive
  ⟨seen.1,seen.2.1,seen.2.2.1⟩

theorem observed_caller {base slot : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} {look : Option Entry} (inFrame : slot < 36)
    (old : slot ∉ ([0,10,11,12,13,14,15,16] : List Nat))
    (untouched : slot ∉ ([5,6,7,8,9,10,11,12,13,14,16] : List Nat)) :
    (observed base (after base caller parts ret (.ok x)) look).stack (base+slot) =
      caller (base+slot) :=
  (looked_away untouched).trans (NativeConcatFrame14.after_saved inFrame old)

theorem observed_receiver {base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} {r : Ref} {look : Option Entry}
    (self : caller (base+1) = .initialized (.self r)) :
    (observed base (after base caller parts ret (.ok x)) look).stack (base+1) =
      .initialized (.self r) := by
  change looked base _ _ _ (base+1) = _
  rw [looked_away (slot := 1) (by decide)]
  exact (NativeConcatFrame14.after_saved (slot := 1) (by decide) (by decide)).trans self

theorem observed_reenters {base cap : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} {r : Ref} {look : Option Entry} (room : Room base cap)
    (fresh : VacantAbove (childBase base) cap caller) (prior : Ready base caller parts)
    (self : caller (base+1) = .initialized (.self r)) (call : target look = 9) :
    let o := observed base (after base caller parts ret (.ok x)) look
    Ready base o.stack o.parts ∧ VacantAbove (childBase base) cap o.stack ∧
      NativeParserFrame14.push cap (frame base) (NativeParserFrame14.repeatFrame (childBase base))
        NativeRepeatReturn14.copyable o.stack [1] =
          some (NativeParserStack14.repeatIn (childBase base) o.stack r) := by
  dsimp only
  have available := next_tail (parts := parts) (ret := ret) (x := x) (look := look) fresh
  refine ⟨looked_ready prior call,available,?_⟩
  have fits := NativeConcatFrame14.frame_fits room
  have copy := NativeParserFrame14.fetch_copy_exact (copyable := NativeRepeatReturn14.copyable)
    (s := looked base (after base caller parts ret (.ok x)).stack parts.owner look)
    fits (show 1 < 36 by decide) (observed_receiver (parts := parts) (ret := ret)
      (x := x) (look := look) self) rfl
  apply NativeParserFrame14.push_exact fits (NativeParserFrame14.repeat_fits room) rfl available
    (by change 1 < 89; decide)
  simp [NativeFrame14.collect,copy]

theorem checkedNext_exact {child : Child σ} {base cap : Nat} {caller : Physical}
    {parts : Parts} {ret : Next σ} {x : Expr} {r : Ref} {cursor : Cursor Policy}
    (room : Room base cap) (prior : Ready base caller parts)
    (slots : lookSlots base caller = true)
    (self : caller (base+1) = .initialized (.self r))
    (live : read ret.state.1 r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) :
    let out := after base caller parts ret (.ok x)
    let o := observed base out (peek cursor.input cursor.pos)
    checkedNext child cap base out =
      if o.block = 9 then
        (child (childBase base) cap o.stack r o.cell o.payload).bind
          (NativeConcatFrame14.resume cap base o.stack o.parts)
      else some o := by
  unfold checkedNext
  dsimp only
  rw [step_exact (x := x) room prior slots self live exclusive related]
  rfl

theorem checkedNext_returned {child : Child σ} {base cap : Nat} {caller : Physical}
    {parts : Parts} {ret : Next σ} {x : Expr} {r : Ref} {cursor : Cursor Policy}
    {next : Next σ} {v : NativeRepeatReturn14.AtomResult ParserSites.Fault}
    (room : Room base cap) (prior : Ready base caller parts)
    (slots : lookSlots base caller = true)
    (self : caller (base+1) = .initialized (.self r))
    (live : read ret.state.1 r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor)
    (enter : target (peek cursor.input cursor.pos) = 9)
    (ran : let o := observed base (after base caller parts ret (.ok x)) (peek cursor.input cursor.pos)
      child (childBase base) cap o.stack r o.cell o.payload = some next)
    (block : next.block = 59) (returned : next.stack (childBase base) = .initialized (.result v)) :
    let out := after base caller parts ret (.ok x)
    let o := observed base out (peek cursor.input cursor.pos)
    checkedNext child cap base out = some (after base o.stack o.parts next v) := by
  dsimp only at ran ⊢
  rw [checkedNext_exact (x := x) room prior slots self live exclusive related]
  rw [ite_eq_left (show (observed base (after base caller parts ret (.ok x))
      (peek cursor.input cursor.pos)).block = 9 from enter),ran]
  exact NativeConcatFrame14.resume_exact room (looked_ready prior enter) block returned

end RegexRel.SourceMatch.Trust.NativeConcatLoop14
