module

public import RegexRel.SourceMatch.Trust.MirCursor14

/-! Parser::bump: a mutable caller handle temporarily yields to a shared
child loan. The actual peek call transfers its shared reference into a
fresh frame and returns an Option entry to _0. Only the branch selected
by that returned local can increment the original parser's position.
This proves scoped reference and return provenance in the selected
logical storage model; physical stack and Rust-wide borrow validity are
not inferred from the printed MIR. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirBump14

open MirFrame14
open MirBorrow14 (Cell Ref Kind active read write handle push reborrowShared release)
open MirCursor14
open RustParserStream (Entry)

def parentArgs (r : Ref) : Locals cfg := args [.parserRef r]

def afterPeek (r : Ref) (item : Option Entry) : Locals cfg :=
  put (put (parentArgs r) 2 none) 0 (some (.optionalEntry item))

/-- bb0: the reference in _2 identifies the same receiver as _1 but is
a new shared loan. Return from the first-party callee ends that loan. -/
def startCall (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Cell (Cursor cfg) × Locals cfg) := do
  let (r,_) ← receiver c f
  if r.loan.kind ≠ .exclusive then none else
    let (child,locked) ← reborrowShared c r
    let g ← init f 2 (.parserRef child)
    let h ← call copyable (peekBody locked) g [.move 2] 0
    let unlocked ← release locked child
    return (unlocked,h)

theorem prefix_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) :
    startCall c (parentArgs r) = some ({c with next := c.next+1},afterPeek r s.entries[s.pos]?) := by
  have activeRef : active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have content : c.contents = some s := by simpa [MirBorrow14.read,activeRef] using live
  have childRead : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans content
  have childPeek := peek_exact (push c .shared) (handle c .shared) s childRead rfl
  change peekBody (push c .shared) (put empty 1 (some (.parserRef (handle c .shared)))) = _ at childPeek
  simp [startCall,parentArgs,receiver,live,exclusive,reborrowShared,activeRef,content,init,call,collect,fetch,
    copyable,args,install,put,empty,childPeek,MirBorrow14.child_release,afterPeek]
  funext j
  simp [put]
  by_cases h0 : j = 0 <;> by_cases h2 : j = 2 <;> simp [h0,h2]

/-- The is_some argument is a shared local reference to _0. The primitive
    inspects precisely the Option in the caller's frame, not a separate
    flag argument. It cannot mutate the caller frame. -/
def isSomeLocal (caller : Locals cfg) (callee : Locals cfg) : Option (Value cfg) := do
  let .localRef k ← callee 1 | none
  let .optionalEntry item ← caller k | none
  return .flag item.isSome

def afterFlag (r : Ref) (item : Option Entry) : Locals cfg :=
  put (put (afterPeek r item) 4 none) 3 none

/-- bb1 and bb2: borrow _0, pass that local reference to is_some and move
the returned boolean out of _3 at the actual switch. -/
def choose (f : Locals cfg) : Option (Bool × Locals cfg) := do
  let .optionalEntry _ ← f 0 | none
  let g ← init f 4 (.localRef 0)
  let h ← call copyable (isSomeLocal g) g [.move 4] 3
  let (.flag b,j) ← fetch copyable h (.move 3) | none
  return (b,j)

theorem choose_exact (r : Ref) (item : Option Entry) :
    choose (afterPeek r item : Locals cfg) = some (item.isSome,afterFlag r item) := by
  simp [choose,afterPeek,afterFlag,parentArgs,isSomeLocal,init,call,collect,
    fetch,copyable,args,install,put,empty]
  funext j
  simp [put]
  by_cases h3 : j = 3 <;> by_cases h4 : j = 4 <;> simp [h3,h4]

structure Result (cfg : Type) where
  cell : Cell (Cursor cfg)
  item : Option Entry
  blocks : List Nat

def returnItem (c : Cell (Cursor cfg)) (f : Locals cfg) (blocks : List Nat) : Option (Result cfg) := do
  let (.optionalEntry item,_) ← fetch copyable f (.move 0) | none
  return ⟨c,item,blocks⟩

/-- bb3 and bb4: copy the original receiver's position, perform usize
addition with overflow, assert that no overflow occurred, and move the
sum into the same owned parser's position through the exclusive handle. -/
def increment (c : Cell (Cursor cfg)) (f : Locals cfg) :
    Option (Cell (Cursor cfg) × Locals cfg) := do
  let (r,s) ← receiver c f
  let g ← init f 5 (.sum ((s.pos+1) % (2^64)) (decide (2^64 ≤ s.pos+1)))
  let .sum n false ← g 5 | none
  let after ← write c r {s with pos := n}
  return (after,put g 5 none)

def body (c : Cell (Cursor cfg)) (f : Locals cfg) : Option (Result cfg) := do
  let (parent,g) ← startCall c f
  let (present,h) ← choose g
  if present then
    let (written,j) ← increment parent h
    returnItem written j [0,1,2,3,4,5]
  else returnItem parent h [0,1,2,5]

/-- End-to-end method execution, including the state of the actual
receiver after returning. Only the position field changes, and only on
a successful, nonoverflowing consumed entry. -/
theorem body_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) :
    body c (parentArgs r) =
      match s.entries[s.pos]? with
      | none => some ⟨{c with next := c.next+1},none,[0,1,2,5]⟩
      | some e =>
        if s.pos+1 < 2^64 then
          some ⟨{c with next := c.next+1,contents := some {s with pos := s.pos+1}},some e,[0,1,2,3,4,5]⟩
        else none := by
  have activeRef : active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have content : c.contents = some s := by simpa [MirBorrow14.read,activeRef] using live
  have refs : c.owner = r.owner ∧ c.epoch = r.epoch ∧ c.loans.head? = some r.loan := by simpa [active] using activeRef
  let parent := {c with next := c.next+1}
  have activeParent : active parent r = true := activeRef
  have parentRead : read parent r = some s := live
  unfold body
  rw [prefix_exact c r s live exclusive]
  simp only [Option.bind_some]
  change (do
    let (present,h) ← choose (afterPeek r s.entries[s.pos]?)
    if present then
      let (written,j) ← increment parent h
      returnItem written j [0,1,2,3,4,5]
    else returnItem parent h [0,1,2,5]) = _
  rw [choose_exact r]
  cases seen : s.entries[s.pos]? with
  | none =>
    simp [seen,returnItem,afterFlag,afterPeek,parentArgs,fetch,copyable,args,install,put,parent]
  | some e =>
    by_cases fits : s.pos+1 < 18446744073709551616
    · have safe : ¬ 18446744073709551615 ≤ s.pos := by omega
      simp [seen,increment,receiver,returnItem,afterFlag,afterPeek,parentArgs,init,fetch,copyable,
        args,install,put,empty,MirBorrow14.read,write,active,refs.1,refs.2.1,refs.2.2,exclusive,content,parent,fits,safe,Nat.mod_eq_of_lt fits]
    · have overflow : 18446744073709551615 ≤ s.pos := by omega
      simp [seen,increment,receiver,afterFlag,afterPeek,parentArgs,init,args,install,put,empty,
        MirBorrow14.read,active,refs.1,refs.2.1,refs.2.2,content,parent,fits,overflow]

/-- Under the valid loan invariant, the shared child cannot be used to
    write the parser and the parent cannot write while the child is live. -/
theorem during_peek (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (current : active c r = true) (valid : MirBorrow14.Valid c) :
    write (push c .shared) (handle c .shared) s = none ∧
    write (push c .shared) r s = none := by
  exact ⟨MirBorrow14.no_shared_write _ _ _ rfl,
    MirBorrow14.suspended_write c r s current (MirBorrow14.active_older c r valid current)⟩

end RegexRel.SourceMatch.Trust.MirBump14
