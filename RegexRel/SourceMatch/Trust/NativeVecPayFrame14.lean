module

public import RegexRel.SourceMatch.Trust.NativeConcatFrame14

/-! Separate the successful repetition return and Try projection from
the effects of the concatenation vector call. The two call operands
remain in the caller's own frame while the allocator is checked. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayFrame14

open NativeConcatFrame14 (Physical Parts Next Returned Room Ready childBase frame put branched)
open NativeParserFrame14 (VacantAbove pop clear installLocals repeatFrame)
open NativeFrame14 (Cell setCell fetch init)
open NativeRepeatReturn14 (Expr inspect transfer copyable resultTag)

structure Push (σ : Type) where
  stack : Physical
  cell : NativeConcatFrame14.InputCell
  payload : σ

def operands (cap base : Nat) (p : Push σ) : Option (Nat × Expr) := do
  let .word owner ← inspect cap (frame base) p.stack 11 | none
  let .expr item ← inspect cap (frame base) p.stack 16 | none
  return (owner,item)

def stage (cap base : Nat) (caller : Physical) (ret : Next σ) : Option (Push σ) := do
  guard (ret.block = 59)
  let f := frame base
  let child := repeatFrame (childBase base)
  let back ← pop cap f child (installLocals child caller ret.stack) 13
  let stack ← transfer cap f back 13 12 fun
    | .result x => some (.flow x)
    | _ => none
  let .flow value ← inspect cap f stack 12 | none
  let stack ← init cap f stack 14 (.word (resultTag value))
  let (.word 0,stack) ← fetch cap f copyable stack (.move 14) | none
  let stack ← transfer cap f stack 12 16 fun
    | .flow (.ok expr) => some (.expr expr)
    | _ => none
  return ⟨stack,ret.state.1,ret.state.2⟩

def staged (base : Nat) (caller : Physical) (ret : Next σ) (x : Expr) : Push σ :=
  let b := branched (clear (repeatFrame (childBase base)) caller) base (.ok x)
  ⟨put (put b base 12 .moved) base 16 (.initialized (.expr x)),ret.state.1,ret.state.2⟩

theorem stage_exact {cap base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} (room : Room base cap) (ready : Ready base caller parts)
    (returnedBlock : ret.block = 59)
    (returnedValue : ret.stack (childBase base) = .initialized (.result (.ok x))) :
    stage cap base caller ret = some (staged base caller ret x) := by
  let child := repeatFrame (childBase base)
  let input := installLocals child caller ret.stack
  let cleared := clear child caller
  have emptyAfter : clear child input = cleared := by
    funext addr
    by_cases inside : child.contains addr <;>
      simp [input,cleared,clear,installLocals,NativeFrame14.splice,inside]
  have insideChild : input child.base = .initialized (.result (.ok x)) := by
    simpa [input,child,repeatFrame] using
      (NativeParserFrame14.installLocals_inside (r := child) (s := caller) (result := ret.stack)
        (slot := 0) (show 0 < 89 by decide)).trans returnedValue
  have outside : ∀ j, j < 36 → ¬ child.contains (base+j) :=
    fun _ fit => NativeFrame14.separate_excludes (NativeConcatFrame14.separate base)
      (NativeFrame14.address_contains fit)
  have keep : ∀ j, j < 36 → cleared (base+j) = caller (base+j) :=
    fun j fit => NativeParserFrame14.clear_outside child caller _ (outside j fit)
  have openDest : (input (base+13)).value = none := by
    dsimp only [input]
    rw [NativeParserFrame14.installLocals_outside child caller ret.stack _ (outside 13 (by decide)),
      ready.free 13 (by decide : 13 ∈ NativeConcatFrame14.scratch)]
    rfl
  have popped := NativeParserFrame14.pop_exact (NativeConcatFrame14.frame_fits room)
    (NativeParserFrame14.repeat_fits room) rfl (show 13 < 36 by decide)
    (show 0 < 89 by decide) insideChild openDest
  rw [emptyAfter] at popped
  have fits := NativeConcatFrame14.frame_fits room
  have loc : ∀ j, j < 36 → (frame base).locate cap j = some (base+j) :=
    fun _ h => NativeFrame14.locate_of_within fits h
  have v12 := ready.free 12 (by decide : 12 ∈ NativeConcatFrame14.scratch)
  have v14 := ready.free 14 (by decide : 14 ∈ NativeConcatFrame14.scratch)
  have v16 := ready.free 16 (by decide : 16 ∈ NativeConcatFrame14.scratch)
  have route12 := loc 12 (by decide)
  have route13 := loc 13 (by decide)
  have route14 := loc 14 (by decide)
  have route16 := loc 16 (by decide)
  unfold stage
  change (do
    guard (ret.block = 59)
    let back ← pop cap (frame base) child input 13
    _ ) = _
  rw [popped]
  simp [returnedBlock,staged,branched,transfer,inspect,fetch,init,resultTag,
    route12,route13,route14,route16,show (frame base).base = base from rfl,put,setCell,
    Cell.value,keep,v12,v14,v16,cleared,child]

theorem staged_saved {base j : Nat} {caller : Physical} {ret : Next σ} {x : Expr}
    (inside : j < 36) (kept : j ∉ ([12,13,14,16] : List Nat)) :
    (staged base caller ret x).stack (base+j) = caller (base+j) := by
  have outside := NativeFrame14.separate_excludes (NativeConcatFrame14.separate base)
    (NativeFrame14.address_contains inside)
  have same := NativeParserFrame14.clear_outside (repeatFrame (childBase base)) caller
    (base+j) outside
  have ne : ∀ k ∈ ([12,13,14,16] : List Nat), j ≠ k :=
    fun _ mem eq => kept (eq.symm ▸ mem)
  simp [staged,branched,put,setCell,ne,same]

theorem staged_tail {base cap : Nat} {caller : Physical} {ret : Next σ} {x : Expr}
    (fresh : VacantAbove (childBase base) cap caller) :
    VacantAbove (childBase base) cap (staged base caller ret x).stack := by
  intro q above below
  change base+36 ≤ q at above
  have ne : ∀ j ∈ ([12,13,14,16] : List Nat), q ≠ base+j := by
    intro j member eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> omega
  have cleared : clear (repeatFrame (childBase base)) caller q = .vacant := by
    by_cases inside : (repeatFrame (childBase base)).contains q
    · simp [clear,NativeFrame14.splice,inside]
    · rw [NativeParserFrame14.clear_outside _ _ _ inside]
      exact fresh q above below
  simp [staged,branched,put,setCell,ne,cleared]

theorem staged_item (base : Nat) (caller : Physical) (ret : Next σ) (x : Expr) :
    (staged base caller ret x).stack (base+16) = .initialized (.expr x) := by
  simp [staged,put,setCell]

theorem staged_moves (base : Nat) (caller : Physical) (ret : Next σ) (x : Expr) :
    (staged base caller ret x).stack (base+13) = .moved ∧
    (staged base caller ret x).stack (base+12) = .moved ∧
    (staged base caller ret x).stack (base+14) = .moved := by
  simp [staged,branched,put,setCell]

theorem staged_operands {cap base : Nat} {caller : Physical} {parts : Parts}
    {ret : Next σ} {x : Expr} (room : Room base cap) (ready : Ready base caller parts) :
    operands cap base (staged base caller ret x) = some (parts.owner,x) := by
  have owner := (staged_saved (ret := ret) (x := x) (j := 11)
    (by decide) (by decide)).trans ready.borrowed
  have inside := NativeConcatFrame14.frame_fits room
  simp [operands,inspect,NativeFrame14.locate_of_within inside (show 11 < 36 by decide),
    NativeFrame14.locate_of_within inside (show 16 < 36 by decide),
    show (frame base).base = base from rfl,owner,staged_item,Cell.value]

def commit (cap base : Nat) (p : Push σ) (before : Parts) : Option (Returned σ) := do
  let f := frame base
  let (.word owner,stack) ← fetch cap f copyable p.stack (.move 11) | none
  guard (owner = before.owner)
  let (.expr x,stack) ← fetch cap f copyable stack (.move 16) | none
  let stack ← init cap f stack 10 (.flag true)
  return ⟨stack,p.cell,p.payload,{before with items := before.items ++ [x]},3⟩

theorem commit_exact {cap base : Nat} {caller : Physical} {parts : Parts} {ret : Next σ}
    {x : Expr} (room : Room base cap) (ready : Ready base caller parts) :
    commit cap base (staged base caller ret x) parts =
      some (NativeConcatFrame14.after base caller parts ret (.ok x)) := by
  let p := staged base caller ret x
  have fits := NativeConcatFrame14.frame_fits room
  have loc : ∀ j, j < 36 → (frame base).locate cap j = some (base+j) :=
    fun _ h => NativeFrame14.locate_of_within fits h
  have route10 := loc 10 (by decide)
  have route11 := loc 11 (by decide)
  have route16 := loc 16 (by decide)
  have v10 : p.stack (base+10) = .vacant :=
    (staged_saved (j := 10) (by decide) (by decide)).trans
      (ready.free 10 (by decide : 10 ∈ NativeConcatFrame14.scratch))
  have v11 : p.stack (base+11) = .initialized (.word parts.owner) :=
    (staged_saved (j := 11) (by decide) (by decide)).trans ready.borrowed
  have v16 : p.stack (base+16) = .initialized (.expr x) := staged_item _ _ _ _
  change commit cap base p parts = _
  simp [commit,fetch,init,route10,route11,route16,setCell,Cell.value,v10,v11,v16]
  rfl

end RegexRel.SourceMatch.Trust.NativeVecPayFrame14
