module

public import RegexRel.SourceMatch.Trust.NativeJointCloneCarry14
public import RegexRel.SourceMatch.Trust.NativeJointCursor14

/-! Select a record by decoding the actual parts buffer. A fresh clone for
the transition coexists with the input, the parts allocation and its source. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointHandoff14

open NativeVecPayStore14 (State withArena Carries)
open NativeUseClone14 (Value Handoff handoff arguments saved IndependentDrops)
open NativeJointCloneCarry14 (arena copied)
open NativeJointCursor14 (Active reattach)
open NativeJointLabel14 (Label)
open NativeLoan14 (Place Pointer borrow)
open NativeRepeatReturn14 (Expr)
open MirFrame14 (Frame put)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open NativeSuffix14 (Space)

theorem compose {a b c : NativeParserStore14.Arena} (ab : Carries a b) (bc : Carries b c) :
    Carries a c := by
  refine ⟨bc.valid,ab.forward.trans bc.forward,fun j small =>
    (bc.bytes j (small.trans_le ab.forward)).trans (ab.bytes j small),
    fun q mem => bc.oldOwners q (ab.oldOwners q mem),?_⟩
  intro p mem r reg
  rcases bc.footprints p mem r reg with h | high
  · exact ab.footprints p h.1 r h.2
  · exact .inr fun q inside => ab.forward.trans (high q inside)

def frame (b src dst : Nat) (p : Place) : Frame Value :=
  put (put (put (put (fun _ => none) 1 (some (.builder b))) 3 (some (.classExpr p)))
    12 (some (.index src))) 13 (some (.index dst))

def select (s : State) (i dest b src dst : Nat) : Option Handoff := do
  let xs ← s.items
  let x ← xs[i]?
  handoff s.arena.u s.arena.kept dest (frame b src dst x.place)

def after (s : State) (h : Handoff) := withArena s (arena s.arena.kept h.copied)

structure Ready (s : State) (xs : List Expr) (c : Cursor Policy) (loans gen)
    (x : Expr) (rows : List Interval) (b src dst : Nat) (h : Handoff) : Prop where
  active : Active (after s h) xs c loans gen
  block : h.block = 14
  moved : h.caller 15 = none
  frame : h.callee = arguments b src dst h.copied.owner
  token : h.receiver.place = x.place
  label : h.copied.state.read h.copied.owner = some rows
  owned : NativeClassEntry14.Owned h.copied.state.owners h.copied.owner
  source : h.copied.state.read x.place = some rows
  extendsArena : Carries s.arena (after s h).arena
  fresh : h.copied.owner.id = s.arena.u.owners.nextId
  live : NativeMemberQuery14.Ready h.copied.state (h.copied.owner :: s.arena.kept) h.copied.frontier h.receiver rows
  single : NativeDotReturnEntry14.Single h.copied.state.owners h.receiver
  drops : IndependentDrops h.copied h.receiver rows

set_option maxHeartbeats 1000000 in
theorem selected {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {rows : List Interval} {i dest : Nat} (b src dst : Nat)
    (h : Active s xs c loans gen) (index : xs[i]? = some x)
    (label : Label s.arena x rows) (space : Space s.arena.limit dest rows.length) :
    ∃ out, select s i dest b src dst = some out ∧
      out.copied.frontier = NativeSuffix14.endAddress dest rows.length ∧
      Ready s xs c loans gen x rows b src dst out := by
  have v := h.shared.storage.census
  obtain ⟨ptr,m,issued,place,ready,single,counter,_⟩ :=
    NativeUseBorrow14.open_exact v.heap v.fence label.resident label.owner label.value label.normalized
  let a : NativeParserStore14.Arena := ⟨⟨s.arena.u.bytes,m⟩,s.arena.kept,s.arena.limit⟩
  have keep : Carries s.arena a := by
    refine ⟨⟨ready.heap,ready.fence,(NativeCensusRegistry14.borrowed v.exact issued).1⟩,
      le_rfl,fun _ _ => rfl,fun _ mem => mem,fun p mem r reg => .inl ⟨mem,?_⟩⟩
    exact ((NativeDomainOwners14.borrow_owner issued).2 p).symm.trans reg
  have pre := NativeJointHeap14.extend h.shared keep
  obtain ⟨cloned,ran,done⟩ := NativeUseClone14.copy_exact ready space
  obtain ⟨front,step⟩ := copied keep.valid space.above ran done
  let f := frame b src dst x.place
  have walk := NativeUseClone14.handoff_path (f := f) (b := b) (sourceId := src)
    (targetId := dst) rfl rfl rfl rfl ⟨rfl,rfl⟩ issued ready.active.1 ran
  have physical := (NativeDomainOwners14.borrow_owner issued).2 x.place
  have old : a.u.read x.place = some rows := by
    simpa [a,NativeDomainOwners14.State.read,NativeDomainOwners14.State.slot,physical] using label.value
  refine ⟨⟨cloned,saved f ptr,arguments b src dst cloned.owner,ptr,14⟩,?_,front,
    reattach h (NativeJointHeap14.extend (s := withArena s a) pre step),rfl,?_,rfl,place,done.data,done.owner,
    (done.retained x.place label.resident).trans old,compose keep step,done.identity.trans counter,
    done.source,done.single single,NativeUseClone14.either_drop ready done single⟩
  · simpa [select,h.shared.storage.decoded,index,f] using walk
  · simp [saved]

end RegexRel.SourceMatch.Trust.NativeJointHandoff14
