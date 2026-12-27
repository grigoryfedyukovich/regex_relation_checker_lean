module

public import RegexRel.SourceMatch.Trust.MirSourceCall14
public import RegexRel.SourceMatch.Trust.MirBump14
public import RegexRel.SourceMatch.Trust.MirInterval14

/-! Instantiate the shared source-call relation on two already reached
first-party sites: Parser::bump's reborrowed peek and Interval::new's
two moved char-to-u32 temporaries. These are scoped rules for the
admitted frames, not universal native ABI or memory-validity claims. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSourceParserCall14

open MirFrame14 MirSourceCall14
open MirBorrow14 (Cell Ref Kind read handle push reborrowShared release)
open MirCursor14 (Cursor Locals Value peekArgs peekBody)
open RustParserStream (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Independent scoped return rule for the parser's shared receiver.
The entry is selected from the current owner and the current position. -/
inductive PeekReturn (c : Cell (Cursor cfg)) : Locals cfg → Value cfg → Prop where
  | returned {r s} (live : read c r = some s) (shared : r.loan.kind = .shared) :
      PeekReturn c (peekArgs r) (.optionalEntry s.entries[s.pos]?)

theorem peek_sound (c : Cell (Cursor cfg)) (f : Locals cfg) (v : Value cfg)
    (ran : PeekReturn c f v) : peekBody c f = some v := by
  cases ran with
  | returned live shared => exact MirCursor14.peek_exact _ _ _ live shared

def PeekMemory (before : Cell (Cursor cfg)) (f : Locals cfg)
    (after : Cell (Cursor cfg)) (v : Value cfg) : Prop :=
  after = before ∧ PeekReturn before f v

def peekExec (before : Cell (Cursor cfg)) (f : Locals cfg) :
    Option (Cell (Cursor cfg) × Value cfg) :=
  (peekBody before f).map (fun v => (before,v))

theorem peek_memory_sound (before : Cell (Cursor cfg)) (f : Locals cfg)
    (after : Cell (Cursor cfg)) (v : Value cfg) (ran : PeekMemory before f after v) :
    peekExec before f = some (after,v) := by
  rcases ran with ⟨rfl,body⟩
  simp [peekExec,peek_sound _ _ _ body]

def bumpFrame (r child : Ref) : Locals cfg :=
  put (MirBump14.parentArgs r) 2 (some (.parserRef child))

/-- The actual bump call in bb0 moves the fresh loan from _2 into the
callee's _1. It returns the actual entry to _0 without modifying the
loaned logical cell. -/
theorem bump_call (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) :
    let child := handle c .shared
    let locked := push c .shared
    Call MirCursor14.copyable PeekMemory locked (bumpFrame (cfg := cfg) r child)
      [.move 2] 0 locked (MirBump14.afterPeek r s.entries[s.pos]?) := by
  dsimp only
  let child := handle c .shared
  let locked := push c .shared
  let f := bumpFrame (cfg := cfg) r child
  have content : c.contents = some s := by
    unfold MirBorrow14.read at live
    split at live <;> simp_all
  have childLive : read locked child = some s :=
    (MirBorrow14.read_new c .shared).trans content
  have readArg : f 2 = some (.parserRef child) := by simp [f,bumpFrame]
  have evaluated : OperandRuns MirCursor14.copyable f [.move 2] [.parserRef child] (put f 2 none) :=
    .cons (.move readArg) (.nil _)
  have vacant : put f 2 none 0 = none := by
    simp [f,bumpFrame,MirBump14.parentArgs,args,install,put,empty]
  have reached : PeekMemory locked (args [.parserRef child]) locked
      (.optionalEntry s.entries[s.pos]?) := ⟨rfl,.returned childLive rfl⟩
  have ran := Call.returned evaluated reached vacant
  have eq : put (put f 2 none) 0 (some (.optionalEntry s.entries[s.pos]?)) =
      (MirBump14.afterPeek r s.entries[s.pos]? : Locals cfg) := by
    funext j
    by_cases zero : j = 0 <;> by_cases two : j = 2 <;>
      simp [f,bumpFrame,MirBump14.afterPeek,put,zero,two]
  rw [eq] at ran
  exact ran

theorem bump_executable_prefix (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) :
    let child := handle c .shared
    let locked := push c .shared
    let f := bumpFrame (cfg := cfg) r child
    let g := MirBump14.afterPeek r s.entries[s.pos]?
    reborrowShared c r = some (child,locked) ∧
      init (MirBump14.parentArgs r) 2 (.parserRef child) = some f ∧
      Call MirCursor14.copyable PeekMemory locked f [.move 2] 0 locked g ∧
      MirEffect14.call MirCursor14.copyable peekExec locked f [.move 2] 0 = some (locked,g) ∧
      release locked child = some {c with next := c.next+1} ∧
      MirBump14.startCall c (MirBump14.parentArgs r) = some ({c with next := c.next+1},g) := by
  dsimp only
  have active : MirBorrow14.active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have contents : c.contents = some s := by simpa [MirBorrow14.read,active] using live
  have ran := bump_call c r s live
  exact ⟨by simp [reborrowShared,active,contents],by simp [MirBump14.parentArgs,args,install,put,empty,init,bumpFrame],
    ran,effect_sound MirCursor14.copyable peekExec PeekMemory peek_memory_sound ran,
    MirBorrow14.child_release c .shared,MirBump14.prefix_exact c r s live exclusive⟩

/-- Independent normal-return rule for the actual ordered u32 arguments.
The panic branch does not construct an interval. -/
inductive IntervalReturn : Frame MirInterval14.Value → MirInterval14.Value → Prop where
  | returned {lo hi : MirInterval14.U32} (ordered : lo.val ≤ hi.val) :
      IntervalReturn (MirInterval14.entry lo hi) (.interval lo hi)

theorem interval_sound (f : Frame MirInterval14.Value) (v : MirInterval14.Value)
    (ran : IntervalReturn f v) : MirInterval14.result f = some v := by
  cases ran with
  | returned ordered => simp [MirInterval14.return_exact,ordered]

def intervalFrame (lo hi : Scalar) : Frame MirInterval14.Value :=
  put (put (MirInterval14.charEntry lo hi) 6 (some (.word (MirInterval14.scalarWord lo))))
    7 (some (.word (MirInterval14.scalarWord hi)))

theorem interval_casts (lo hi : Scalar) :
    MirInterval14.charCasts (MirInterval14.charEntry lo hi) = some (intervalFrame lo hi) := by
  simp [MirInterval14.charCasts,MirInterval14.instructions,MirInterval14.Instr.exec,
    MirInterval14.readScalar,fetch,MirInterval14.copyable,MirFrame14.init,
    intervalFrame,MirInterval14.charEntry,args,install,put,empty]

/-- Both cast locals are moved, not re-created by the callee. The common
source-call derivation returns the same ordered interval into local _5. -/
theorem interval_call (lo hi : Scalar) (ordered : lo.val ≤ hi.val) :
    PureCall MirInterval14.copyable IntervalReturn (intervalFrame lo hi)
      [.move 6,.move 7] 5 (MirInterval14.callFrame lo hi) := by
  let f := intervalFrame lo hi
  let middle := put (put f 6 none) 7 none
  have first : f 6 = some (.word (MirInterval14.scalarWord lo)) := by simp [f,intervalFrame]
  have second : put f 6 none 7 = some (.word (MirInterval14.scalarWord hi)) := by simp [f,intervalFrame]
  have ran : OperandRuns MirInterval14.copyable f [.move 6,.move 7]
      [.word (MirInterval14.scalarWord lo),.word (MirInterval14.scalarWord hi)] middle :=
    .cons (.move first) (.cons (.move second) (.nil _))
  have vacant : middle 5 = none := by
    simp [middle,f,intervalFrame,MirInterval14.charEntry,args,install,put,empty]
  have body : IntervalReturn (args [.word (MirInterval14.scalarWord lo),.word (MirInterval14.scalarWord hi)])
      (.interval (MirInterval14.scalarWord lo) (MirInterval14.scalarWord hi)) :=
    .returned ordered
  have transfer : PureCall MirInterval14.copyable IntervalReturn f [.move 6,.move 7] 5
      (put middle 5 (some (.interval (MirInterval14.scalarWord lo) (MirInterval14.scalarWord hi)))) :=
    .returned ran body vacant
  have eq : put middle 5 (some (.interval (MirInterval14.scalarWord lo) (MirInterval14.scalarWord hi))) =
      MirInterval14.callFrame lo hi := by
    funext j
    by_cases five : j = 5 <;> by_cases six : j = 6 <;> by_cases seven : j = 7 <;>
      simp [middle,f,intervalFrame,MirInterval14.callFrame,put,five,six,seven]
  rw [eq] at transfer
  exact transfer

theorem interval_executable (lo hi : Scalar) (ordered : lo.val ≤ hi.val) :
    MirInterval14.fromCall (MirInterval14.charEntry lo hi) = some (MirInterval14.callFrame lo hi) := by
  unfold MirInterval14.fromCall MirInterval14.childCall
  rw [interval_casts]
  exact pure_sound MirInterval14.copyable MirInterval14.result IntervalReturn interval_sound
    (interval_call lo hi ordered)

end RegexRel.SourceMatch.Trust.MirSourceParserCall14
