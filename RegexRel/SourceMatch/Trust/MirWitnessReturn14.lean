module

public import RegexRel.SourceMatch.Trust.MirSourceCall14
public import RegexRel.SourceMatch.Trust.MirCursorAdmission14

/-! Witness::new's actual String borrow, dereference, chars iterator,
count and relation conversion, plus its terminal owner transfer.
Optimized MIR prints copy _1 for the owned String in the final
aggregate; this model retires the source only at that terminal return.
It does not make owned String a general Copy value. The Match closure's
terminal operand/constant call is treated separately for the same
reason. The standard-library String/iterator and allocation operations
are logical E3 contracts, not native memory-representation proofs. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirWitnessReturn14

open MirFrame14 MirSourceCall14
open MirBorrow14 (Cell Ref read handle push borrow release replace)

abbrev Usize := Fin (2^64)

structure Witness where
  word : String
  relation : String
  count : Usize
  owner : Nat
  generation : Nat
  deriving DecidableEq

inductive Value where
  | owner (id epoch : Nat)
  | relation (s : String)
  | stringRef (r : Ref)
  | slice (r : Ref)
  | chars (r : Ref)
  | count (n : Usize)
  | relationOwned (s : String)
  | witness (w : Witness)
  deriving DecidableEq

abbrev Locals := Frame Value
abbrev Memory := Cell String

def shared (r : Ref) : Bool := decide (r.loan.kind = .shared)

def copyable : Value → Bool
  | .relation _ | .count _ => true
  | .stringRef r | .slice r => shared r
  | _ => false

def entry (c : Memory) (rel : String) : Locals :=
  args [.owner c.owner c.epoch,.relation rel]

def borrowedFrame (c : Memory) (rel : String) : Locals :=
  put (entry c rel) 6 (some (.stringRef (handle c .shared)))

def afterDeref (c : Memory) (rel : String) : Locals :=
  put (put (borrowedFrame c rel) 6 none) 5 (some (.slice (handle c .shared)))

def afterChars (c : Memory) (rel : String) : Locals :=
  put (afterDeref c rel) 4 (some (.chars (handle c .shared)))

def afterCount (c : Memory) (rel : String) (n : Usize) : Locals :=
  put (put (afterChars c rel) 4 none) 3 (some (.count n))

def afterInto (c : Memory) (rel : String) (n : Usize) : Locals :=
  put (afterCount c rel n) 7 (some (.relationOwned rel))

def prep (c : Memory) (f : Locals) : Option (Memory × Locals) := do
  let .owner id epoch ← f 1 | none
  if id != c.owner || epoch != c.epoch then none else
    let (r,locked) ← borrow c .shared
    let g ← MirFrame14.init f 6 (.stringRef r)
    return (locked,g)

theorem prep_exact (c : Memory) (s rel : String) (contents : c.contents = some s)
    (free : c.loans = []) :
    prep c (entry c rel) = some (push c .shared,borrowedFrame c rel) := by
  simp [prep,entry,args,install,put,empty,borrow,contents,free,
    MirFrame14.init,borrowedFrame]

inductive Service where
  | deref | chars | count
  deriving DecidableEq

/-- A shared logical String owner is authoritative. The result of chars
retains the live reference, rather than a separately supplied sequence. -/
def applyService (op : Service) (c : Memory) (f : Locals) : Option (Memory × Value) := do
  match op, f 1 with
  | .deref,some (.stringRef r) =>
    if shared r then
      let _ ← read c r
      pure (c,.slice r)
    else none
  | .chars,some (.slice r) =>
    if shared r then
      let _ ← read c r
      pure (c,.chars r)
    else none
  | .count,some (.chars r) =>
    if shared r then
      let s ← read c r
      if h : s.toList.length < 2^64 then pure (c,.count ⟨s.toList.length,h⟩)
      else none
    else none
  | _,_ => none

inductive ServiceReturn : Service → Memory → Locals → Memory → Value → Prop where
  | deref {c r s} (live : read c r = some s) (legal : shared r = true) :
      ServiceReturn .deref c (args [.stringRef r]) c (.slice r)
  | chars {c r s} (live : read c r = some s) (legal : shared r = true) :
      ServiceReturn .chars c (args [.slice r]) c (.chars r)
  | count {c r s} (live : read c r = some s) (legal : shared r = true)
      (width : s.toList.length < 2^64) :
      ServiceReturn .count c (args [.chars r]) c (.count ⟨s.toList.length,width⟩)

theorem service_sound (op : Service) (c : Memory) (f : Locals) (d : Memory) (v : Value)
    (ran : ServiceReturn op c f d v) : applyService op c f = some (d,v) := by
  cases ran with
  | deref live legal => simp [applyService,args,install,put,live,legal]
  | chars live legal => simp [applyService,args,install,put,live,legal]
  | count live legal width =>
    simp [applyService,args,install,put,live,legal]
    simpa using width

theorem deref_call (c : Memory) (s rel : String) (contents : c.contents = some s) :
    let locked := push c .shared
    Call copyable (ServiceReturn .deref) locked (borrowedFrame c rel) [.move 6] 5
      locked (afterDeref c rel) := by
  dsimp only
  have rs : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans contents
  have ev : OperandRuns copyable (borrowedFrame c rel) [.move 6]
      [.stringRef (handle c .shared)] (put (borrowedFrame c rel) 6 none) :=
    .cons (.move (by simp [borrowedFrame])) (.nil _)
  exact .returned ev (.deref rs rfl) (by simp [borrowedFrame,entry,args,install,put,empty])

theorem chars_call (c : Memory) (s rel : String) (contents : c.contents = some s) :
    let locked := push c .shared
    Call copyable (ServiceReturn .chars) locked (afterDeref c rel) [.copy 5] 4
      locked (afterChars c rel) := by
  dsimp only
  have rs : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans contents
  have ev : OperandRuns copyable (afterDeref c rel) [.copy 5]
      [.slice (handle c .shared)] (afterDeref c rel) :=
    .cons (.copy (by simp [afterDeref]) rfl) (.nil _)
  exact .returned ev (.chars rs rfl) (by simp [afterDeref,borrowedFrame,entry,args,install,put,empty])

theorem count_call (c : Memory) (s rel : String) (contents : c.contents = some s)
    (width : s.toList.length < 2^64) :
    let locked := push c .shared
    Call copyable (ServiceReturn .count) locked (afterChars c rel) [.move 4] 3
      locked (afterCount c rel ⟨s.toList.length,width⟩) := by
  dsimp only
  have rs : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans contents
  have ev : OperandRuns copyable (afterChars c rel) [.move 4]
      [.chars (handle c .shared)] (put (afterChars c rel) 4 none) :=
    .cons (.move (by simp [afterChars])) (.nil _)
  exact .returned ev (.count rs rfl width)
    (by simp [afterChars,afterDeref,borrowedFrame,entry,args,install,put,empty])

def into (f : Locals) : Option Value := do
  let .relation s ← f 1 | none
  return .relationOwned s

inductive IntoReturn : Locals → Value → Prop where
  | returned (s : String) : IntoReturn (args [.relation s]) (.relationOwned s)

theorem into_sound (f : Locals) (v : Value) (ran : IntoReturn f v) : into f = some v := by
  cases ran; rfl

theorem into_call (c : Memory) (rel : String) (n : Usize) :
    PureCall copyable IntoReturn (afterCount c rel n) [.copy 2] 7 (afterInto c rel n) := by
  have ev : OperandRuns copyable (afterCount c rel n) [.copy 2] [.relation rel]
      (afterCount c rel n) :=
    .cons (.copy (by simp [afterCount,afterChars,afterDeref,borrowedFrame,entry,args,install,put]) rfl) (.nil _)
  exact .returned ev (.returned rel)
    (by simp [afterCount,afterChars,afterDeref,borrowedFrame,entry,args,install,put,empty])

/-- All four actual calls before the terminal witness aggregate. The
borrow is released after the iterator is consumed; the stale slice
local does not participate in any later operation. -/
def runPrefix (c : Memory) (f : Locals) : Option (Memory × Locals) := do
  let (d,g) ← prep c f
  let .stringRef r ← g 6 | none
  let (d,h) ← MirEffect14.call copyable (applyService .deref) d g [.move 6] 5
  let (d,i) ← MirEffect14.call copyable (applyService .chars) d h [.copy 5] 4
  let (d,j) ← MirEffect14.call copyable (applyService .count) d i [.move 4] 3
  let closed ← release d r
  let k ← MirFrame14.call copyable into j [.copy 2] 7
  return (closed,k)

theorem prefix_exact (c : Memory) (s rel : String) (contents : c.contents = some s)
    (free : c.loans = []) (width : s.toList.length < 2^64) :
    runPrefix c (entry c rel) =
      some ({c with next := c.next+1},afterInto c rel ⟨s.toList.length,width⟩) := by
  unfold runPrefix
  rw [prep_exact c s rel contents free]
  have readArg : (borrowedFrame c rel) 6 = some (.stringRef (handle c .shared)) := by simp [borrowedFrame]
  have d := effect_sound copyable (applyService .deref) (ServiceReturn .deref) (service_sound .deref)
    (deref_call c s rel contents)
  have h := effect_sound copyable (applyService .chars) (ServiceReturn .chars) (service_sound .chars)
    (chars_call c s rel contents)
  have i := effect_sound copyable (applyService .count) (ServiceReturn .count) (service_sound .count)
    (count_call c s rel contents width)
  have j := pure_sound copyable into IntoReturn into_sound
    (into_call c rel ⟨s.toList.length,width⟩)
  simp [readArg,d,h,i,j,MirBorrow14.child_release]

/-- The optimized terminal copy of the owned input becomes the witness
owner. It consumes the original owner cell only after all loans ended;
the source slot is retired. The relation local is moved, count copied. -/
def terminal (c : Memory) (f : Locals) : Option (Memory × Locals) := do
  let .owner id epoch ← f 1 | none
  if id != c.owner || epoch != c.epoch then none else
    let s ← c.contents
    let (.relationOwned rel,g) ← fetch copyable f (.move 7) | none
    let (.count n,g) ← fetch copyable g (.copy 3) | none
    let dead ← replace c none
    let result ← MirFrame14.init (put g 1 none) 0 (.witness ⟨s,rel,n,id,epoch⟩)
    return (dead,result)

def finished (c : Memory) : Memory := {c with epoch := c.epoch+1,next := c.next+1,contents := none}

def witnessFrame (c : Memory) (s rel : String) (n : Usize) : Locals :=
  put (put (put (afterInto c rel n) 7 none) 1 none) 0 (.some (.witness ⟨s,rel,n,c.owner,c.epoch⟩))

theorem terminal_exact (c : Memory) (s rel : String) (n : Usize)
    (contents : c.contents = some s) (free : c.loans = []) :
    terminal {c with next := c.next+1} (afterInto c rel n) =
      some (finished c,witnessFrame c s rel n) := by
  simp [terminal,afterInto,afterCount,afterChars,afterDeref,borrowedFrame,entry,args,install,
    put,empty,fetch,copyable,replace,contents,free,MirFrame14.init,finished,witnessFrame]

def body (c : Memory) (f : Locals) : Option (Memory × Locals) := do
  let (d,g) ← runPrefix c f
  terminal d g

theorem body_exact (c : Memory) (s rel : String) (contents : c.contents = some s)
    (free : c.loans = []) (width : s.toList.length < 2^64) :
    body c (entry c rel) = some (finished c,witnessFrame c s rel ⟨s.toList.length,width⟩) := by
  rw [body,prefix_exact c s rel contents free width]
  exact terminal_exact c s rel _ contents free

theorem result_local (c : Memory) (s rel : String) (n : Usize) :
    let f := witnessFrame c s rel n
    f 0 = some (.witness ⟨s,rel,n,c.owner,c.epoch⟩) ∧ f 1 = none ∧ f 7 = none :=
  ⟨by simp [witnessFrame],by simp [witnessFrame],by simp [witnessFrame]⟩

theorem owner_not_copyable (c : Memory) (rel : String) :
    fetch copyable (entry c rel) (.copy 1) = none := by simp [entry,args,install,put,fetch,copyable]

theorem count_exact (c : Memory) (s rel : String) (contents : c.contents = some s)
    (free : c.loans = []) (width : s.toList.length < 2^64) :
    ∃ d f w, body c (entry c rel) = some (d,f) ∧ f 0 = some (.witness w) ∧
      w.word = s ∧ w.relation = rel ∧ w.count.val = s.toList.length ∧ d.contents = none :=
  ⟨finished c,witnessFrame c s rel _,⟨s,rel,⟨s.toList.length,width⟩,c.owner,c.epoch⟩,
    body_exact c s rel contents free width,(result_local _ _ _ _).1,rfl,rfl,rfl,rfl⟩

def exec (c : Memory) (f : Locals) : Option (Memory × Value) := do
  let (d,g) ← body c f
  let v ← g 0
  return (d,v)

/-- Match report closure's operand is the actual owning String in _2.
The final call uses an optimized terminal COPY plus a constant argument.
The source is retired at this return; this is not a general Copy rule. -/
def closure (c : Memory) (f : Locals) : Option (Memory × Locals) := do
  let .owner id epoch ← f 2 | none
  let (d,v) ← exec c (args [.owner id epoch,.relation "in_language"])
  let g ← MirFrame14.init (put f 2 none) 0 v
  return (d,g)

theorem closure_exact (c : Memory) (f : Locals) (s : String)
    (contents : c.contents = some s) (free : c.loans = []) (width : s.toList.length < 2^64)
    (receiver : f 2 = some (.owner c.owner c.epoch)) (vacant : f 0 = none) :
    closure c f = some (finished c,put (put f 2 none) 0
      (.some (.witness ⟨s,"in_language",⟨s.toList.length,width⟩,c.owner,c.epoch⟩))) := by
  have e : exec c (entry c "in_language") =
      some (finished c,.witness ⟨s,"in_language",⟨s.toList.length,width⟩,c.owner,c.epoch⟩) := by
    simp [exec,body_exact c s "in_language" contents free width,witnessFrame]
  have eq : args [.owner c.owner c.epoch,.relation "in_language"] = entry c "in_language" := rfl
  simp [closure,receiver,eq,e,MirFrame14.init,put,vacant]

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)

def witnessTemplate : Template := ⟨PublicPin.pin64521,[
  (["_6 = &_1;"],"_5 = <std::string::String as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"),
  ([],"_4 = core::str::<impl str>::chars(copy _5) -> [return: bb2, unwind unreachable];"),
  ([],"_3 = <Chars<'_> as Iterator>::count(move _4) -> [return: bb3, unwind unreachable];"),
  ([],"_7 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb4, unwind unreachable];"),
  (["_0 = Witness { value: copy _1, relation: move _7, codepoints: copy _3 };"],"return;")]⟩

def closureTemplate : Template := ⟨PublicPin.pin15365,[
  ([],"_0 = Witness::new::<&str>(copy _2, const report::relation::IN_LANGUAGE) -> [return: bb1, unwind unreachable];"),
  ([],"return;")]⟩

def templates : List Template := [witnessTemplate,closureTemplate]

def constantLine : String := "const IN_LANGUAGE: &str = const \"in_language\";"

structure Image (rows : List String) : Type where
  checked : templates.all (check rows) = true
  constantChecked : rows[64024]? = some constantLine

def load (rows : List String) : Option (Image rows) :=
  if h : templates.all (check rows) = true ∧ rows[64024]? = some constantLine then
    some ⟨h.1,h.2⟩ else none

theorem Image.bound (im : Image rows) (t : Template) (member : t ∈ templates) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.checked t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.witness_execution (im : Image rows) (c : Memory) (s rel : String)
    (contents : c.contents = some s) (free : c.loans = []) (width : s.toList.length < 2^64) :
    BoundTemplate rows witnessTemplate ∧
    body c (entry c rel) = some (finished c,witnessFrame c s rel ⟨s.toList.length,width⟩) :=
  ⟨im.bound witnessTemplate (by simp [templates]),body_exact c s rel contents free width⟩

theorem Image.closure_execution (im : Image rows) (c : Memory) (f : Locals) (s : String)
    (contents : c.contents = some s) (free : c.loans = []) (width : s.toList.length < 2^64)
    (receiver : f 2 = some (.owner c.owner c.epoch)) (vacant : f 0 = none) :
    BoundTemplate rows witnessTemplate ∧ BoundTemplate rows closureTemplate ∧
    rows[64024]? = some constantLine ∧
    closure c f = some (finished c,put (put f 2 none) 0
      (.some (.witness ⟨s,"in_language",⟨s.toList.length,width⟩,c.owner,c.epoch⟩))) :=
  ⟨im.bound witnessTemplate (by simp [templates]),im.bound closureTemplate (by simp [templates]),im.constantChecked,
    closure_exact c f s contents free width receiver vacant⟩

end RegexRel.SourceMatch.Trust.MirWitnessReturn14
