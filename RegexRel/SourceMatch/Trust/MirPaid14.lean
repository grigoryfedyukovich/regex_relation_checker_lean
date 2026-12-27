module

public import RegexRel.SourceMatch.Trust.Journal
public import RegexRel.SourceMatch.Trust.MirSequence14
public import RegexRel.SourceMatch.Trust.MirExprFinalize14

/-! The typed local machine now issues selected allocation requests *before*
the corresponding typed operation. A failed resource request is distinct
from a defensive missing local or reference, and suppresses the remaining
continuation. No completed grammar trace is inspected by this interpreter.

The slot counts are logical initialized-element/box requests under the
existing ParserAllocation contract; physical Vec capacity and raw pointer
layout are still the external E3/E4 contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaid14

open Journal (Receipt Context Halt issue)
open ParserAllocation (Site)
open ParserClassTimeline (Cut denied)
open MirFrame14
open MirBorrow14 (Cell Ref fresh borrow read)
open MirCursor14 (Cursor Value)
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)

abbrev Exec (α : Type) := Receipt (Option α)

def pure (x : α) : Exec α := Receipt.pure (some x)

def lift (x : Option α) : Exec α := Receipt.pure x

def bind (x : Exec α) (f : α → Exec β) : Exec β :=
  x.bind fun value => match value with
    | none => lift none
    | some y => f y

instance : Monad Exec where
  pure := pure
  bind := bind

@[simp] theorem lift_none (f : α → Exec β) :
    bind (lift none) f = lift none := rfl

@[simp] theorem lift_some (x : α) (f : α → Exec β) :
    bind (lift (some x)) f = f x := by
  cases h : f x; simp [bind,lift,Receipt.pure,Receipt.bind,Receipt.prepend,h]

@[simp] theorem pure_bind (x : α) (f : α → Exec β) :
    bind (pure x) f = f x := lift_some x f

theorem denied_bind (paid : List Cut) (h : Halt) (f : α → Exec β) :
    bind ⟨paid,.error h⟩ f = ⟨paid,.error h⟩ := rfl

theorem bind_prepend (xs : List Cut) (x : Exec α) (f : α → Exec β) :
    bind (x.prepend xs) f = (bind x f).prepend xs := by
  rcases x with ⟨paid,out⟩
  cases out with
  | error h => rfl
  | ok value =>
    cases value <;> simp [bind,Receipt.bind,Receipt.prepend,lift,List.append_assoc]

structure Meter where
  limits : Site → Nat
  bytes : Nat
  parents : List Context

def Meter.fails (m : Meter) := denied m.limits m.bytes

def charge (m : Meter) (site : Site) (slots : Nat) (k : Unit → Exec α) : Exec α :=
  issue m.fails m.parents (.parser ⟨site,slots⟩) k

theorem charge_stop (m : Meter) (site : Site) (slots : Nat) (k : Unit → Exec α)
    (short : m.limits site < slots) :
    charge m site slots k =
      ⟨[],.error ⟨.parser ⟨site,slots⟩,Journal.context (.parser ⟨site,slots⟩) :: m.parents⟩⟩ := by
  simp [charge,issue,Meter.fails,denied,short]

theorem charge_paid (m : Meter) (site : Site) (slots : Nat) (k : Unit → Exec α)
    (fits : slots ≤ m.limits site) :
    charge m site slots k = (k ()).prepend [.parser ⟨site,slots⟩] := by
  simp [charge,issue,Meter.fails,denied,Nat.not_lt.mpr fits]

/-- The actual moved iterator local is the source of the requested slots.
Only the paid continuation can call collectIndices and initialize _3. -/
def collectFrame (m : Meter) (g : MirCursor14.Locals cfg) : Exec (MirCursor14.Locals cfg) :=
  match g 4 with
  | some (.iterator items) =>
    charge m .cursorCollect items.length fun _ =>
      lift (call MirCursor14.copyable MirCursor14.collectIndices g [.move 4] 3)
  | _ => lift none

theorem collect_frame_stop (m : Meter) (g : MirCursor14.Locals cfg) (items : List RustParserStream.Entry)
    (arg : g 4 = some (.iterator items)) (short : m.limits .cursorCollect < items.length) :
    collectFrame m g =
      ⟨[],.error ⟨.parser ⟨.cursorCollect,items.length⟩,.cursor :: m.parents⟩⟩ := by
  rw [collectFrame,arg]
  exact charge_stop _ _ _ _ short

theorem collect_frame_paid (m : Meter) (g : MirCursor14.Locals cfg) (items : List RustParserStream.Entry)
    (arg : g 4 = some (.iterator items)) (fits : items.length ≤ m.limits .cursorCollect) :
    collectFrame m g =
      (lift (call MirCursor14.copyable MirCursor14.collectIndices g [.move 4] 3)).prepend
        [.parser ⟨.cursorCollect,items.length⟩] := by
  rw [collectFrame,arg]
  exact charge_paid _ _ _ _ fits

theorem collect_frame_result (m : Meter) (g : MirCursor14.Locals cfg) (items : List RustParserStream.Entry)
    (arg : g 4 = some (.iterator items)) (vacant : g 3 = none)
    (fits : items.length ≤ m.limits .cursorCollect) :
    collectFrame m g =
      ⟨[.parser ⟨.cursorCollect,items.length⟩],
        .ok (some (put (put g 4 none) 3 (some (.vector items))))⟩ := by
  rw [collect_frame_paid _ _ _ arg fits]
  simp [call,collect,fetch,arg,MirCursor14.collectIndices,args,install,init,put,vacant,lift,Receipt.prepend,Receipt.pure]

def newBody (m : Meter) (f : MirCursor14.Locals cfg) : Exec (Value cfg) := do
  let g ← lift (call MirCursor14.copyable MirCursor14.charIndices f [.copy 1] 4)
  let h ← collectFrame m g
  lift do
    let j ← MirCursor14.assemble h
    let (ret,_) ← fetch MirCursor14.copyable j (.move 0)
    return ret

private theorem indices_len (offset : Nat) (cs : List Char) :
    (RustParserStream.charIndicesFrom offset cs).length = cs.length := by
  induction cs generalizing offset with
  | nil => rfl
  | cons c cs ih => simp [RustParserStream.charIndicesFrom,ih]

theorem cursor_collect_count (text : String) :
    (RustParserStream.charIndices text).length = text.toList.length := by
  simp [RustParserStream.charIndices,indices_len]

def newCut (text : String) : Cut := .parser ⟨.cursorCollect,text.toList.length⟩

theorem new_result (m : Meter) (text : String) (config : cfg) :
    newBody m (MirCursor14.createArgs text config) =
      if m.limits .cursorCollect < text.toList.length then
        ⟨[],.error ⟨newCut text,.cursor :: m.parents⟩⟩
      else ⟨[newCut text],.ok (some (.parser (MirCursor14.initial text config)))⟩ := by
  let f := MirCursor14.createArgs text config
  let items := RustParserStream.charIndices text
  let g := put f 4 (some (.iterator items))
  have first : call MirCursor14.copyable MirCursor14.charIndices f [.copy 1] 4 = some g := by
    simp [f,g,items,MirCursor14.createArgs,call,collect,fetch,MirCursor14.copyable,MirCursor14.charIndices,
      args,install,put,init,empty]
  have arg : g 4 = some (.iterator items) := by simp [g]
  have vacant : g 3 = none := by simp [g,f,MirCursor14.createArgs,args,install,put,empty]
  have count : items.length = text.toList.length := cursor_collect_count text
  unfold newBody
  change bind (lift (call MirCursor14.copyable MirCursor14.charIndices f [.copy 1] 4)) (fun g =>
    bind (collectFrame m g) (fun h => lift (do
      let j ← MirCursor14.assemble h
      let (ret,_) ← fetch MirCursor14.copyable j (.move 0)
      return ret))) = _
  rw [first,lift_some]
  by_cases short : m.limits .cursorCollect < text.toList.length
  · rw [if_pos short,collect_frame_stop m g items arg (by simpa [count] using short),denied_bind,count]
    rfl
  · rw [if_neg short,collect_frame_result m g items arg vacant (by simpa [count] using Nat.le_of_not_gt short)]
    simp only [bind,Receipt.bind]
    simp [f,g,items,MirCursor14.createArgs,MirCursor14.assemble,fetch,MirCursor14.copyable,
      args,install,put,init,empty,MirCursor14.initial,lift,Receipt.pure,Receipt.prepend,newCut,count]

theorem new_denial (m : Meter) (text : String) (config : cfg)
    (short : m.limits .cursorCollect < text.toList.length) (k : Value cfg → Exec α) :
    bind (newBody m (MirCursor14.createArgs text config)) k =
      ⟨[],.error ⟨newCut text,.cursor :: m.parents⟩⟩ := by
  rw [new_result,if_pos short,denied_bind]

theorem new_paid (m : Meter) (text : String) (config : cfg)
    (fits : text.toList.length ≤ m.limits .cursorCollect) :
    newBody m (MirCursor14.createArgs text config) =
      (lift (MirCursor14.newBody (MirCursor14.createArgs text config))).prepend [newCut text] := by
  rw [new_result,if_neg (Nat.not_lt.mpr fits),MirCursor14.new_exact]
  rfl

/-- Reservation of the uninitialized one-element alternation seed, which
is issued before parse_concat. The payload is initialized only after
that actual call returns. This is a logical owner, not a physical box. -/
structure Seed where
  owner : Nat
  live : Bool
  payload : Option Expr

def vacantSeed (owner : Nat) : Seed := ⟨owner,true,none⟩
def retireSeed (s : Seed) : Seed := {s with live := false,payload := none}
def fillSeed (s : Seed) (x : Expr) : Option Seed :=
  if s.live && s.payload.isNone then some {s with payload := some x} else none

def moveSeed (s : Seed) : Option (Seed × MirExprVector14.Vec) := do
  guard s.live
  let x ← s.payload
  return (retireSeed s,fresh (s.owner+1) [x])

def seed (m : Meter) (owner : Nat) : Exec Seed :=
  charge m .alternateSeed 1 (fun _ => pure (vacantSeed owner))

theorem seed_stop (m : Meter) (owner : Nat) (short : m.limits .alternateSeed = 0) :
    seed m owner = ⟨[],.error ⟨.parser ⟨.alternateSeed,1⟩,.alternate :: m.parents⟩⟩ := by
  exact charge_stop _ _ _ _ (by omega)

theorem seed_paid (m : Meter) (owner : Nat) (fits : 1 ≤ m.limits .alternateSeed) :
    seed m owner = ⟨[.parser ⟨.alternateSeed,1⟩],.ok (some (vacantSeed owner))⟩ :=
  charge_paid _ _ _ _ fits

theorem fill_move_seed (owner : Nat) (x : Expr) :
    (fillSeed (vacantSeed owner) x).bind moveSeed =
      some (retireSeed (vacantSeed owner),fresh (owner+1) [x]) := rfl

theorem uninitialized_seed_refused (owner : Nat) : moveSeed (vacantSeed owner) = none := rfl

theorem moved_seed_refused (s : Seed) : moveSeed (retireSeed s) = none := rfl

theorem seed_double_fill (owner : Nat) (x y : Expr) :
    (fillSeed (vacantSeed owner) x).bind (fun s => fillSeed s y) = none := rfl

/-- Return the current logical vector's actual initialized count. A stale
or borrowed vector cannot issue a successful append. -/
def append (m : Meter) (site : Site) (v : MirExprVector14.Vec) (x : Expr) :
    Exec MirExprVector14.Vec :=
  if v.loans.isEmpty then
    match v.contents with
    | none => lift none
    | some xs => charge m site (xs.length+1) fun _ =>
        lift (MirVectorLoans14.append v x)
  else lift none

theorem append_stop (m : Meter) (site : Site) (v : MirExprVector14.Vec)
    (xs : List Expr) (x : Expr) (free : v.loans = []) (items : v.contents = some xs)
    (short : m.limits site ≤ xs.length) :
    append m site v x =
      ⟨[],.error ⟨.parser ⟨site,xs.length+1⟩,Journal.context (.parser ⟨site,xs.length+1⟩) :: m.parents⟩⟩ := by
  simp only [append,free,List.isEmpty_nil,↓reduceIte,items]
  exact charge_stop _ _ _ _ (by omega)

theorem append_paid (m : Meter) (site : Site) (v : MirExprVector14.Vec)
    (xs : List Expr) (x : Expr) (free : v.loans = []) (items : v.contents = some xs)
    (fits : xs.length < m.limits site) :
    append m site v x =
      ⟨[.parser ⟨site,xs.length+1⟩],.ok (some (MirVectorLoans14.appended v xs x))⟩ := by
  simp only [append,free,List.isEmpty_nil,↓reduceIte,items]
  rw [charge_paid _ _ _ _ (by omega),MirVectorLoans14.append_exact v xs x free items]
  rfl

theorem append_borrowed (m : Meter) (site : Site) (v : MirExprVector14.Vec)
    (x : Expr) (k : MirBorrow14.Kind) :
    append m site (MirBorrow14.push v k) x = lift none := rfl

theorem append_moved (m : Meter) (site : Site) (v : MirExprVector14.Vec)
    (x : Expr) : append m site (MirVectorLoans14.moved v) x = lift none := by
  simp [append,MirVectorLoans14.moved,lift]

end RegexRel.SourceMatch.Trust.MirPaid14
