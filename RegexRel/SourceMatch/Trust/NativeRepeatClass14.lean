module

public import RegexRel.SourceMatch.Trust.NativeParserWire14

/-! Enter the bracket arm from repetition. Project the two arguments at
the class boundary, run the paid body, and publish only a normal return.
The physical cleanup result accompanies a propagated diagnostic. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatClass14

open NativeParserSite14 (Image receiver receiver_eq arguments arguments_eq)
open NativeParserStore14 (Physical Arena cls class_ready)
open NativeParserWire14 (Next Success resume abort)
open NativeParserFrame14 (classFrame repeatFrame classRoom VacantAbove)
open NativeParserStack14 (atomIn classIn)
open NativeParserTransfer14 (entry entry_eq descend descend_eq)
open NativeClassScan14 (InputCell)
open NativeClassReplay14 (Caller)
open NativeClassEnd14 (ReturnedClass view)
open NativeClassDeliver14 (Delivered)
open NativeClassOutcome14 (Reached)
open NativeClassSurvivors14 (Restored)
open NativeClassReserve14 (quick)
open NativeRepeatReturn14 (Checkpoint Expr)
open NativeAtomClass14 (dispatch)
open MirPaid14 (Meter Exec lift)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry currentOffset peek)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open ParserSites (Fault)

structure Call where
  stack : Physical
  cell : InputCell
  r : Ref
  start : Nat
  lo : Nat

inductive Result where
  | normal (next : Next Arena)
  | diagnostic (next : Checkpoint Ref Fault Arena)

variable (im : Image raw manifest) (b cap : Nat) (a : Arena)
  (m : Meter) (addr : Address) (owner : Nat) (s : Physical) (r : Ref)
  (cell : InputCell) (cursor : Cursor Policy)

def prepare : Option Call := do
  let t ← entry b cap s r
  let arg ← receiver b t
  let route ← dispatch im.atom.parser arg cell
  let frame ← descend b cap t route.byte
  let (arg,lo) ← arguments b frame
  return ⟨frame,route.cell,arg,route.start,lo⟩

def invoke (cut : Call) : Exec ReturnedClass :=
  NativeClassPinned14.run im.atom.parser.cls m addr cut.r cut.start owner cut.cell
    (cls a b cap cut.stack)

def hold (a : Arena) (d : Delivered) : Arena := ⟨d.out.state,d.result :: a.kept,d.limit⟩

def clean (a : Arena) (z : NativeClassAbort14.Result) : Arena := ⟨z.state,a.kept,z.limit⟩

def finish (cut : Call) : ReturnedClass → Option Result
  | .error e z => do
    guard (z.next = 76)
    let out ← abort im b cap cut.stack e (clean a z)
    return .diagnostic out
  | .ok last _ d => do
    guard (d.out.next = 76)
    let .initialized (.ok p lo hi) := d.out.stack (classFrame b).base | none
    guard (lo = cut.lo)
    let out ← resume im b cap cut.stack true ⟨p,lo,hi⟩ last (hold a d)
    return .normal out

/-- The same admitted prefix and first halt are retained. The extra
computation is pure and can only inspect an actual returned value. -/
def continueWith (f : α → Option β) (x : Exec α) : Exec β :=
  ⟨x.admitted,x.output.map (fun v => v.bind f)⟩

def run : Exec Result :=
  MirPaid14.bind (lift (prepare im b cap s r cell)) fun cut =>
    continueWith (finish im b cap a cut) (invoke im b cap a m addr owner cut)

def lo := currentOffset cursor.input cursor.pos

def stack := classIn b s r (lo cursor)

def entered : Call :=
  ⟨stack b s r cursor,updated cell cursor,r,cursor.pos,lo cursor⟩

def caller := cls a b cap (stack b s r cursor)

def rawRun := NativeAtomClass14.run im.atom.parser m addr r owner cell (caller b cap a s r cursor)

def span (stop : Nat) (d : Delivered) : Expr :=
  ⟨d.result,lo cursor,currentOffset cursor.input stop⟩

variable {b cap a s r cell cursor}

theorem prepare_eq (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[') :
    prepare im b cap s r cell = some (entered b s r cell cursor) ∧
    invoke im b cap a m addr owner (entered b s r cell cursor) =
      rawRun im b cap a m addr owner s r cell cursor := by
  obtain ⟨dispatchEq,_⟩ :=
    NativeAtomClass14.routed im.atom.parser r cell cursor live exclusive related width found bracket
  constructor
  · simp [prepare,entry_eq room fresh,receiver_eq,dispatchEq,descend_eq room fresh,
      arguments_eq,entered,stack,lo]
  · rw [rawRun,NativeAtomClass14.run,dispatchEq,MirPaid14.lift_some]
    rfl

theorem execution (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) :
    run im b cap a m addr owner s r cell =
      continueWith (finish im b cap a (entered b s r cell cursor))
        (rawRun im b cap a m addr owner s r cell cursor) ∧
    MirPaid14.bind (rawRun im b cap a m addr owner s r cell cursor) view =
      NativeClassParser14.reference im.atom.parser.cls.parser m addr r cursor.pos owner
        (updated cell cursor) cursor.config.alphabet ∧
    ∀ result, (rawRun im b cap a m addr owner s r cell cursor).output = .ok (some result) →
      Reached im.atom.parser.cls.parser m addr r cursor.pos owner (caller b cap a s r cursor)
        cursor.input cursor.config.alphabet result ∧ Restored (caller b cap a s r cursor) result := by
  obtain ⟨prepared,executed⟩ :=
    prepare_eq (a := a) im m addr owner room fresh live exclusive related width found bracket
  obtain ⟨ready,slots⟩ := class_ready s r (lo cursor) room valid
  refine ⟨?_,NativeAtomClass14.execute im.atom.parser m addr r owner cell
    (caller b cap a s r cursor) cursor ready slots live exclusive related width found bracket space⟩
  rw [run,prepared,MirPaid14.lift_some,executed]

end RegexRel.SourceMatch.Trust.NativeRepeatClass14
