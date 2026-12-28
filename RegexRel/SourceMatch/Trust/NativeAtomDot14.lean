module

public import RegexRel.SourceMatch.Trust.NativeDotExpr14
public import RegexRel.SourceMatch.Trust.NativeAtomClass14

/-! The dot arm consumes the configuration of the post-bump receiver.
Both flag values return through the same expression moves. The only
debit in this component concerns physical growth of the result Vec. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAtomDot14

open NativeClassScan14 (InputCell)
open NativeDotExpr14 (Value changed targets)
open NativeFrame14 (Region Stack setCell)
open NativeDomainOwners14 (State Returned)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence nextIndex)
open NativeHeapGuard14 (Valid)
open NativeDotCaller14 (bound)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def edges : List (Nat × String) :=
  [(56353,"    bb15: {"),
   (56354,"        _90 = no_retag copy ((*_1).3: &config::Config);"),
   (56355,"        _64 = copy ((*_90).0: config::Alphabet);"),
   (56356,"        _91 = no_retag copy ((*_1).3: &config::Config);"),
   (56357,"        _65 = copy ((*_91).4: bool);"),
   (56358,"        _63 = CharSet::any(move _64, move _65) -> [return: bb54, unwind unreachable];"),
   (56546,"    bb54: {"),
   (56547,"        _62 = ExprKind::CharSet(move _63);"),
   (56548,"        _66 = Span::new(copy _2, copy _11) -> [return: bb55, unwind unreachable];"),
   (56551,"    bb55: {"),
   (56552,"        _61 = Expr::new(move _62, move _66) -> [return: bb56, unwind unreachable];"),
   (56555,"    bb56: {"),
   (56556,"        _0 = Result::<Expr, FrontendError>::Ok(move _61);"),
   (56557,"        goto -> bb71;"),
   (56623,"    bb71: {"),
   (56624,"        return;")]

def rows := edges ++ NativeDotReturn14.rows ++ NativeDotSkip14.rows

def matchesRows (lines : List String) : Bool :=
  rows.all fun r => lines[r.1-1]? == some r.2

structure Image (raw : ByteArray) (manifest : String) where
  parser : NativeAtomClass14.Image raw manifest
  checked : matchesRows (NativeClassPinned14.lines parser.cls.parser) = true

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) := do
  let parser ← NativeAtomClass14.load raw manifest
  if yes : matchesRows (NativeClassPinned14.lines parser.cls.parser) = true then
    return ⟨parser,yes⟩
  else none

theorem captures (im : Image raw manifest) :
    ∀ edge, ∀ (_mem : edge ∈ rows),
      (NativeClassPinned14.lines im.parser.cls.parser)[edge.1-1]? = some edge.2 := by
  intro edge mem
  exact eq_of_beq (List.all_eq_true.mp im.checked edge mem)

def growth (im : Image raw manifest) : NativeDotReturn14.Image raw manifest :=
  ⟨im.parser.cls.parser.native.member.cleanup.update.calls,by
    apply List.all_eq_true.mpr
    intro e mem
    exact beq_iff_eq.mpr (captures im e (by simp [rows,mem]))⟩

structure Caller where
  cap : Nat
  f : Region
  stack : Stack Value
  u : State
  kept : List Place
  limit : Nat

structure ValidCaller (c : Caller) : Prop where
  fits : c.f.within c.cap
  slots : 92 ≤ c.f.slots
  vacant : ∀ j, ∀ (_mem : j ∈ 2 :: 11 :: targets), (c.stack (c.f.base+j)).value = none
  heap : Valid c.u.bytes c.u.owners c.kept
  fence : Fence c.u.bytes c.u.owners c.kept c.limit

def setup (c : Caller) (lo hi : Nat) : Stack Value :=
  setCell (setCell c.stack (c.f.base+2) (.initialized (.byte lo))) (c.f.base+11) (.initialized (.byte hi))

theorem prepared {c : Caller} (valid : ValidCaller c) (lo hi : Nat) :
    NativeDotExpr14.Ready c.cap c.f (setup c lo hi) lo hi := by
  refine ⟨valid.fits,Nat.le_trans (by decide : 67 ≤ 92) valid.slots,by simp [setup,setCell],
    by simp [setup,setCell],?_⟩
  intro j mem
  have clear := valid.vacant j (by simp [mem])
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h <;> subst j <;> simpa [setup,setCell] using clear

def frontier (limit : Nat) (mode : Alphabet) (skip : Bool) :=
  if skip then NativeDotDomain14.mark mode (nextIndex limit) else bound limit mode

def debit (skip : Bool) : Nat := if skip then 0 else 32

def draw (c : Caller) (mode : Alphabet) (skip : Bool) (funds : Nat) :
    Option NativeDotCaller14.Outcome :=
  if skip then
    let unused := NativeDotOperands14.storage 0
    (NativeEarlyDot14.run c.u (NativeDotDomain14.layout mode (nextIndex c.limit)) unused unused mode true).map
      (NativeDotCaller14.Outcome.returned funds)
  else NativeDotCaller14.run c.u c.kept c.limit mode funds

structure Paid (c : Caller) (mode : Alphabet) (skip : Bool) (ret : Returned) : Prop where
  block : ret.block = 8
  slot : ret.frame 0 = .initialized (.owned ret.result)
  value : ret.state.read ret.result = some (RustCharsetAlphabet.dotIntervals mode skip)
  heap : Valid ret.state.bytes ret.state.owners (ret.result :: c.kept)
  fence : Fence ret.state.bytes ret.state.owners (ret.result :: c.kept) (frontier c.limit mode skip)
  owned : NativeClassEntry14.Owned ret.state.owners ret.result
  fresh : ret.result ∉ c.kept
  future : NativeHistory14.Future c.u.owners ret.state.owners
  counter : ret.state.owners.nextId = c.u.owners.nextId + (if skip then 2 else 4)
  frame : ∀ p, ∀ (_mem : p ∈ c.kept), ret.state.owners.atAddress p.address = c.u.owners.atAddress p.address

theorem funded (im : Image raw manifest) {c : Caller} (valid : ValidCaller c)
    (mode : Alphabet) (skip : Bool) (funds : Nat) (enough : debit skip ≤ funds)
    (space : frontier c.limit mode skip < 2^63) :
    ∃ ret, draw c mode skip funds = some (.returned (funds-debit skip) ret) ∧ Paid c mode skip ret := by
  cases skip with
  | false =>
    rcases NativeDotCaller14.execute (growth im) (s := c.u) (mode := mode)
        valid.heap valid.fence space funds with denied | paid
    · exact False.elim (Nat.not_lt_of_ge enough denied.1)
    obtain ⟨_,ret,ran,h⟩ := paid
    exact ⟨ret,ran,h.block,h.slot,h.value,h.heap,h.fence,h.owned,h.fresh,h.future,h.counter,h.frame⟩
  | true =>
    let unused := NativeDotOperands14.storage 0
    obtain ⟨ret,ran,h⟩ := NativeDotSkip14.succeeds (s := c.u) (mode := mode)
      (index := nextIndex c.limit) unused unused valid.heap valid.fence
      (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _)
      (Nat.le_trans (Nat.le_of_lt space) (by decide : 2^63 ≤ 2^64))
    exact ⟨ret,by simp [draw,debit,← show unused = NativeDotOperands14.storage 0 from rfl,ran],
      h.atReturn,by rw [h.exactFrame]; rfl,h.value,h.domain.heap,h.domain.fence,
      h.domain.owned,h.fresh,h.domain.future,h.domain.counter,h.domain.slots⟩

end RegexRel.SourceMatch.Trust.NativeAtomDot14
