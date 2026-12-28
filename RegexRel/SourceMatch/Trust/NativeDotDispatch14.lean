module

public import RegexRel.SourceMatch.Trust.NativeAtomDot14

/-! One dot atom, from the actual typed bump to bb71 or the first
unfunded growth request. The alphabet and flag are projections of the
same parser configuration. The caller supplies no decoded intervals,
output address, span, or branch selection. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotDispatch14

open NativeClassScan14 (InputCell)
open NativeAtomDot14 (Image Caller ValidCaller Paid setup draw debit frontier growth)
open NativeDotExpr14 (Value changed)
open NativeFrame14 (Stack)
open NativeDomainOwners14 (Returned)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

structure Call where
  cell : InputCell
  mode : Alphabet
  skip : Bool
  lo : Nat
  hi : Nat

inductive Output where
  | denied (cell : InputCell) (cost : Nat) (live : NativeDotGrowth14.Prepared)
  | done (cell : InputCell) (remaining : Nat) (ret : Returned) (stack : Stack Value) (next : Nat)

variable (im : Image raw manifest) (r : Ref) (cell : InputCell) (s : Cursor Policy)
  (c : Caller) (funds : Nat)

def enter : Option Call := do
  let bumped ← MirAtomDispatch14.route im.parser.atom cell r
  let site ← bumped.reached
  guard (site.dest = 15)
  let after ← read bumped.cell r
  return ⟨bumped.cell,after.config.alphabet,after.config.dotMatchesNewline,
    site.item.offset,site.item.offset+site.item.character.utf8Size⟩

def run : Option Output := do
  let call ← enter im r cell
  match ← draw c call.mode call.skip funds with
  | .denied n p => return .denied call.cell n p
  | .returned rest ret =>
    let stack ← NativeDotExpr14.run c.cap c.f (setup c call.lo call.hi) ret
    return .done call.cell rest ret stack 71

theorem inputs (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek s.input s.pos = some e) (dot : e.character = '.') :
    enter im r cell = some ⟨updated cell s,s.config.alphabet,s.config.dotMatchesNewline,
      currentOffset s.input s.pos,currentOffset s.input (s.pos+1)⟩ ∧
    read (updated cell s) r = some {s with pos := s.pos+1} ∧
    currentOffset s.input s.pos + 1 = currentOffset s.input (s.pos+1) ∧
    currentOffset s.input (s.pos+1) < 2^64 := by
  obtain ⟨bumped,_,offset,stop,_⟩ := RustParserStream.bump_success _ _ _ found
  rw [dot,show '.'.utf8Size = 1 by decide,offset] at stop
  have after : read (updated cell s) r = some {s with pos := s.pos+1} := by
    simpa [advance,bumped] using MirCursorModel14.read_updated cell r s live
  refine ⟨?_,after,stop.symm,(RustParserStream.offset_bounded _ _).trans_lt width⟩
  unfold enter
  rw [MirAtomDispatch14.route_exact im.parser.atom cell r s live exclusive related width,found]
  simp [dot,AtomDispatch13.destination,after,offset,stop,show '.'.utf8Size = 1 by decide]

def short : Prop :=
  s.config.dotMatchesNewline = false ∧ funds < 32 ∧
  ∃ p before, NativeDotCaller14.Prefix c.u c.kept c.limit s.config.alphabet p before ∧
    run im r cell c funds = some (.denied (updated cell s) 32 p) ∧
    p.pay funds = ⟨p.growth,funds,0,some (.denied 32)⟩

def published : Prop :=
  debit s.config.dotMatchesNewline ≤ funds ∧
  ∃ ret stack,
    run im r cell c funds = some (.done (updated cell s)
      (funds-debit s.config.dotMatchesNewline) ret stack 71) ∧
    Paid c s.config.alphabet s.config.dotMatchesNewline ret ∧
    stack c.f.base = .initialized (.ok ret.result (currentOffset s.input s.pos)
      (currentOffset s.input (s.pos+1))) ∧
    (∀ j, ∀ (_mem : j ∈ [63,62,66,61]), stack (c.f.base+j) = .moved) ∧
    ∀ q, (∀ j, ∀ (_mem : j ∈ 2 :: 11 :: NativeDotExpr14.targets), q ≠ c.f.base+j) →
      stack q = c.stack q

theorem execution (valid : ValidCaller c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek s.input s.pos = some e) (dot : e.character = '.')
    (space : frontier c.limit s.config.alphabet s.config.dotMatchesNewline < 2^63) :
    (∀ edge, ∀ (_mem : edge ∈ NativeAtomDot14.rows),
      (NativeClassPinned14.lines im.parser.cls.parser)[edge.1-1]? = some edge.2) ∧
    read (updated cell s) r = some {s with pos := s.pos+1} ∧
    (short im r cell s c funds ∨ published im r cell s c funds) := by
  obtain ⟨routed,after,_,_⟩ := inputs im r cell s live exclusive related width found dot
  refine ⟨NativeAtomDot14.captures im,after,?_⟩
  by_cases enough : debit s.config.dotMatchesNewline ≤ funds
  · obtain ⟨ret,ran,h⟩ := NativeAtomDot14.funded im valid _ _ funds enough space
    let lo := currentOffset s.input s.pos
    let hi := currentOffset s.input (s.pos+1)
    have moves := NativeDotExpr14.exact_moves (NativeAtomDot14.prepared valid lo hi) ret h.block h.slot
    refine .inr ⟨enough,ret,changed c.f (setup c lo hi) ret.result lo hi,?_,h,?_,?_,?_⟩
    · simp [run,routed,ran,lo,hi] at moves ⊢
      simp [moves]
    · simp [changed,NativeFrame14.setCell,lo,hi]
    · intro j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h <;> subst j <;> simp [changed,NativeFrame14.setCell]
    · intro q away
      rw [NativeDotExpr14.untouched _ _ _ _ _ _ (fun j hj => away j (by simp [hj]))]
      simp [setup,NativeFrame14.setCell,away 2 (by simp),away 11 (by simp)]
  · have skip : s.config.dotMatchesNewline = false := by
      cases h : s.config.dotMatchesNewline <;> simp [debit,h] at enough ⊢
    rw [skip] at enough space
    have low : funds < 32 := Nat.lt_of_not_ge enough
    obtain ⟨p,b,h⟩ := NativeDotCaller14.construct (s := c.u) (mode := s.config.alphabet)
      valid.heap valid.fence space
    obtain ⟨denied,price,_⟩ := h.denied low
    exact .inl ⟨skip,low,p,b,h,by simp [run,routed,skip,draw,denied],price⟩

end RegexRel.SourceMatch.Trust.NativeDotDispatch14
