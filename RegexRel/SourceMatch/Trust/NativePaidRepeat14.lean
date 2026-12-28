module

public import RegexRel.SourceMatch.Trust.NativePaidDotRoute14
public import RegexRel.SourceMatch.Trust.NativeRepeatDot14

/-! Execute the four placement gates inside the repetition activation.
Only a published expression may reach Try. An earlier stop still
contains the post-bump cursor and the pending physical allocation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePaidRepeat14

open NativeParserStore14 (Physical Arena dot_ready)
open NativeParserSite14 (receiver receiver_eq)
open NativeParserFrame14 (atomFrame classRoom VacantAbove)
open NativeParserStack14 (atomIn)
open NativeParserTransfer14 (entry entry_eq)
open NativeParserWire14 (Success Next resume)
open NativeRepeatDot14 (Payload carry span)
open NativePaidDotRoute14 (price beforeGrowth bumpedCall ReturnedExpr)
open NativeAtomDot14 (frontier)
open NativePlacementPay14 (Checkpoint domainCost)
open NativePlacementPayMeter14 (Receipt Request)
open NativeClassScan14 (InputCell)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)
open NativeDotDomain14 (capacity mark)
open NativeSuffix14 (Space nextIndex)

structure Image (raw : ByteArray) (manifest : String) where
  site : NativeParserSite14.Image raw manifest
  paid : NativePlacementPay14.checked
    ((NativeAtomDot14.growth site.atom).calls.raw.capture.image.splitOn "\n") = true

def image (im : Image raw manifest) : NativePaidDotRoute14.Image raw manifest :=
  ⟨im.site.atom,im.paid⟩

def check (site : NativeParserSite14.Image raw manifest) : Option (Image raw manifest) :=
  if ok : NativePlacementPay14.checked
      ((NativeAtomDot14.growth site.atom).calls.raw.capture.image.splitOn "\n") = true
  then some ⟨site,ok⟩ else none

abbrev Output := InputCell × Receipt Checkpoint (Next Payload)

variable (im : Image raw manifest) (b cap : Nat) (a : Arena)

def finish (t : Physical) (r : Ref) (cut : NativeDotDispatch14.Call)
    (receipt : Receipt Checkpoint ReturnedExpr) : Option Output := do
  match receipt.outcome with
  | .error halt => return (cut.cell,⟨receipt.accepted,receipt.remaining,.error halt⟩)
  | .ok delivered =>
    guard (delivered.next = 71)
    let .initialized (.ok p lo hi) := delivered.stack (atomFrame b).base | none
    let after ← read cut.cell r
    let next ← resume im.site b cap t false ⟨p,lo,hi⟩ cut.cell
      (carry a after.config delivered.ret receipt.remaining)
    return (cut.cell,⟨receipt.accepted,receipt.remaining,.ok next⟩)

def run (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) : Option Output := do
  let t ← entry b cap s r
  let arg ← receiver b t
  let (cut,receipt) ← NativePaidDotRoute14.run (image im) arg cell (NativeParserStore14.dot a b cap t) funds
  finish im b cap a t arg cut receipt

def Funded (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) (cursor : Cursor Policy) : Prop :=
  ∃ ret next requests, run im b cap a s r cell funds =
    some (updated cell cursor,⟨requests,funds-price cursor.config.alphabet cursor.config.dotMatchesNewline,
      .ok next⟩) ∧ next.state.2.arena.Valid ∧
    Success b cap s r (span cursor ret) (updated cell cursor) {cursor with pos := cursor.pos+1}
      (carry a cursor.config ret (funds - price cursor.config.alphabet cursor.config.dotMatchesNewline))
      (some next)

def Short (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) (cursor : Cursor Policy)
    (line : Nat) : Prop :=
  ∃ paid left checkpoint request, run im b cap a s r cell funds =
    some (updated cell cursor,⟨paid,left,.error (.denied checkpoint request)⟩) ∧
    request.line = line ∧ left < request.bytes ∧ left + (paid.map Request.bytes).sum = funds

variable {b cap a} {s : Physical} {r : Ref} {cell : InputCell} {cursor : Cursor Policy} {funds : Nat}

theorem funded (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (enough : price cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds)
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63) :
    Funded im b cap a s r cell funds cursor := by
  obtain ⟨after,ret,stack,requests,ran,_,census,placed⟩ :=
    NativePaidDotRoute14.funded_execution (im := image im)
      (dot_ready s r room valid) valid.exact live exclusive related width found isDot enough space
  let payload := carry a cursor.config ret (funds-price cursor.config.alphabet cursor.config.dotMatchesNewline)
  obtain ⟨t,out,ready,ranNext,same,state,parent,expired,outside⟩ :=
    NativeParserWire14.direct im.site room fresh after exclusive related (span cursor ret) payload
  refine ⟨ret,out,requests,?_,?_,t,out,ready,rfl,same,state,parent,expired,outside⟩
  · change stack (atomFrame b).base = _ at placed
    unfold span payload at ranNext
    simp [run,entry_eq room fresh,receiver_eq,ran,finish,placed,after,ranNext]
    rfl
  · rw [state]; exact census

theorem copy_room {limit : Nat} {mode : Alphabet} (below : mark mode (nextIndex limit) ≤ 2^64) :
    Space limit (nextIndex limit) (capacity mode) := by
  rw [NativeDotDomain14.mark_eq] at below
  apply Space.atNext
  · unfold NativeSuffix14.data
    omega
  · unfold NativeSuffix14.endAddress NativeSuffix14.data
    omega
  · cases mode <;> decide

theorem domain_room {limit : Nat} {mode : Alphabet} {skip : Bool}
    (space : frontier limit mode skip < 2^63) : mark mode (nextIndex limit) ≤ 2^64 := by
  cases skip
  · exact (NativeDotCaller14.room space).1
  · change mark mode (nextIndex limit) < 2^63 at space
    omega

theorem short_of (room : classRoom b cap) (fresh : VacantAbove b cap s)
    {paid : List Request} {left line : Nat} {checkpoint : Checkpoint} {request : Request}
    (ran : NativePaidDotRoute14.run (image im) r cell
      (NativeParserStore14.dot a b cap (atomIn b s r)) funds =
      some (bumpedCall cell cursor,⟨paid,left,.error (.denied checkpoint request)⟩))
    (site : request.line = line) (debit : left < request.bytes)
    (balanced : left + (paid.map Request.bytes).sum = funds) :
    Short im b cap a s r cell funds cursor line := by
  refine ⟨paid,left,checkpoint,request,?_,site,debit,balanced⟩
  simp [run,entry_eq room fresh,receiver_eq,ran,finish,bumpedCall]

end RegexRel.SourceMatch.Trust.NativePaidRepeat14
