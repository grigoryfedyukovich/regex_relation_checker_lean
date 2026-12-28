module

public import RegexRel.SourceMatch.Trust.NativeVecPayCaller14
public import RegexRel.SourceMatch.Trust.NativeVecPayDotPrefix14
public import RegexRel.SourceMatch.Trust.NativePaidRepeatExit14
public import RegexRel.SourceMatch.Trust.NativeConcatApply14

/-! The pinned dot route through a prepared concatenation. A fully
funded repetition feeds its actual successful Expr into the parts call
when lookahead has no quantifier. The placement receipt retains every
earlier request. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayRoute14

open NativeVecPayStore14 (State Valid Space inPlace relocated request)
open NativeVecPayFrame14 (staged)
open NativeVecPay14 (Checkpoint parts attach)
open NativeVecPayCaller14 (Report Outcome atEntry dot liftPush)
open NativeConcatFrame14 (EntryState Next Physical Returned Room Ready childBase after)
open NativeConcatFramePinned14 (Image)
open NativeParserFrame14 (VacantAbove repeatFrame)
open NativeRepeatReturn14 (Expr)
open NativeRepeatDot14 (Payload span)
open NativeAtomDot14 (frontier)
open NativePlacementPayMeter14 (Receipt Request)
open MirBorrow14 (read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

def quote (base : Nat) (caller : Physical) (ret : Next σ) (x : Expr)
    (s : State) (items : List Expr) (funds : Nat) :
    Receipt (Checkpoint σ) (Returned (σ × State)) :=
  let out := after base caller (parts s items) ret (.ok x)
  let cut := Checkpoint.mk (staged base caller ret x) s
  let debit := request base s
  if s.buffer.length < s.buffer.capacity then
    ⟨[],funds,.ok (attach out (inPlace s x))⟩
  else if debit.bytes ≤ funds then
    if Space s then ⟨[debit],funds-debit.bytes,.ok (attach out (relocated s items x))⟩
    else ⟨[],funds,.error (.unavailable cut debit)⟩
  else ⟨[],funds,.error (.denied cut debit)⟩

theorem quote_exact (im : Image raw manifest) {cap base funds : Nat} {caller : Physical}
    {ret : Next σ} {x : Expr} {s : State} {items : List Expr}
    (room : Room base cap) (ready : Ready base caller (parts s items))
    (block : ret.block = 59) (value : ret.stack (childBase base) = .initialized (.result (.ok x)))
    (valid : Valid s items) (fits : NativeVecPayBytes14.Fits x) :
    NativeVecPay14.resume im cap base caller s ret funds = some (quote base caller ret x s items funds) := by
  have bounded := valid.room
  by_cases spare : s.buffer.length < s.buffer.capacity
  · rw [quote, ite_eq_left spare]
    exact NativeVecPay14.spare_exact im room ready block value valid fits spare
  · have full : s.buffer.length = s.buffer.capacity := by omega
    rw [quote,ite_eq_right spare]
    by_cases enough : (request base s).bytes ≤ funds
    · rw [ite_eq_left enough]
      by_cases room : Space s
      · rw [ite_eq_left room]
        exact NativeVecPay14.grown_exact im ‹Room base cap› ready block value valid fits full enough room
      · rw [ite_eq_right room]
        exact NativeVecPay14.unavailable_exact im ‹Room base cap› ready block value valid fits full enough room
    · rw [ite_eq_right enough]
      exact NativeVecPay14.denied_exact im room ready block value valid fits full (by omega)

theorem quote_effect {cap base funds : Nat} {caller : Physical}
    {ret : Next σ} {x : Expr} {s : State} {items : List Expr}
    (vacant : VacantAbove (childBase base) cap caller) (valid : Valid s items)
    (fits : NativeVecPayBytes14.Fits x) :
    match (quote base caller ret x s items funds).outcome with
    | .ok out => NativeVecPay14.Continued base cap ret s.buffer.owner (items ++ [x]) out
    | .error (.denied p next) =>
      p = ⟨staged base caller ret x,s⟩ ∧ next = request base s ∧ funds < next.bytes
    | .error (.unavailable p next) =>
      p = ⟨staged base caller ret x,s⟩ ∧ next = request base s ∧ next.bytes ≤ funds
    | .error (.invalid _) => False := by
  have bounded := valid.room
  by_cases spare : s.buffer.length < s.buffer.capacity
  · rw [quote,ite_eq_left spare]
    exact NativeVecPay14.continued vacant rfl (NativeVecPayStore14.inPlace_valid valid spare fits)
  · rw [quote,ite_eq_right spare]
    by_cases enough : (request base s).bytes ≤ funds
    · rw [ite_eq_left enough]
      by_cases space : Space s
      · rw [ite_eq_left space]
        exact NativeVecPay14.continued vacant rfl
          (NativeVecPayStore14.relocated_valid valid (by omega) fits space)
      · rw [ite_eq_right space]
        exact ⟨rfl,rfl,enough⟩
    · rw [ite_eq_right enough]
      exact ⟨rfl,rfl,by omega⟩

set_option maxHeartbeats 600000 in
theorem dot_funded (im : Image raw manifest) (pay : NativePaidRepeat14.Image raw manifest)
    {cap base funds : Nat} {entry : EntryState} {cursor : Cursor Policy}
    {s : State} {items : List Expr} {tok : Entry}
    (room : Room base cap) (vacant : VacantAbove (childBase base) cap entry.stack)
    (ready : Ready base entry.stack (parts s items)) (invoked : entry.block = 9)
    (owner : entry.parts.owner = s.buffer.owner) (valid : Valid s items)
    (live : read entry.cell entry.receiver = some cursor)
    (exclusive : entry.receiver.loan.kind = .exclusive) (related : Related cursor)
    (width : cursor.input.utf8ByteSize < 2^64)
    (found : peek cursor.input cursor.pos = some tok) (isDot : tok.character = '.')
    (plain : NativeConcatApply14.bare {cursor with pos := cursor.pos+1})
    (enough : NativePaidDotRoute14.price cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds)
    (space : frontier s.arena.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63)
    (identity : s.arena.u.owners.nextId + 4 ≤ 2^64) :
    ∃ ret next requests,
      let x := span cursor ret
      let state := NativeVecPayStore14.withArena s next.state.2.arena
      let left := NativeVecPayDotPrefix14.nextFunds cursor funds
      let tail := quote base entry.stack next x state items left
      let result : Report NativePlacementPay14.Checkpoint Payload := liftPush requests tail
      atEntry im (NativeVecPayCaller14.dot pay) Payload.arena cap base entry s funds = some result ∧
        result.conserves funds ∧ read next.state.1 entry.receiver = some {cursor with pos := cursor.pos+1} ∧
        Valid state items ∧ NativeVecPayBytes14.Fits x ∧ x.place ∈ state.arena.kept ∧
        state.arena.limit = frontier s.arena.limit cursor.config.alphabet cursor.config.dotMatchesNewline ∧
        NativeVecPayStore14.Carries s.arena state.arena ∧ x.place ∉ s.arena.kept := by
  obtain ⟨ret,next,requests,child,success,arenaEq,carries,freshOwner,fits,account⟩ :=
    NativeVecPayDotPrefix14.funded_carries pay room vacant valid.census live exclusive related width
      found isDot enough space identity
  let x := span cursor ret
  let state := NativeVecPayStore14.withArena s next.state.2.arena
  let left := NativeVecPayDotPrefix14.nextFunds cursor funds
  have nextValid : Valid state items := NativeVecPayStore14.withArena_valid valid carries
  have resident : x.place ∈ state.arena.kept := by
    change ret.result ∈ next.state.2.arena.kept
    rw [arenaEq]
    simp [NativeVecPayDotPrefix14.postArena,NativeRepeatDot14.carry]
  obtain ⟨t,ret',_,sameRet,checkpoint,_,parent,_,_⟩ := success
  cases sameRet
  have exec := NativeRepeatReturn14.onLook_plain (repeatFrame (childBase base)) t x
    (MirClassCursor14.inspected (MirCursorModel14.updated entry.cell cursor),
      NativeRepeatDot14.carry s.arena cursor.config ret left)
    (NativeRepeatReturnCursor14.project (peek cursor.input (cursor.pos+1))) plain
  have block : next.block = 59 := by
    rw [checkpoint]
    exact exec.1
  have slot : next.stack (childBase base) = .initialized (.result (.ok x)) := by
    rw [checkpoint]
    exact exec.2.1
  have readyHere : Ready base entry.stack (parts state items) := ready
  have exactPush := quote_exact (funds := left) im room readyHere block slot nextValid fits
  have pushAccounting := NativeVecPay14.resume_conserves im exactPush
  refine ⟨ret,next,requests,?_,?_,parent,nextValid,fits,resident,?_,carries,freshOwner⟩
  · have ranChild : NativeVecPayCaller14.dot pay (childBase base) cap entry.stack
          entry.receiver entry.cell s.arena funds = some ⟨requests,left,.ok next⟩ := by
      simp [NativeVecPayCaller14.dot,child,left]
    rw [NativeVecPayCaller14.atEntry_child im (NativeVecPayCaller14.dot pay) Payload.arena invoked owner
      ranChild,NativeVecPayCaller14.child_complete im block slot]
    change (NativeVecPay14.resume im cap base entry.stack state next left).map
      (liftPush requests) = _
    rw [exactPush]
    rfl
  · exact NativeVecPayCaller14.liftPush_conserves account pushAccounting
  · change next.state.2.arena.limit = _
    rw [arenaEq]
    rfl

theorem dot_denied (im : Image raw manifest) (pay : NativePaidRepeat14.Image raw manifest)
    {cap base funds : Nat} {entry : EntryState} {cursor : Cursor Policy}
    {s : State} {items : List Expr} {tok : Entry}
    (room : Room base cap) (vacant : VacantAbove (childBase base) cap entry.stack)
    (invoked : entry.block = 9) (owner : entry.parts.owner = s.buffer.owner)
    (valid : Valid s items) (live : read entry.cell entry.receiver = some cursor)
    (exclusive : entry.receiver.loan.kind = .exclusive) (related : Related cursor)
    (width : cursor.input.utf8ByteSize < 2^64)
    (found : peek cursor.input cursor.pos = some tok) (isDot : tok.character = '.')
    (short : funds < NativePaidDotRoute14.price cursor.config.alphabet cursor.config.dotMatchesNewline)
    (space : frontier s.arena.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63) :
    ∃ accepted left cut unpaid,
      atEntry im (NativeVecPayCaller14.dot pay) Payload.arena cap base entry s funds =
        some ⟨accepted,left,.error (.denied (.inl cut) unpaid)⟩ ∧
      unpaid.line = NativePaidRepeatExit14.denialLine cursor.config funds ∧
      left < unpaid.bytes ∧ left + (accepted.map Request.bytes).sum = funds := by
  obtain ⟨accepted,left,cut,unpaid,execution,line,unfunded,total⟩ :=
    NativePaidRepeatExit14.denied pay room vacant valid.census live exclusive related width
      found isDot short space
  refine ⟨accepted,left,cut,unpaid,?_,line,unfunded,total⟩
  simp [atEntry,invoked,owner,NativeVecPayCaller14.dot,execution,NativeVecPayCaller14.resumeChild,NativeVecPayCaller14.fromChild]

end RegexRel.SourceMatch.Trust.NativeVecPayRoute14
