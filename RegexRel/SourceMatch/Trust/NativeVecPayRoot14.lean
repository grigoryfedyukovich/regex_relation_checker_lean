module

public import RegexRel.SourceMatch.Trust.NativeVecPayRoute14
public import RegexRel.SourceMatch.Trust.NativeRootRoute14

/-! The first unquantified dot from guarded public entry. The logical
cursor and seed journal precedes physical dot requests, followed by the
initial concatenation allocation when the remaining balance permits it. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayRoot14

open NativeRootRoute14 (Program)
open NativeRootEntry14 (concatBase expected Room)
open NativeRootArena14 (initial)
open NativeVecPayStore14 (State Space request)
open NativeVecPayCaller14 (Report atEntry dot)
open NativeVecPayRoute14 (quote)
open NativePlacementPayMeter14 (Receipt Request)
open NativeRepeatDot14 (Payload)
open MirPaid14 (Exec Meter lift newCut)
open MirPaidEntry14 (seedCut)
open MatchRelA4Unsupported (FrontendError)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

abbrev DotReport := Report NativePlacementPay14.Checkpoint Payload

def start : State := .empty initial 2

def firstDot (im : Program raw manifest) (m : Meter) (base cap funds : Nat)
    (p : Policy) (input : String) : Except FrontendError (Exec DotReport) :=
  (im.guardImage.run m cap base p input).map fun preparation =>
    MirPaid14.bind preparation fun root =>
      let entered := root.concat
      MirPaid14.bind (lift (MirBorrow14.read entered.cell entered.receiver)) fun cursor =>
        match peek cursor.input cursor.pos with
        | some tok =>
          if tok.character = '.' then
            lift (atEntry im.guardImage.root.concat (NativeVecPayCaller14.dot im.dotSite) Payload.arena
              cap (concatBase base) entered start funds)
          else lift none
        | none => lift none

theorem first_call (im : Program raw manifest) (m : Meter)
    {base cap funds : Nat} {p : Policy} {input : String}
    (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {e : Entry} (first : peek input 0 = some e) (isDot : e.character = '.') :
    firstDot im m base cap funds p input =
      .ok ⟨[newCut input,seedCut],.ok
        (atEntry im.guardImage.root.concat (NativeVecPayCaller14.dot im.dotSite) Payload.arena
          cap (concatBase base) (expected base p input).concat start funds)⟩ := by
  obtain ⟨_,live,_⟩ := NativeRootEntry14.receiver_live base p input
  rw [firstDot,NativeRootEntryGuard14.scan_pass _ _ _ _ _ _ depth,
    NativeRootEntry14.run_exact _ _ room _ _ fits funded]
  simp only [Except.map,MirPaid14.bind_prepend,MirPaid14.pure_bind,live,MirPaid14.lift_some,
    MirCursor14.initial,first,isDot,↓reduceIte]
  rfl

private theorem start_valid : NativeVecPayStore14.Valid start [] :=
  NativeVecPayStore14.empty_valid NativeRootArena14.valid (by decide) 2

private theorem initial_space {a : NativeParserStore14.Arena} (bounded : a.limit < 2^63) :
    Space (NativeVecPayStore14.withArena start a) := by
  refine ⟨(show 160 < 2^63 by decide),?_⟩
  change 8 * max 1 ((a.limit + 7) / 8) + 160 ≤ 2^64
  omega

def price (p : Policy) := NativePaidDotRoute14.price p.alphabet p.dotMatchesNewline

def outcome (base cap funds : Nat) (p : Policy) (receipt : DotReport) : Prop :=
  receipt.conserves funds ∧
    if funds < price p then
      ∃ cut req, receipt.outcome = .error (.denied (.inl cut) req) ∧
        req.line = NativePaidRepeatExit14.denialLine p funds ∧ receipt.remaining < req.bytes
    else if funds < price p + 160 then
      ∃ cut req x, receipt.outcome = .error (.denied (.inr cut) req) ∧
        req.line = 54537 ∧ req.bytes = 160 ∧ req.owner = 2 ∧ req.epoch = 1 ∧
        receipt.remaining = funds-price p ∧ cut.storage.items = some [] ∧
        NativeVecPayFrame14.operands cap (concatBase base) cut.frame = some (2,x)
    else
      ∃ next out x, receipt.outcome = .ok (.appended out) ∧
        receipt.remaining = funds-price p-160 ∧
        NativeVecPay14.Continued (concatBase base) cap next 2 [x] out ∧
        x.place ∈ out.payload.2.arena.kept

theorem dot_exact (im : Program raw manifest) (m : Meter)
    {base cap funds : Nat} {p : Policy} {input : String}
    (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (funded : 1 ≤ m.limits .alternateSeed)
    {e : Entry} (first : peek input 0 = some e) (isDot : e.character = '.')
    (width : input.utf8ByteSize < 2^64)
    (plain : NativeConcatApply14.bare {MirCursor14.initial input p with pos := 1}) :
    ∃ receipt, firstDot im m base cap funds p input =
      .ok ⟨[newCut input,seedCut],.ok (some receipt)⟩ ∧ outcome base cap funds p receipt := by
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live base p input
  have exactEntry := NativeRootArena14.first room p first (Or.inl isDot)
  have space := NativeRootArena14.dot_room p
  rw [first_call im m depth room fits funded first isDot]
  by_cases dotDenied : funds < price p
  · obtain ⟨accepted,left,cut,req,ran,line,short,conserved⟩ :=
      NativeVecPayRoute14.dot_denied im.guardImage.root.concat im.dotSite
        (s := start) (items := []) exactEntry.room exactEntry.fresh exactEntry.called rfl
        start_valid live exclusive related width first isDot dotDenied space
    rw [ran]
    refine ⟨_,rfl,conserved,?_⟩
    rw [ite_eq_left dotDenied]
    exact ⟨cut,req,rfl,line,short⟩
  · have enough : price p ≤ funds := by omega
    obtain ⟨ret,next,requests,ran,conserved,_,stateValid,xFits,resident,limit,_,_⟩ :=
      NativeVecPayRoute14.dot_funded im.guardImage.root.concat im.dotSite (s := start) (items := [])
        exactEntry.room exactEntry.fresh exactEntry.ready exactEntry.called rfl start_valid
        live exclusive related width first isDot plain enough space (by decide)
    let state := NativeVecPayStore14.withArena start next.state.2.arena
    let x := NativeRepeatDot14.span (MirCursor14.initial input p) ret
    let left := funds-price p
    have bounded : state.arena.limit < 2^63 := by rw [limit]; exact space
    have placement : Space state := initial_space bounded
    have epochPrice : (request (concatBase base) state).bytes = 160 := rfl
    have full : ¬ state.buffer.length < state.buffer.capacity := (show ¬ 0 < 0 by decide)
    have stateLength : state.buffer.length = 0 := rfl
    have stateCapacity : state.buffer.capacity = 0 := rfl
    let q := quote (concatBase base) (expected base p input).concat.stack next x state [] left
    rw [ran]
    refine ⟨NativeVecPayCaller14.liftPush requests q,rfl,conserved,?_⟩
    rw [ite_eq_right dotDenied]
    by_cases vecDenied : funds < price p + 160
    · have short : ¬ (request (concatBase base) state).bytes ≤ left := by
        rw [epochPrice]
        dsimp only [left]
        omega
      rw [ite_eq_left vecDenied]
      let cut : NativeVecPay14.Checkpoint Payload :=
        ⟨NativeVecPayFrame14.staged (concatBase base) (expected base p input).concat.stack next x,state⟩
      have quoted : q = ⟨[],left,.error (.denied cut (request (concatBase base) state))⟩ := by
        dsimp only [q]
        rw [quote,ite_eq_right full,ite_eq_right short]
      rw [quoted]
      exact ⟨cut,request (concatBase base) state,x,rfl,rfl,epochPrice,rfl,rfl,rfl,rfl,
        NativeVecPayFrame14.staged_operands exactEntry.room exactEntry.ready⟩
    · have paid : (request (concatBase base) state).bytes ≤ left := by
        rw [epochPrice]
        dsimp only [left]
        omega
      let grown := NativeVecPayStore14.relocated state [] x
      let out := NativeVecPay14.attach
        (NativeConcatFrame14.after (concatBase base) (expected base p input).concat.stack
          (NativeVecPay14.parts state []) next (.ok x)) grown
      have quoted : q = ⟨[request (concatBase base) state],
          left-(request (concatBase base) state).bytes,.ok out⟩ := by
        dsimp only [q]
        rw [quote,ite_eq_right full,ite_eq_left paid,ite_eq_left placement]
      have continued := NativeVecPay14.continued (ret := next) (s := state) (next := grown)
        exactEntry.fresh rfl (NativeVecPayStore14.relocated_valid stateValid
          (stateLength.trans stateCapacity.symm) xFits placement)
      rw [ite_eq_right vecDenied,quoted]
      exact ⟨next,out,x,rfl,rfl,continued,resident⟩

end RegexRel.SourceMatch.Trust.NativeVecPayRoot14
