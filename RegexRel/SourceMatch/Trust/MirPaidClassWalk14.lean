module

public import RegexRel.SourceMatch.Trust.MirPaidClassUnion14
public import RegexRel.SourceMatch.Trust.MirClassEntry14

/-! Scan and lower one reached class member, reserve its union, then
continue scanning on the actual returned parser owner. An unterminated
class can therefore still halt at an earlier member's allocation.
The closing service is an explicit separate typed publication obligation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassWalk14

open MirPaid14 (Exec Meter lift)
open MirPaidClassUnion14 (State)
open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy ClassItem)
open ParserSites (Result bad incomplete abortAt)
open RustParserStream (sourceSpan)
open MatchRelB2MirEndpoint (Address)
open MirNormalization14 (WordInterval)
open ParserClassTimeline (Cut)

structure Walked where
  cell : Cell (Cursor Policy)
  value : State
  stop : Nat

def member (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy)
    (start owner : Nat) (state : State) (entry : ClassItem × CharClass)
    (next : State → Exec (Result Walked)) : Exec (Result Walked) :=
  MirPaid14.bind (lift (MirPaidClassUnion14.lowerRaw a owner p entry)) fun (item,words) =>
    MirPaid14.bind (MirPaidClassUnion14.step m code start (owner+16) state item words) next

def walk {mir : String} (m : Meter) (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (code : ClassCompilation.Program) (a : Address) (r : Ref) (start : Nat) :
    Nat → Nat → Bool → State → Cell (Cursor Policy) → Exec (Result Walked)
  | 0,_,_,_,cell => do
    let s ← lift (read cell r)
    return .error (bad .unterminatedClass (sourceSpan s.input start s.pos) "unterminated character class")
  | n+1,owner,seen,state,cell => do
    let s ← lift (read cell r)
    let current ← lift (MirClassHead14.head i cell r seen)
    match current.edge with
    | 17 => return .error (bad .unterminatedClass (sourceSpan s.input start s.pos) "unterminated character class")
    | 19 =>
      match MirClassCursor14.take current.cell r with
      | none => return .error (abortAt s.input s.pos)
      | some last => return .ok ⟨last.cell,state,last.next⟩
    | 27 =>
      match MirClassItem14.item i route esc current.cell r seen with
      | none => return .error (incomplete s.config s.input (!seen) s.pos)
      | some next =>
        match ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos next.next next.item with
        | .error hit => return .error ⟨⟨hit.why,sourceSpan s.input s.pos next.next⟩,hit.output⟩
        | .ok cls =>
          member m code a s.config start owner state (next.item,cls) (fun value =>
            walk m i route esc code a r start n (owner+19) true value next.cell)
    | _ => return .error (abortAt s.input s.pos)

structure Entered where
  invert : Bool
  result : Walked

def afterOpen {mir : String} (m : Meter) (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (code : ClassCompilation.Program) (a : Address) (r : Ref) (start owner : Nat)
    (cell : Cell (Cursor Policy)) : Exec (Result Entered) :=
  MirPaid14.bind (lift (read cell r)) fun s =>
  MirPaid14.bind (lift (MirClassHead14.negate i route cell r)) fun head =>
  MirPaid14.bind (walk m i route esc code a r start (s.input.toList.length+1) owner false State.empty head.cell)
    (fun x => MirPaid14.pure (x.map (fun result => ⟨head.chosen,result⟩)))

theorem member_stop (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy)
    (start owner : Nat) (state : State) (entry : ClassItem × CharClass)
    (next : State → Exec (Result Walked)) (item : ClassItem) (words : List WordInterval)
    (lowered : MirPaidClassUnion14.lowerRaw a owner p entry = some (item,words))
    (layout : 8 * (MirPaidClassUnion14.request item state words).slots < 2^63)
    (short : m.bytes < MirPaidClassUnion14.peak item state words) :
    member m code a p start owner state entry next =
      ⟨[],.error ⟨MirPaidClassUnion14.cut start item state words,.member start :: m.parents⟩⟩ := by
  rw [member,lowered,MirPaid14.lift_some]
  change MirPaid14.bind (MirPaidClassUnion14.step m code start (owner+16) state item words) next = _
  rw [MirPaidClassUnion14.denied _ _ _ _ _ _ _ layout short,MirPaid14.denied_bind]

theorem member_paid (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy)
    (start owner : Nat) (state : State) (entry : ClassItem × CharClass)
    (next : State → Exec (Result Walked)) (item : ClassItem) (words : List WordInterval)
    (lowered : MirPaidClassUnion14.lowerRaw a owner p entry = some (item,words))
    (layout : 8 * (MirPaidClassUnion14.request item state words).slots < 2^63)
    (fits : MirPaidClassUnion14.peak item state words ≤ m.bytes)
    (receipt : MirClassFold14.Step)
    (ran : MirClassFold14.step code (owner+16) state.words item words = some receipt) :
    member m code a p start owner state entry next =
      (next (MirPaidClassUnion14.after item state words receipt)).prepend [MirPaidClassUnion14.cut start item state words] := by
  rw [member,lowered,MirPaid14.lift_some]
  change MirPaid14.bind (MirPaidClassUnion14.step m code start (owner+16) state item words) next = _
  rw [show MirPaidClassUnion14.step m code start (owner+16) state item words =
    (lift (some (MirPaidClassUnion14.after item state words receipt))).prepend
      [MirPaidClassUnion14.cut start item state words] from by
        rw [MirPaidClassUnion14.admitted _ _ _ _ _ _ _ layout fits,ran]; rfl,
    MirPaid14.bind_prepend,MirPaid14.lift_some]

theorem walk_fuel_zero {mir : String} (m : Meter) (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (code : ClassCompilation.Program) (a : Address) (r : Ref) (start owner : Nat)
    (seen : Bool) (state : State) (cell : Cell (Cursor Policy)) (s : Cursor Policy)
    (live : read cell r = some s) :
    walk m i route esc code a r start 0 owner seen state cell =
      ⟨[],.ok (some (.error (bad .unterminatedClass (sourceSpan s.input start s.pos)
        "unterminated character class")))⟩ := by
  rw [walk]
  change MirPaid14.bind (lift (read cell r)) _ = _
  rw [live,MirPaid14.lift_some]
  rfl

end RegexRel.SourceMatch.Trust.MirPaidClassWalk14
