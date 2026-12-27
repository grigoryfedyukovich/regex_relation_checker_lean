module

public import RegexRel.SourceMatch.Trust.NativeClassLower14
public import RegexRel.SourceMatch.Trust.NativeClassSeries14
public import RegexRel.SourceMatch.Trust.MirPaidClassWalk14

/-! Decode each member at the cursor that selected it. Units consume the
typed lowering. Ranges consume the two literal meanings and the UTF-8 byte
spans. The one-step equation keeps the recursive continuation behind the
union charge, including when the remaining input will be malformed. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassScan14

open NativeClassJournal14 (Op)
open NativeClassLower14 (leftSpan rightSpan)
open MirPaid14 (Meter Exec lift)
open MirPaidClassUnion14 (State lowerRaw)
open MirPaidClassWalk14 (Walked)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open RegexSourceLanguage (ClassItem Policy)
open RustParserStream (sourceSpan)
open ParserSites (Result bad abortAt incomplete)
open RustDebugChar (ofChar)

def decode (a : Address) (owner : Nat) (p : Policy) (input : String) (first : Bool)
    (i k : Nat) (cls : CharClass) : ClassItem → Option Op
  | .unit u => do
    let (.unit tok,words) ← lowerRaw a owner p (.unit u,cls) | none
    return .unit tok words
  | .range l r => do
    let .ok (.literal x) := l.meaning p first | none
    let .ok (.literal y) := r.meaning p false | none
    return .range l r (ofChar x) (ofChar y) (leftSpan input i l) (rightSpan input i k l)

theorem decode_exact {p : Policy} {input : String} {first : Bool} {i k : Nat}
    {item : ClassItem} {cls : CharClass} (parser : ClassAdmission12.Image rows)
    (charset : CharsetMatch.Image mir) (a : Address) (owner : Nat)
    (ok : ClassExec12.interpret parser.code.range p input first i k item = .ok cls) :
    ∃ x, decode a owner p input first i k cls item = some x ∧ x.ordered ∧
      x.item = item ∧ lowerRaw a owner p (item,cls) = some (x.item,x.incoming) := by
  cases item with
  | unit u =>
    obtain ⟨words,lowered,_⟩ := NativeClassLower14.unit parser charset a owner ok
    exact ⟨.unit u words,by simp [decode,lowered],trivial,rfl,lowered⟩
  | range l r =>
    obtain ⟨lo,hi,bounds,lowered⟩ := NativeClassLower14.range parser a owner ok
    exact ⟨.range l r lo hi (leftSpan input i l) (rightSpan input i k l),
      by simp [decode,bounds.leftMeaning,bounds.rightMeaning],bounds.order,rfl,lowered⟩

abbrev InputCell := Cell (Cursor Policy)
abbrev Exit := Option (Result (InputCell × Nat))

inductive Edge where
  | stop (exit : Exit)
  | call (x : Op) (next : InputCell)

def missing (input : String) (start pos : Nat) : Exit :=
  some (.error (bad .unterminatedClass (sourceSpan input start pos) "unterminated character class"))

def edge {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (a : Address) (r : Ref) (start owner : Nat) (seen : Bool) (cell : InputCell) : Edge := Id.run do
  let some s := read cell r | return .stop none
  let some current := MirClassHead14.head i cell r seen | return .stop none
  match current.edge with
  | 17 => return .stop (missing s.input start s.pos)
  | 19 =>
    let some last := MirClassCursor14.take current.cell r | return .stop (some (.error (abortAt s.input s.pos)))
    return .stop (some (.ok (last.cell,last.next)))
  | 27 =>
    let some next := MirClassItem14.item i route esc current.cell r seen
      | return .stop (some (.error (incomplete s.config s.input (!seen) s.pos)))
    match ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos next.next next.item with
    | .error hit => return .stop (some (.error ⟨⟨hit.why,sourceSpan s.input s.pos next.next⟩,hit.output⟩))
    | .ok cls =>
      let some x := decode a owner s.config s.input (!seen) s.pos next.next cls next.item
        | return .stop none
      return .call x next.cell
  | _ => return .stop (some (.error (abortAt s.input s.pos)))

def terminal (stop : Exit) (v : State) : Exec (Result Walked) :=
  lift (stop.map fun x => x.map fun last => ⟨last.1,v,last.2⟩)

def edgeRun (m : Meter) (code : ClassCompilation.Program) (start owner : Nat)
    (v : State) (k : State → InputCell → Exec (Result Walked)) : Edge → Exec (Result Walked)
  | .stop e => terminal e v
  | .call x next =>
    MirPaid14.bind (MirPaidClassUnion14.step m code start (owner+16) v x.item x.incoming)
      (fun after => k after next)

def valid : Edge → Prop
  | .stop _ => True
  | .call x _ => x.ordered

theorem one (m : Meter) (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (charset : CharsetMatch.Image mir) (code : ClassCompilation.Program)
    (a : Address) (r : Ref) (start fuel owner : Nat) (seen : Bool) (v : State) (cell : InputCell) :
    valid (edge i route esc a r start owner seen cell) ∧
    MirPaidClassWalk14.walk m i route esc code a r start (fuel+1) owner seen v cell =
      edgeRun m code start owner v
        (MirPaidClassWalk14.walk m i route esc code a r start fuel (owner+19) true)
        (edge i route esc a r start owner seen cell) := by
  rw [MirPaidClassWalk14.walk]
  cases sc : read cell r with
  | none => simp [edge,sc,valid,edgeRun,terminal,Bind.bind]
  | some s =>
    cases hc : MirClassHead14.head i cell r seen with
    | none => simp [edge,sc,hc,valid,edgeRun,terminal,Bind.bind]
    | some h =>
      simp only [edge,sc,hc,Id.run,Bind.bind,MirPaid14.lift_some]
      split
      · rename_i e
        rw [e]
        exact ⟨trivial,rfl⟩
      · rename_i e
        rw [e]
        cases MirClassCursor14.take h.cell r <;> exact ⟨trivial,rfl⟩
      · rename_i e
        simp only [e]
        cases it : MirClassItem14.item i route esc h.cell r seen with
        | none => exact ⟨trivial,rfl⟩
        | some t =>
          dsimp only
          cases ok : ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos t.next t.item with
          | error hit => exact ⟨trivial,rfl⟩
          | ok cls =>
            obtain ⟨x,hx,order,_,lower⟩ := decode_exact i charset a owner ok
            simp only [hx,MirPaidClassWalk14.member,lower,MirPaid14.lift_some]
            exact ⟨order,rfl⟩
      · refine ⟨trivial,?_⟩
        split <;> first | rfl | contradiction

end RegexRel.SourceMatch.Trust.NativeClassScan14
