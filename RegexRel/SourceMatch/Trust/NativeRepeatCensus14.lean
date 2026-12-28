module

public import RegexRel.SourceMatch.Trust.NativeRepeatClassTrace14
public import RegexRel.SourceMatch.Trust.NativeClassCensus14

/-! Restore the complete arena invariant on the state actually held by
the repetition frame. The next client can take its registry, surviving
loans and frontier directly from the returned checkpoint. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatCensus14

open NativeRepeatClass14
open NativeRepeatClassExit14 (expression onLook_expr)
open NativeParserStore14 (Arena Physical class_ready)
open NativeParserSite14 (Image)
open NativeParserFrame14 (classRoom VacantAbove)
open NativeClassScan14 (InputCell)
open NativeClassReserve14 (quick)
open MirPaid14 (Meter)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RustParserStream (Entry peek)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

def arena : Result → Arena
  | .normal next => next.state.2
  | .diagnostic next => next.state

def Owners (b : Nat) (a : Arena) : Result → Prop
  | .normal next =>
    ∃ x, expression b next.block next.stack = some x ∧
      next.state.2.kept = x.place :: a.kept ∧ x.place ∉ a.kept ∧
      NativeClassEntry14.Owned next.state.2.u.owners x.place
  | .diagnostic next => next.state.kept = a.kept

structure Safe (b : Nat) (a : Arena) (out : Result) : Prop where
  valid : (arena out).Valid
  future : NativeHistory14.Future a.u.owners (arena out).u.owners
  preserved : NativeClassKept14.Kept a.u (arena out).u a.kept
  owners : Owners b a out

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {b cap : Nat} {a : Arena} {s : Physical} {r : Ref}
  {cell : InputCell} {cursor : Cursor Policy}

theorem restore (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) {out : Result}
    (runEq : (run im b cap a m addr owner s r cell).output = .ok (some out)) :
    Safe b a out := by
  obtain ⟨result,ran,old,exit⟩ := NativeRepeatClassTrace14.returned im m addr owner room fresh
    valid live exclusive related width found bracket space runEq
  obtain ⟨ready,vacant⟩ := class_ready s r (lo cursor) room valid
  obtain ⟨reached,_,census⟩ := (NativeClassCensus14.atom (im := im.atom.parser)
    (m := m) (a := addr) (owner := owner) ready valid.exact vacant live exclusive related width
    found bracket space).2 result ran
  obtain ⟨head,w,v,_,_,_,edge⟩ := reached
  cases result with
  | error e d =>
    cases out with
    | normal next => exact False.elim exit
    | diagnostic next =>
      obtain ⟨_,state,_⟩ := exit
      refine ⟨?_,?_,?_,?_⟩
      · rw [arena,state]; exact census
      · rw [arena,state]; exact old.future
      · rw [arena,state]; exact old.loans
      · rw [Owners,state]; rfl
  | ok last stop d =>
    obtain ⟨_,_,_,_,post⟩ := edge
    cases out with
    | diagnostic next => exact False.elim exit
    | normal next =>
      obtain ⟨⟨t,z,_,got,same,state,_⟩,_⟩ := exit
      cases got
      refine ⟨?_,?_,?_,?_⟩
      · rw [arena,state]; exact census
      · rw [arena,state]; exact old.future
      · rw [arena,state]; exact old.loans
      · rw [Owners,state]
        refine ⟨span cursor stop d,?_,rfl,post.fresh,post.owned⟩
        rw [same]
        exact onLook_expr _ _ _ _ _

end RegexRel.SourceMatch.Trust.NativeRepeatCensus14
