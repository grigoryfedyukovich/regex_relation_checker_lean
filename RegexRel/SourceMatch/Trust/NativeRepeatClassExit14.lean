module

public import RegexRel.SourceMatch.Trust.NativeRepeatClass14

/-! Read the observable class result from repetition, after the pop,
Try and any lookahead. Re-read the rows via the owner that is actually
in the returned stack. The typed comparison forgets the temporary token
number but retains the scalar cursor and the entire allocation receipt. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatClassExit14

open NativeRepeatClass14
open NativeParserStore14 (Arena Physical class_ready)
open NativeParserSite14 (Image)
open NativeParserWire14 (Success)
open NativeParserFrame14 (repeatFrame classFrame classRoom VacantAbove)
open NativeClassScan14 (InputCell)
open NativeClassEnd14 (ReturnedClass View view)
open NativeClassOutcome14 (Reached)
open NativeClassReserve14 (quick)
open NativeRepeatReturn14 (Expr Look onLook scalarTarget)
open MirPaid14 (Exec Meter)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek currentOffset)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

abbrev Observation := ParserSites.Result (Nat × List Interval)

def project : ParserSites.Result View → Option Observation
  | .ok v => some (.ok (v.stop,v.rows))
  | .error e => some (.error e)

def expression (b block : Nat) (t : Physical) : Option Expr := do
  if block = 59 then
    let .initialized (.result (.ok x)) := t b | none
    return x
  else
    let .initialized (.expr x) := t (b+2) | none
    return x

def observe (b : Nat) (r : Ref) : Result → Option Observation
  | .normal out => do
    let x ← expression b out.block out.stack
    let last ← read out.state.1 r
    let rows ← out.state.2.u.read x.place
    return .ok (last.pos,rows)
  | .diagnostic out => do
    let .initialized (.result (.error e)) := out.stack b | none
    return .error e

theorem onLook_expr (b : Nat) (t : Physical) (x : Expr) (after : σ) (look : Look) :
    expression b (onLook (repeatFrame b) t x after look).block
      (onLook (repeatFrame b) t x after look).stack = some x := by
  by_cases bare : NativeRepeatReturn14.lookTarget look = 9
  · obtain ⟨block,ret,_⟩ :=
      NativeRepeatReturn14.onLook_plain (repeatFrame b) t x after look bare
    change (onLook (repeatFrame b) t x after look).stack b = _ at ret
    simp [expression,block,ret]
  cases look with
  | none => exact False.elim (bare rfl)
  | some pair =>
    obtain ⟨off,c⟩ := pair
    change scalarTarget c ≠ 9 at bare
    obtain ⟨block,_,expr,_⟩ :=
      NativeRepeatReturn14.onLook_quantifier (repeatFrame b) t x after off c bare
    have ne : scalarTarget c ≠ 59 := by
      have cases' := NativeRepeatReturn14.scalarTarget_cases c
      simp at cases'
      omega
    change (onLook (repeatFrame b) t x after (some (off,c))).stack (b+2) = _ at expr
    simp [expression,block,ne,expr]

def Exit (b cap : Nat) (a : Arena) (s : Physical) (r : Ref) (cursor : Cursor Policy) :
    ReturnedClass → Result → Prop
  | .ok last stop d, .normal next =>
    Success b cap s r (span cursor stop d) last {cursor with pos := stop} (hold a d) (some next) ∧
    d.limit ≤ quick a.limit (cursor.input.toList.length+1)
  | .error e z, .diagnostic next =>
    next.block = 59 ∧ next.state = clean a z ∧
    next.stack b = .initialized (.result (.error e)) ∧ next.stack (b+4) = .moved ∧
    NativeParserResume14.Outside b cap s next.stack
  | _,_ => False

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {b cap : Nat} {a : Arena} {s : Physical} {r : Ref}
  {cell : InputCell} {cursor : Cursor Policy}

theorem finish_eq (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) {result : ReturnedClass}
    (ran : (rawRun im b cap a m addr owner s r cell cursor).output = .ok (some result)) :
    ∃ out v, finish im b cap a (entered b s r cell cursor) result = some out ∧
      Exit b cap a s r cursor result out ∧ view result = MirPaid14.pure v ∧
      observe b r out = project v := by
  have reached := ((execution im m addr owner room fresh valid live exclusive related width
    found bracket space).2.2 result ran).1
  obtain ⟨head,w,v,_,_,_,edge⟩ := reached
  cases result with
  | error e z =>
    obtain ⟨_,effect⟩ := edge
    obtain ⟨out,done,block,state,ret,moved,away⟩ := NativeParserWire14.residual im room fresh r
      (lo cursor) e (clean a z)
    refine ⟨.diagnostic out,.error e,?_,⟨block,state,ret,moved,away⟩,rfl,?_⟩
    · simp [finish,effect.block,entered,stack,done]
    · simp [observe,ret,project]
  | ok last stop d =>
    obtain ⟨_,closing,_,_,post⟩ := edge
    obtain ⟨ready,_⟩ := class_ready s r (lo cursor) room valid
    obtain ⟨rd,bound⟩ := NativeClassNext14.returned m addr r owner cell
      (caller b cap a s r cursor) cursor im.atom.parser ready live exclusive related width
      found bracket space ran
    obtain ⟨t,out,readyBack,done,same,state,parent,expired,away⟩ :=
      NativeParserWire14.nested im room fresh rd exclusive related (lo cursor)
        (span cursor stop d) (hold a d)
    have placed := post.placed
    rw [closing] at placed
    change d.out.stack (classFrame b).base =
      .initialized (.ok d.result (lo cursor) (currentOffset cursor.input stop)) at placed
    refine ⟨.normal out,.ok ⟨last,stop,(d.out.state.read d.result).getD []⟩,?_,⟨⟨t,out,readyBack,rfl,same,state,parent,expired,away⟩,bound⟩,?_,?_⟩
    · unfold span at done
      simp [finish,post.next,entered,stack,placed,done]
    · rw [view,NativeClassCompare14.observe,post.read,MirPaid14.lift_some]
      rfl
    · have ex : expression b out.block out.stack = some (span cursor stop d) := by
        rw [same]
        exact onLook_expr _ _ _ _ _
      simp only [observe,ex,parent,Option.bind_some,Bind.bind]
      simp [state,span,hold,post.read,project]

end RegexRel.SourceMatch.Trust.NativeRepeatClassExit14
