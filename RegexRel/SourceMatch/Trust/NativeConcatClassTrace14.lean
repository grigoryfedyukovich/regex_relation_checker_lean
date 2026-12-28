module

public import RegexRel.SourceMatch.Trust.NativeConcatClass14

/-! Recover rows from the last appended item or the retained quantifier
operand. Compare the whole receipt to the typed input-level class parser
while preserving the arena invariant for either normal outcome. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatClassTrace14

open NativeConcatClass14 (First finish run inspect arena Result)
open NativeConcatFrame14 (EntryState childBase)
open NativeParserStore14 (Arena)
open NativeParserSite14 (Image)
open NativeRepeatClass14 (continueWith)
open NativeRepeatClassExit14 (observe project expression)
open NativeClassReserve14 (quick)
open MirBorrow14 (read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open MirPaid14 (Meter Exec)

theorem map_eq (x : Exec α) (f : α → Option β) (h : β → Option γ) (g : α → Option γ)
    (total : ∀ a, ∀ (_got : x.output = .ok (some a)), ∃ b, f a = some b ∧ h b = g a) :
    continueWith h (continueWith f x) = continueWith g x := by
  rcases x with ⟨paid,halt|out⟩
  · rfl
  cases out with
  | none => rfl
  | some a =>
    obtain ⟨b,fb,eq⟩ := total a rfl
    simp [continueWith,Except.map,fb,eq]

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {base cap : Nat} {a : Arena} {e : EntryState} {cursor : Cursor Policy}

theorem transfer (h : First base cap e) (valid : a.Valid)
    (live : read e.cell e.receiver = some cursor) (exclusive : e.receiver.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {tok : Entry} (found : peek cursor.input cursor.pos = some tok) (bracket : tok.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) {child : NativeRepeatClass14.Result}
    (ran : (NativeRepeatClass14.run im (childBase base) cap a m addr owner e.stack e.receiver e.cell).output =
      .ok (some child)) :
    ∃ out, finish base cap e child = some out ∧ arena out = NativeRepeatCensus14.arena child ∧
      inspect base e out = observe (childBase base) e.receiver child := by
  obtain ⟨result,_,_,exit⟩ := NativeRepeatClassTrace14.returned im m addr owner h.room h.fresh
    valid live exclusive related width found bracket space ran
  cases result with
  | error fault z =>
    cases child with
    | normal next => exact False.elim exit
    | diagnostic next =>
      obtain ⟨block,_,slot,_⟩ := exit
      obtain ⟨t,back,ret,_⟩ := NativeConcatClass14.error h next fault block slot
      exact ⟨.diagnostic t next.state 34,back,rfl,by simp [inspect,observe,ret,slot]⟩
  | ok last stop d =>
    cases child with
    | diagnostic next => exact False.elim exit
    | normal next =>
      obtain ⟨success,_⟩ := exit
      obtain ⟨step,back,effect⟩ := NativeConcatApply14.apply_exact h.room h.fresh h.ready success
      refine ⟨.ok step,by simp [finish,back],?_⟩
      cases step with
      | pending z =>
        obtain ⟨t,y,_,got,_,state,_⟩ := success
        cases got
        exact ⟨effect.2.2.1.trans (congrArg Prod.snd state).symm,by
          unfold NativeConcatApply14.applyChild at back
          split at back
          · simp at back
          · cases back; rfl⟩
      | appended out =>
        obtain ⟨t,y,_,got,same,state,parent,_⟩ := success
        cases got
        have expr : expression (childBase base) next.block next.stack =
            some (NativeRepeatClass14.span cursor stop d) := by
          rw [same]
          exact NativeRepeatClassExit14.onLook_expr _ _ _ _ _
        obtain ⟨_,facts⟩ := effect
        refine ⟨facts.data.trans (congrArg Prod.snd state).symm,?_⟩
        simp only [inspect,observe,facts.items,h.empty,List.nil_append,List.getLast?_singleton,expr,
          Bind.bind,Option.bind_some,facts.live,parent]
        rw [facts.data,state]

theorem trace (h : First base cap e) (valid : a.Valid)
    (live : read e.cell e.receiver = some cursor) (exclusive : e.receiver.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {tok : Entry} (found : peek cursor.input cursor.pos = some tok) (bracket : tok.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) :
    continueWith (inspect base e) (run im base cap a e m addr owner) =
      continueWith project (NativeClassParser14.reference im.atom.parser.cls.parser m addr e.receiver
        cursor.pos owner (updated e.cell cursor) cursor.config.alphabet) := by
  rw [run,ite_eq_left h.called,← NativeRepeatClassTrace14.trace im m addr owner h.room h.fresh
    valid live exclusive related width found bracket space]
  apply map_eq
  intro child got
  obtain ⟨out,done,_,seen⟩ := transfer im m addr owner h valid live exclusive related width found bracket space got
  exact ⟨out,done,seen⟩

theorem restore (h : First base cap e) (valid : a.Valid)
    (live : read e.cell e.receiver = some cursor) (exclusive : e.receiver.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {tok : Entry} (found : peek cursor.input cursor.pos = some tok) (bracket : tok.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) {out : Result}
    (ran : (run im base cap a e m addr owner).output = .ok (some out)) :
    (arena out).Valid ∧ NativeHistory14.Future a.u.owners (arena out).u.owners ∧
      NativeClassKept14.Kept a.u (arena out).u a.kept := by
  rw [run,ite_eq_left h.called,continueWith] at ran
  cases result : (NativeRepeatClass14.run im (childBase base) cap a m addr owner
      e.stack e.receiver e.cell).output with
  | error halt => simp [Except.map,result] at ran
  | ok val =>
    cases val with
    | none => simp [Except.map,result] at ran
    | some child =>
      obtain ⟨z,done,unchanged,_⟩ :=
        transfer im m addr owner h valid live exclusive related width found bracket space result
      simp [Except.map,result,done] at ran
      subst out
      rw [unchanged]
      have ok := NativeRepeatCensus14.restore im m addr owner h.room h.fresh valid live exclusive
        related width found bracket space result
      exact ⟨ok.valid,ok.future,ok.preserved⟩

end RegexRel.SourceMatch.Trust.NativeConcatClassTrace14
