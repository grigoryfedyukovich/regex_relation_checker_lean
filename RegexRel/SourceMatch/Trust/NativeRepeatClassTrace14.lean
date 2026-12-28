module

public import RegexRel.SourceMatch.Trust.NativeRepeatClassExit14

/-! Compare the observable values after repetition has taken ownership.
The equality includes every admitted request and the complete halt
(including the first refused cut and enclosing context). -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatClassTrace14

open NativeRepeatClass14
open NativeRepeatClassExit14 (observe project Exit finish_eq)
open NativeParserStore14 (Arena Physical)
open NativeParserSite14 (Image)
open NativeParserFrame14 (classRoom VacantAbove)
open NativeClassScan14 (InputCell)
open NativeClassEnd14 (ReturnedClass view)
open NativeClassSurvivors14 (Restored)
open NativeClassReserve14 (quick)
open MirPaid14 (Exec Meter)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

theorem transfer (x : Exec α) (f : α → Option β) (v : α → Exec γ) (h : β → Option δ)
    (g : γ → Option δ) (total : ∀ a, ∀ (_got : x.output = .ok (some a)),
      ∃ b c, f a = some b ∧ v a = MirPaid14.pure c ∧ h b = g c) :
    continueWith h (continueWith f x) = continueWith g (MirPaid14.bind x v) := by
  rcases x with ⟨paid,halt|out⟩
  · rfl
  cases out with
  | none => simp [Except.map,continueWith,MirPaid14.bind,MirPaid14.lift,Journal.Receipt.bind,
      Journal.Receipt.pure,Journal.Receipt.prepend]
  | some a =>
    obtain ⟨b,c,fb,vc,eq⟩ := total a rfl
    simp [Except.map,continueWith,MirPaid14.bind,vc,fb,eq,MirPaid14.pure,Journal.Receipt.bind,
      Journal.Receipt.pure,Journal.Receipt.prepend]

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {b cap : Nat} {a : Arena} {s : Physical} {r : Ref}
  {cell : InputCell} {cursor : Cursor Policy}

theorem trace (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) :
    continueWith (observe b r) (run im b cap a m addr owner s r cell) =
      continueWith project (NativeClassParser14.reference im.atom.parser.cls.parser m addr r
        cursor.pos owner (updated cell cursor) cursor.config.alphabet) := by
  obtain ⟨executed,compared,_⟩ :=
    execution im m addr owner room fresh valid live exclusive related width found bracket space
  rw [executed,← compared]
  apply transfer
  intro result ran
  obtain ⟨out,v,finished,_,projection,seen⟩ :=
    finish_eq im m addr owner room fresh valid live exclusive related width found bracket space ran
  exact ⟨out,v,finished,projection,seen⟩

theorem returned (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (bracket : e.character = '[')
    (space : quick a.limit (cursor.input.toList.length+1) < 2^63) {out : Result}
    (runEq : (run im b cap a m addr owner s r cell).output = .ok (some out)) :
    ∃ result, (rawRun im b cap a m addr owner s r cell cursor).output = .ok (some result) ∧
      Restored (caller b cap a s r cursor) result ∧ Exit b cap a s r cursor result out := by
  obtain ⟨executed,_,history⟩ :=
    execution im m addr owner room fresh valid live exclusive related width found bracket space
  rw [executed,continueWith] at runEq
  cases ran : (rawRun im b cap a m addr owner s r cell cursor).output with
  | error halt => simp [Except.map,ran] at runEq
  | ok val =>
    cases val with
    | none => simp [Except.map,ran] at runEq
    | some result =>
      obtain ⟨z,v,finished,exit,_⟩ :=
        finish_eq im m addr owner room fresh valid live exclusive related width found bracket space ran
      simp [Except.map,ran,finished] at runEq
      subst out
      exact ⟨result,rfl,(history _ ran).2,exit⟩

end RegexRel.SourceMatch.Trust.NativeRepeatClassTrace14
