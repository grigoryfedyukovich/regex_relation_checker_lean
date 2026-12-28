module

public import RegexRel.SourceMatch.Trust.NativeUseBoundary14
public import RegexRel.SourceMatch.Trust.NativeUseRepresentative14

/-! Evaluate the inner representative predicate against an ordered list
of projected places. Read the captured character from the same four bytes
on every invocation, including across unsuccessful earlier queries. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUsePredicate14

open NativeUseBoundary14 (Label Labels)
open NativeUseBorrow14 (Restored)
open NativeDomainOwners14 (State releaseLocal)
open NativeParserStore14 (Arena)
open NativeLoan14 (Place Pointer borrow)
open NativeUseRepresentative14 (Value returned response)
open MirIntervalBytes14 (readBytes encode32)
open NativeReceiverBytesLayout14 (scalarWord)
open RustAstAdapter (CheckedSet)
open RustDebugChar (ofChar)

def frame (addr : Nat) : MirFrame14.Frame Value :=
  MirFrame14.args [.closure addr,.element 0]

def call (s : State) (addr : Nat) (p : Place) : Option (Bool × State) := do
  let (ptr,m) ← borrow s.owners p.address p .shared
  let r ← NativeUseRepresentative14.run ⟨s.bytes,m⟩ [ptr] (frame addr)
  let answer ← response r
  let t ← releaseLocal r.state ptr
  return (answer,t)

theorem shared {s : State} {p : Place} {ptr : Pointer} {m}
    (issued : borrow s.owners p.address p .shared = some (ptr,m)) : ptr.loan.kind = .shared := by
  unfold borrow at issued
  obtain ⟨_,_,issued⟩ := Option.bind_eq_some_iff.mp issued
  split at issued <;> cases issued
  rfl

theorem called {a : Arena} {p x addr c} (v : a.Valid) (h : Label a p x)
    (loaded : readBytes a.u.bytes addr 4 = some (encode32 (scalarWord c))) :
    ∃ t, call a.u addr p = some (RustIntervals.test x.val (ofChar c),t) ∧
      Restored a.u t a.kept a.limit := by
  obtain ⟨ptr,m,checked,t,issued,hit,closed,scopeProof⟩ :=
    NativeUseBorrow14.query_exact v.heap v.fence h.member h.owned h.loaded h.normalized (ofChar c)
  have ran := NativeUseRepresentative14.run_path (s := ⟨a.u.bytes,m⟩) (addr := addr)
    (f := frame addr) (items := [ptr]) (i := 0) rfl rfl rfl ⟨rfl,rfl,rfl,rfl⟩
    loaded (shared (s := a.u) issued) hit
  refine ⟨t,?_,scopeProof.restored⟩
  simp [call,issued,ran,response,returned,closed]

def any (addr : Nat) : List Place → State → Option (Bool × State)
  | [],s => some (false,s)
  | p::ps,s => do
    let (yes,t) ← call s addr p
    if yes then return (true,t)
    else any addr ps t

theorem tested {a : Arena} {ps xs addr c} (v : a.Valid) (ls : Labels a ps xs)
    (loaded : readBytes a.u.bytes addr 4 = some (encode32 (scalarWord c))) :
    ∃ t, any addr ps a.u = some (xs.any (fun x => RustIntervals.test x.val (ofChar c)),t) ∧
      Restored a.u t a.kept a.limit := by
  induction ps generalizing xs a with
  | nil => cases ls; exact ⟨a.u,rfl,Restored.refl v.heap v.fence⟩
  | cons p ps ih =>
    cases ls with
    | @cons _ x _ xs first rest =>
      obtain ⟨t,ran,post⟩ := called v first loaded
      cases hit : RustIntervals.test x.val (ofChar c) with
      | true => exact ⟨t,by simp [any,ran,hit],post⟩
      | false =>
        have bytes : readBytes t.bytes addr 4 = some (encode32 (scalarWord c)) := by
          rw [post.bytes,loaded]
        obtain ⟨u,done,last⟩ := ih (NativeJointRestore14.carries v post).valid (rest.later post) bytes
        change any addr ps t = _ at done
        exact ⟨u,by simp [any,ran,hit,done],post.trans last⟩

end RegexRel.SourceMatch.Trust.NativeUsePredicate14
