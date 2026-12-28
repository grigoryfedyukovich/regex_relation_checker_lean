module

public import RegexRel.SourceMatch.Trust.NativeJointRelease14

/-! A decoded parts record supplies the transition label. Follow the
caller's actual moved operand through release and is_empty. The probe
observes the resulting label before the push or drop continuation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointTransition14

open NativeVecPayStore14 (State withArena)
open NativeUseClone14 (Handoff arguments)
open NativeJointHandoff14 (Ready selected after)
open NativeJointCursor14 (Active)
open NativeJointLabel14 (Label)
open NativeJointScoped14 (Back replace)
open NativeJointRelease14 (Two retained settled released)
open NativeJointProbe14 (probe tested)
open NativeLoan14 (Place Pointer)
open NativeDomainOwners14 (releaseLocal)
open NativeRepeatReturn14 (Expr)
open MirFrame14 (Frame)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open NativeSuffix14 (Space)
open NativeUseEmpty14 (Value returned)

def argument (h : Handoff) : Option (Frame Value) := do
  let .owned p ← h.callee 4 | none
  return MirFrame14.put (fun _ => none) 4 (some (.owner p))

structure Result where
  call : Handoff
  slot : Place
  branch : Nat
  answers : List Bool
  parts : State

def run (s : State) (i dest b src dst : Nat) (letters : List Scalar) : Option Result := do
  let h ← NativeJointHandoff14.select s i dest b src dst
  let t ← releaseLocal h.copied.state h.receiver
  let f ← argument h
  let out ← NativeUseEmpty14.run t f
  let .owner p ← out.frame 4 | none
  let (bits,u) ← if letters = [] then some ([],out.state) else probe out.state p letters
  return ⟨h,p,out.block,bits,withArena s (replace (after s h).arena u)⟩

structure Observed (s : State) (xs : List Expr) (c : Cursor Policy) (loans gen)
    (x : Expr) (rows : List Interval) (b src dst : Nat) (letters : List Scalar) (o : Result) : Prop where
  clone : Ready s xs c loans gen x rows b src dst o.call
  passed : o.slot = o.call.copied.owner
  switch : o.branch = if rows.isEmpty then 4 else 2
  answers : o.answers = letters.map (RustIntervals.test rows)
  keys : o.parts.arena.kept = o.slot :: s.arena.kept
  buffer : o.parts.buffer = s.buffer
  history : NativeVecPayStore14.Carries s.arena o.parts.arena
  kept : Two o.parts xs c loans gen x o.slot rows

set_option maxHeartbeats 1200000 in
theorem execute {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {rows : List Interval} {i dest : Nat} (b src dst : Nat) (letters : List Scalar)
    (h : Active s xs c loans gen) (index : xs[i]? = some x)
    (label : Label s.arena x rows) (space : Space s.arena.limit dest rows.length) :
    ∃ o, run s i dest b src dst letters = some o ∧
      o.parts.arena.limit = NativeSuffix14.endAddress dest rows.length ∧
      Observed s xs c loans gen x rows b src dst letters o := by
  obtain ⟨call,picked,front,ready⟩ := selected b src dst h index label space
  obtain ⟨t,closed,_,history,both⟩ := released label ready
  let p := call.copied.owner
  let f := MirFrame14.put (fun _ => none) 4 (some (Value.owner p))
  have arg : argument call = some f := by rw [argument,ready.frame]; rfl
  obtain ⟨u,ran,back,read,own,frame⟩ := NativeJointEmpty14.switched (f := f)
    both.active.shared.storage.census both.tracked both.owned both.cloned label.normalized
    rfl ⟨rfl,rfl⟩
  have next := retained both back own read
  change NativeUseEmpty14.run t f = _ at ran
  change (returned f rows.isEmpty) 4 = some (.owner p) at frame
  by_cases absent : letters = []
  · subst letters
    refine ⟨⟨call,p,if rows.isEmpty then 4 else 2,[],
      withArena s (replace (after s call).arena u)⟩,?_,front,ready,rfl,rfl,rfl,rfl,rfl,
      NativeJointHandoff14.compose history back.carries,next⟩
    simp [run,picked,closed,arg,ran,frame]
  obtain ⟨z,seen,last,readBack,ownership,_⟩ := tested letters
    next.active.shared.storage.census next.tracked next.owned next.cloned label.normalized
  have result := retained next last ownership readBack
  refine ⟨⟨call,p,if rows.isEmpty then 4 else 2,letters.map (RustIntervals.test rows),
    withArena s (replace (after s call).arena z)⟩,?_,front,ready,rfl,rfl,rfl,rfl,rfl,
    NativeJointHandoff14.compose history (NativeJointHandoff14.compose back.carries last.carries),result⟩
  change probe u p letters = _ at seen
  simp [run,picked,closed,arg,ran,frame,absent,seen]

end RegexRel.SourceMatch.Trust.NativeJointTransition14
