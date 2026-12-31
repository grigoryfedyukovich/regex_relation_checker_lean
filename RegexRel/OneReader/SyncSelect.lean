import RegexRel.OneReader.ClosedTreeBorrow
import RegexRel.OneReader.SyncWorker
import RegexRel.OneReader.SyncReport
import RegexRel.OneReader.SyncValidation

/-! Private observers for the Match journals. The pinned local layout must
leave room for each observer. Only the caller of the default backend and
the default backend's own worker receive the timed trace. -/
namespace RegexRel.OneReader.ClosedRegistry.Sync
open ValueMemory ClosedImage
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

inductive Caller where
  | core
  | relationCore
  | backend
  | worker
  | other

/-- Lowest private slot for each observed direct frame. -/
def firstSlot (name : String) : Option Nat :=
  if name = SyncWorker.workerName then some 91
  else if name = SyncWorker.backendName then some 94
  else if name = SyncValidation.validatorName ∨ SyncReport.recorded name = true then some 198
  else none

def available (pin img : Array String) (name : String) : Bool :=
  match firstSlot name with
  | none => true
  | some k =>
    match directBody pin img name with
    | none => false
    | some b => b.locals.all (fun x => decide (x.1 < k))

theorem slot_private {pin img n k} (gate : available pin img n = true)
    (bound : firstSlot n = some k) :
    ∃ b, directBody pin img n = some b ∧
      (∀ l ∈ b.locals, l.1 < k) ∧ k ≤ 198 ∧ 200 < ClosedStack.width b := by
  have small : k ≤ 198 := by
    unfold firstSlot at bound
    split at bound
    · cases bound; decide
    split at bound
    · cases bound; decide
    split at bound
    · cases bound; decide
    contradiction
  simp only [available,bound] at gate
  split at gate
  · contradiction
  · rename_i b found
    exact ⟨b,found,fun l h => of_decide_eq_true (List.all_eq_true.mp gate _ h),
      small,ClosedStack.cast_private b⟩

def observeFrame (owner : Caller) (n : String) (args : List Val) (s : Store) (f : Frame) : Frame :=
  match owner with
  | .core =>
    let g := if n = SyncWorker.backendName then SyncWorker.instrumentFrame n f else f
    SyncValidation.instrumentFrame n args (SyncReport.instrumentFrame n g)
  | .relationCore => if n = "build_refusal_report" then SyncReport.relationRefusalFrame f else f
  | .backend => if n = SyncWorker.workerName then SyncWorker.instrumentFrame n f else f
  | .worker => SyncWorker.protectCaller s f
  | .other => f

theorem observeFrame_shape (owner : Caller) (n : String) (args : List Val) (s : Store) (f : Frame) :
    let g := observeFrame owner n args s f
    g.code = f.code ∧ g.fuel = f.fuel ∧ g.pc = f.pc ∧ g.callee = f.callee := by
  cases owner with
  | core | backend => simp only [observeFrame]; split <;> simp
  | relationCore => simp only [observeFrame]; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | worker | other => exact ⟨rfl,rfl,rfl,rfl⟩

def directWorld (n : String) (base : World) :=
  SyncValidation.instrumentWorld n (SyncReport.instrumentWorld n (SyncWorker.instrumentWorld n base))

def prepare (pin img : Array String) (owner : Caller) (n : String) (args : List Val)
    (s : Store) (f : Frame) : Option Frame :=
  if available pin img n then
    (prepared pin img n f).map (observeFrame owner n args s)
  else none

theorem prepare_spec {pin img owner n args s f g}
    (chosen : prepare pin img owner n args s f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ available pin img n = true ∧
      ∃ h, prepared pin img n f = some h ∧ g = observeFrame owner n args s h := by
  unfold prepare at chosen
  split at chosen
  · rename_i gate
    obtain ⟨h,preparedOk,rfl⟩ := Option.map_eq_some_iff.mp chosen
    have eq := prepared_code preparedOk
    have shape := observeFrame_shape owner n args s h
    exact ⟨shape.1.trans eq.1,shape.2.2.1.trans eq.2.1,gate,h,preparedOk,rfl⟩
  · contradiction

end RegexRel.OneReader.ClosedRegistry.Sync
