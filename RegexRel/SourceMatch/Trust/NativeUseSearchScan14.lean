module

public import RegexRel.SourceMatch.Trust.NativeUseSearchAttempt14
public import RegexRel.RustSearchExpand

/-! Compare an entire physical representative scan with the typed
    expansion loop. A failed poll consumes the physical IntoIter item
    while reporting the same pending logical suffix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScan14

open NativeDomainOwners14 (State)
open NativeUseSearchAttempt14 (Layout)
open NativeUseSearchNext14 (Views Frame)
open NativeUseSearchRegister14 (Layouts)
open RustSearchExpand (ObservationSupply)
open RustSearchMachine (Profile Query)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Program)

structure Context (query : Query) where
  advance : AdvancePlan
  program : Program
  service : KeyServices14.Service
  frame : Frame
  profile : Profile query
  views : Views query
  layout : Layout
  parent : Nat
  clock : ObservationSupply
  allocation : Nat → Layouts

structure Cursor where
  state : State
  addresses : List Nat
  observations : Nat

def Cursor.next (before : Cursor) (s : State) (addresses : List Nat) : Cursor :=
  ⟨s,addresses,before.observations+1⟩

inductive Report where
  | complete (after : Cursor)
  | timeout (after : Cursor)
  | limit (after : Cursor)

def head {query : Query} (ctx : Context query) (cursor : Cursor) :
    Option NativeUseSearchAttempt14.Result :=
  NativeUseSearchAttempt14.run ctx.advance ctx.program ctx.service ctx.frame query ctx.profile ctx.views
    cursor.state ctx.layout ctx.parent (ctx.clock cursor.observations) cursor.addresses
    (ctx.allocation cursor.observations)

def run {query : Query} (ctx : Context query) : Nat → Cursor → Option Report
  | 0, _ => none
  | fuel+1, cursor => do
    match ← head ctx cursor with
    | .done _ => return .complete cursor
    | .timeout item _ => return .timeout (cursor.next item.state cursor.addresses)
    | .attempted (.limit s addresses) _ _ => return .limit (cursor.next s addresses)
    | .attempted (.duplicate s addresses) _ _
    | .attempted (.queued _ s addresses) _ _ => run ctx fuel (cursor.next s addresses)

inductive Trace {query : Query} (ctx : Context query) (cap deadline : Nat) :
    Cursor → RustSearchInit.State query → List Scalar → Report → RustSearchExpand.Result query → Prop where
  | done {cursor before}
      (executed : head ctx cursor = some (.done (NativeUseSearchGenerate14.resumeBlock query))) :
      Trace ctx cap deadline cursor before [] (.complete cursor) (.complete before)
  | timeout {cursor before letter later item}
      (late : deadline ≤ ctx.clock before.observations)
      (executed : head ctx cursor = some (.timeout item (NativeUseSearchGenerate14.timeoutBlock query))) :
      Trace ctx cap deadline cursor before (letter::later)
        (.timeout (cursor.next item.state cursor.addresses)) (.timeout (RustSearchExpand.poll before) (letter::later))
  | limit {cursor before after letter later s addresses made}
      (live : ctx.clock before.observations < deadline)
      (executed : head ctx cursor = some (.attempted (.limit s addresses) letter made))
      (attempted : RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (.limit after)) :
      Trace ctx cap deadline cursor before (letter::later) (.limit (cursor.next s addresses)) (.limit after later)
  | duplicate {cursor before after letter later s addresses made physical semantic}
      (live : ctx.clock before.observations < deadline)
      (executed : head ctx cursor = some (.attempted (.duplicate s addresses) letter made))
      (attempted : RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (.duplicate after))
      (rest : Trace ctx cap deadline (cursor.next s addresses) after later physical semantic) :
      Trace ctx cap deadline cursor before (letter::later) physical semantic
  | queued {cursor before after letter later id s addresses made physical semantic}
      (live : ctx.clock before.observations < deadline)
      (executed : head ctx cursor = some (.attempted (.queued id s addresses) letter made))
      (attempted : RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (.queued id after))
      (rest : Trace ctx cap deadline (cursor.next s addresses) after later physical semantic) :
      Trace ctx cap deadline cursor before (letter::later) physical semantic

theorem Trace.runs {query : Query} {ctx : Context query} {cap deadline fuel : Nat}
    {cursor : Cursor} {before : RustSearchInit.State query} {letters : List Scalar}
    {physical : Report} {semantic : RustSearchExpand.Result query}
    (trace : Trace ctx cap deadline cursor before letters physical semantic)
    (enough : letters.length < fuel) :
    run ctx fuel cursor = some physical ∧
      RustSearchExpand.run ctx.profile cap ctx.parent deadline ctx.clock letters before = some semantic := by
  induction trace generalizing fuel with
  | done ran =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => exact ⟨by simp [run,ran],rfl⟩
  | timeout late ran =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => exact ⟨by simp [run,ran],by simp [RustSearchExpand.run,late]⟩
  | limit live ran hit =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      exact ⟨by simp [run,ran],by simp [RustSearchExpand.run,Nat.not_le_of_gt live,hit]⟩
  | duplicate live ran hit _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨next,rest⟩ := ih (by simpa using enough)
      exact ⟨by simp [run,ran,next],by simp [RustSearchExpand.run,Nat.not_le_of_gt live,hit,rest]⟩
  | queued live ran hit _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨next,rest⟩ := ih (by simpa using enough)
      exact ⟨by simp [run,ran,next],by simp [RustSearchExpand.run,Nat.not_le_of_gt live,hit,rest]⟩

theorem trace_from_head {query : Query} {ctx : Context query} {cap deadline : Nat}
    {cursor : Cursor} {before : RustSearchInit.State query} {letter : Scalar} {later : List Scalar}
    {key : RustSearchMachine.Key query} {outcome : NativeUseSearchCommit14.Outcome}
    (live : ctx.clock before.observations < deadline)
    (executed : head ctx cursor = some (.attempted outcome letter (before.generated+1)))
    (attempted : RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
      some (outcome.abstract (RustSearchExpand.poll before)
        (NativeUseSearchRegister14.child (ctx.allocation cursor.observations) ctx.parent letter) key))
    (continues : ∀ s addresses, (∃ id, outcome = .queued id s addresses) ∨ outcome = .duplicate s addresses →
      ∃ physical semantic,
        Trace ctx cap deadline (cursor.next s addresses)
          ⟨NativeUseSearchCommitGrowth14.Attempt.store
            (outcome.abstract (RustSearchExpand.poll before)
              (NativeUseSearchRegister14.child (ctx.allocation cursor.observations) ctx.parent letter) key),
            before.generated+1,before.observations+1⟩ later physical semantic) :
    ∃ physical semantic, Trace ctx cap deadline cursor before (letter::later) physical semantic := by
  cases outcome with
  | duplicate s addresses =>
    obtain ⟨physical,semantic,rest⟩ := continues s addresses (Or.inr rfl)
    exact ⟨physical,semantic,.duplicate live executed attempted rest⟩
  | limit s addresses => exact ⟨_,_,.limit live executed attempted⟩
  | queued id s addresses =>
    obtain ⟨physical,semantic,rest⟩ := continues s addresses (Or.inl ⟨id,rfl⟩)
    exact ⟨physical,semantic,.queued live executed attempted rest⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchScan14
