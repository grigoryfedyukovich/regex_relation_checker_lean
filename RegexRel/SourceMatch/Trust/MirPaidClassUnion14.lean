module

public import RegexRel.SourceMatch.Trust.MirPaidAgreement14
public import RegexRel.SourceMatch.Trust.MirClassLower14

/-! Meter a typed class union using lengths of the actual typed operand
and accumulator. Capacity is the logical owner reservation inherited
from the previous union; it is not recomputed from a completed union.
The union body and its drops occur only after admission. The reference
frame (which contains the completed mathematical union) appears only
in statements. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassUnion14

open MirPaid14 (Exec Meter lift)
open MirPaidAgreement14 (Agrees)
open MirNormalization14 (WordInterval project)
open ClassUnionStorage (Buffer)
open RegexSourceLanguage (ClassItem Policy)
open MatchRelB2MirEndpoint (Address)
open ParserClassTimeline (Cut)

structure State where
  words : List WordInterval
  capacity : Nat

def State.view (s : State) : Buffer := ⟨s.words.map project,s.capacity⟩
def State.empty : State := ⟨[],0⟩

def request (item : ClassItem) (s : State) (incoming : List WordInterval) : ClassAllocation.Request :=
  ⟨match item with | .unit _ => 69 | .range _ _ => 65,s.words.length,incoming.length⟩

def peak (item : ClassItem) (s : State) (incoming : List WordInterval) : Nat :=
  8 * s.capacity + 8 * ClassUnionBudget.operandCapacity item incoming.length +
    8 * ClassUnionBudget.endpointSlots item + 8 * (request item s incoming).slots

def cut (cursor : Nat) (item : ClassItem) (s : State) (incoming : List WordInterval) : Cut :=
  .union cursor (request item s incoming).classBlock (request item s incoming).slots (peak item s incoming)

def after (item : ClassItem) (s : State) (incoming : List WordInterval) (out : MirClassFold14.Step) : State :=
  ⟨out.value,(request item s incoming).slots⟩

def step (m : Meter) (p : ClassCompilation.Program) (cursor owner : Nat)
    (s : State) (item : ClassItem) (incoming : List WordInterval) : Exec State :=
  if 2^63 ≤ 8 * (request item s incoming).slots then lift none
  else Journal.issue m.fails m.parents (cut cursor item s incoming) fun _ =>
    lift ((MirClassFold14.step p owner s.words item incoming).map (after item s incoming))

theorem request_exact (item : ClassItem) (s : State) (incoming : List WordInterval) :
    request item s incoming = ClassAllocation.request item s.view.rows (incoming.map project) := by
  cases item <;> simp [request,ClassAllocation.request,State.view]

theorem cut_exact (cursor : Nat) (item : ClassItem) (s : State) (incoming : List WordInterval) :
    cut cursor item s incoming =
      ParserClassTimeline.unionCut cursor (ClassUnionBudget.makeFrame item s.view (incoming.map project)) := by
  rw [cut,peak,request_exact]
  simp [ParserClassTimeline.unionCut,ClassUnionBudget.makeFrame,ClassUnionBudget.Frame.liveBytes,
    ClassUnionStorage.Buffer.bytes,ClassUnionStorage.merge,ClassAllocation.Request.slots,ClassAllocation.request,
    State.view]

theorem denied (m : Meter) (p : ClassCompilation.Program) (cursor owner : Nat)
    (s : State) (item : ClassItem) (incoming : List WordInterval)
    (layout : 8 * (request item s incoming).slots < 2^63)
    (short : m.bytes < peak item s incoming) :
    step m p cursor owner s item incoming =
      ⟨[],.error ⟨cut cursor item s incoming,.member cursor :: m.parents⟩⟩ := by
  rw [step,if_neg (Nat.not_le.mpr layout)]
  simp [Journal.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,cut,short,Journal.context]

theorem admitted (m : Meter) (p : ClassCompilation.Program) (cursor owner : Nat)
    (s : State) (item : ClassItem) (incoming : List WordInterval)
    (layout : 8 * (request item s incoming).slots < 2^63)
    (fits : peak item s incoming ≤ m.bytes) :
    step m p cursor owner s item incoming =
      ⟨[cut cursor item s incoming],.ok ((MirClassFold14.step p owner s.words item incoming).map
        (after item s incoming))⟩ := by
  rw [step,if_neg (Nat.not_le.mpr layout)]
  simp [Journal.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,
    cut,Nat.not_lt.mpr fits,lift,Journal.Receipt.prepend,Journal.Receipt.pure]

theorem step_agrees (m : Meter) (p : ClassCompilation.Program) (cursor owner : Nat)
    (s : State) (item : ClassItem) (incoming : List WordInterval)
    (layout : 8 * (request item s incoming).slots < 2^63) :
    Agrees m (step m p cursor owner s item incoming)
      ⟨[ParserClassTimeline.unionCut cursor (ClassUnionBudget.makeFrame item s.view (incoming.map project))],
        (MirClassFold14.step p owner s.words item incoming).map (after item s incoming)⟩ := by
  rw [← cut_exact]
  unfold Agrees
  by_cases short : m.bytes < peak item s incoming
  · rw [denied _ _ _ _ _ _ _ layout short]
    simp [ClassLiveReceipt.follow,ClassLiveReceipt.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,
      cut,short,Journal.Receipt.erase,ClassLiveReceipt.Receipt.stop]
  · rw [admitted _ _ _ _ _ _ _ layout (Nat.le_of_not_gt short)]
    simp [ClassLiveReceipt.follow,ClassLiveReceipt.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,
      cut,short,Journal.Receipt.erase,ClassLiveReceipt.Receipt.prepend,ClassLiveReceipt.Receipt.pure]

theorem admitted_exact {mir : String} (m : Meter) (p : ClassCompilation.Image mir) (cursor owner : Nat)
    (s : State) (item : ClassItem) (incoming : List WordInterval)
    (width : s.words.length+incoming.length < 2^64)
    (layout : 8 * (request item s incoming).slots < 2^63)
    (fits : peak item s incoming ≤ m.bytes) :
    ∃ out, step m p.program cursor owner s item incoming =
      ⟨[cut cursor item s incoming],.ok (some out)⟩ ∧
      out.view = (ClassUnionBudget.makeFrame item s.view (incoming.map project)).after := by
  obtain ⟨receipt,ran,_,_,_,proj,_⟩ := MirClassFold14.step_exact p owner s.words item incoming width
  refine ⟨after item s incoming receipt,?_,?_⟩
  · rw [admitted _ _ _ _ _ _ _ layout fits,ran]
    rfl
  · change ClassUnionStorage.Buffer.mk (receipt.value.map project) (request item s incoming).slots =
      ⟨RustCharsetUnion.union RustCharsetPrimitives.u32Max (s.words.map project) (incoming.map project),
        (s.words.map project).length+(incoming.map project).length⟩
    rw [proj]
    simp [request,ClassAllocation.Request.slots]

/-- The reference allocation trace uses the *unclipped* singleton
range, including a range spanning the surrogate gap. Clipping here
would return the right final set but the wrong union reservation.
Only the final class publication clips or complements this accumulator. -/
def rawSingleton (bounds : Interval) : Option (List WordInterval) := do
  let w ← MirClassEncode14.words bounds
  let live ← MirShorthand14.buildItem w
  return [live]

def lowerRaw (a : Address) (owner : Nat) (p : Policy) (entry : ClassItem × CharClass) :
    Option (ClassItem × List WordInterval) := do
  match entry with
  | (tok@(.range _ _),.interval bounds) =>
    return (tok,← MirClassEncode14.range a owner bounds)
  | (tok@(.unit (.raw _)),.interval bounds) =>
    return (tok,← rawSingleton bounds)
  | (tok@(.unit (.escaped ch)),.interval bounds) =>
    let option ← MirClassLower14.shorthandWords a owner p.alphabet ch
    match option with
    | some values => return (tok,values)
    | none => return (tok,← rawSingleton bounds)
  | _ => MirClassLower14.lower a owner p entry

theorem singleton_exact (bounds : Interval) (ordered : bounds.lo ≤ bounds.hi)
    (width : bounds.hi ≤ RustCharsetPrimitives.u32Max) :
    ∃ words, rawSingleton bounds = some words ∧ words.map project = [bounds] := by
  obtain ⟨w,encoded,proj,order⟩ := MirClassEncode14.words_exact bounds ordered width
  refine ⟨[w],?_,by simp [proj]⟩
  rw [rawSingleton,encoded]
  change (MirShorthand14.buildItem w).bind _ = _
  rw [MirShorthand14.item_exact w order]
  rfl

theorem lower_raw_range (a : Address) (owner : Nat) (p : Policy) (lo hi : RegexSourceLanguage.ClassToken)
    (bounds : Interval) (ordered : bounds.lo ≤ bounds.hi) (width : bounds.hi ≤ RustCharsetPrimitives.u32Max) :
    ∃ words, lowerRaw a owner p (.range lo hi,.interval bounds) = some (.range lo hi,words) ∧
      words.map project = [bounds] := by
  obtain ⟨words,ran,proj,_⟩ := MirClassEncode14.range_exact a owner bounds ordered width
  refine ⟨words,?_,?_⟩
  · simp [lowerRaw,ran,Bind.bind,Option.bind_some]
  · simpa [RustCharsetNormalize.normalizeIntervals,RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged] using proj

theorem lower_raw_unit (a : Address) (owner : Nat) (p : Policy) (ch : Char)
    (bounds : Interval) (ordered : bounds.lo ≤ bounds.hi) (width : bounds.hi ≤ RustCharsetPrimitives.u32Max) :
    ∃ words, lowerRaw a owner p (.unit (.raw ch),.interval bounds) = some (.unit (.raw ch),words) ∧ words.map project = [bounds] := by
  obtain ⟨words,ran,proj⟩ := singleton_exact bounds ordered width
  exact ⟨words,by simp [lowerRaw,ran,Bind.bind,Option.bind_some],proj⟩

def fold (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy) (cursor : Nat) :
    Nat → State → List (ClassItem × CharClass) → Exec State
  | _,s,[] => MirPaid14.pure s
  | owner,s,entry::rest =>
    MirPaid14.bind (lift (lowerRaw a owner p entry)) fun (item,incoming) =>
      MirPaid14.bind (step m code cursor (owner+16) s item incoming)
        (fun next => fold m code a p cursor (owner+19) next rest)

theorem fold_denied (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy)
    (cursor owner : Nat) (s : State) (entry : ClassItem × CharClass) (rest : List (ClassItem × CharClass))
    (item : ClassItem) (incoming : List WordInterval)
    (lowered : lowerRaw a owner p entry = some (item,incoming))
    (layout : 8 * (request item s incoming).slots < 2^63) (short : m.bytes < peak item s incoming) :
    fold m code a p cursor owner s (entry::rest) =
      ⟨[],.error ⟨cut cursor item s incoming,.member cursor :: m.parents⟩⟩ := by
  rw [fold,lowered,MirPaid14.lift_some]
  change MirPaid14.bind (step m code cursor (owner+16) s item incoming) _ = _
  rw [denied _ _ _ _ _ _ _ layout short,MirPaid14.denied_bind]

theorem fold_paid (m : Meter) (code : ClassCompilation.Program) (a : Address) (p : Policy)
    (cursor owner : Nat) (s : State) (entry : ClassItem × CharClass) (rest : List (ClassItem × CharClass))
    (item : ClassItem) (incoming : List WordInterval)
    (lowered : lowerRaw a owner p entry = some (item,incoming))
    (layout : 8 * (request item s incoming).slots < 2^63) (fits : peak item s incoming ≤ m.bytes)
    (out : MirClassFold14.Step) (ran : MirClassFold14.step code (owner+16) s.words item incoming = some out) :
    fold m code a p cursor owner s (entry::rest) =
      (fold m code a p cursor (owner+19) (after item s incoming out) rest).prepend
        [cut cursor item s incoming] := by
  rw [fold,lowered,MirPaid14.lift_some]
  change MirPaid14.bind (step m code cursor (owner+16) s item incoming) _ = _
  rw [show step m code cursor (owner+16) s item incoming =
    (lift (some (after item s incoming out))).prepend [cut cursor item s incoming] from by
      rw [admitted _ _ _ _ _ _ _ layout fits,ran]; rfl,
    MirPaid14.bind_prepend,MirPaid14.lift_some]

end RegexRel.SourceMatch.Trust.MirPaidClassUnion14
