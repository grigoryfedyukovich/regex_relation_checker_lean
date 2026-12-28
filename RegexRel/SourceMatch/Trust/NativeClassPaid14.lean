module

public import RegexRel.SourceMatch.Trust.NativeClassGates14
public import RegexRel.SourceMatch.Trust.MirPaidClassNegativeAgreement14

/-! Full domain / growth / release trace, starting at the physical
accumulator. The successful owner is constructed even in the proof of
the denial cases. The evaluator runs only the admitted prefix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassPaid14

open NativeClassGates14 (gates index enough enter binary release run)
open NativeClassDeliver14 (Delivered Post)
open NativeClassReplay14 (Caller)
open NativeClassExit14 (Live)
open NativeClassWalk14 (Physical)
open NativeClassJournal14 (Op)
open NativeSuffix14 (header data nextIndex nextIndex_above nextIndex_positive)
open NativeAlphabetGrowthEntry14 (bound value)
open NativeAlphabetGrowth14 (Prepared emitted)
open NativeAlphabetHeld14 (Arguments)
open MirPaid14 (Meter Exec)
open MirPaidClassUnion14 (State)
open MirPaidClassPublish14 (domainTrace endTrace)
open MirPaidClassLoopAgreement14 (pushes)
open ClassPublicationTimeline (domainSlots)
open MirPaidClassPositiveAgreement14 (publicationTrace)

def lastCuts (cursor : Nat) (v : State) (mode : Alphabet) (clip : Bool) :=
  let n := (value clip mode v.words).length
  pushes cursor v.capacity (domainSlots mode) 0 n ++ endTrace cursor v.capacity n

theorem trace (cursor : Nat) (mode : Alphabet) (clip : Bool) (v : State) :
    publicationTrace cursor mode v (value clip mode v.words) =
      domainTrace cursor v.capacity mode ++ lastCuts cursor v mode clip := by
  rw [MirPaidClassPositiveAgreement14.publication_trace]
  simp only [lastCuts,MirPaidClassLoopAgreement14.pushes_range,List.range_eq_range',List.append_assoc]

variable {c : Caller} {ops : List Op} {w : Physical} {v : State} {start close : Nat}
  {mode : Alphabet} {clip : Bool} {args : Arguments}

theorem domain_room (room : enough w v mode clip) :
    NativeDotDomain14.mark mode (nextIndex w.limit) ≤ 2^64 := by
  have above : NativeDotDomain14.mark mode (nextIndex w.limit) ≤ header (index w mode) :=
    nextIndex_above _
  unfold enough NativeGrowSuffix14.Budget NativeGrowSuffix14.mark data at room
  omega

theorem binary_exact (m : Meter) (cursor : Nat) (live : Live c ops w v)
    (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip)
    (made : NativeAlphabetHeld14.prepare w.heap w.owner mode (nextIndex w.limit) clip = some args)
    (held : NativeAlphabetHeld14.Ready w.heap w.owner c.kept mode (nextIndex w.limit) clip args) :
    ∃ d, Post c w start close clip mode v.words d ∧
      NativeClassGates14.binary m cursor c w start close mode clip args = gates m (lastCuts cursor v mode clip) d := by
  have above : NativeDotDomain14.mark mode (nextIndex w.limit) ≤ header (index w mode) :=
    nextIndex_above _
  obtain ⟨p,growth,entered⟩ := NativeAlphabetGrowthEntry14.enter held
    (NativeClassExit14.contents live).1 above (nextIndex_positive _) room
  have repr := NativeAlphabetTyped14.representation live.valid.read made held entered growth above
  have paid := NativeAlphabetTyped14.numeric_funded entered (Nat.le_refl _)
  obtain ⟨d,delivered,post⟩ := NativeClassDeliver14.succeeds (start := start) live locals endpoint
    made held entered growth above paid
  obtain ⟨full,native,history⟩ := NativeAlphabetJournal14.exact m cursor entered.admitted
  have same : full = (p.pay clip (NativeAlphabetTyped14.funds clip mode v.words)).state := Option.some.inj (native.symm.trans (NativePaidGrowth14.fold_success paid))
  subst full
  have read := NativeGrow14.fold_exact entered.admitted.ready.empty native
  rw [List.nil_append] at read
  have rows := NativeAlphabetGrowthEntry14.returned entered paid
  rw [NativeDomain14.values,read,Option.map_some] at rows
  have size := congrArg List.length (Option.some.inj rows)
  rw [List.length_map] at size
  have journal := history.journal
  rw [repr.raw,repr.domain,List.length_nil,size] at journal
  refine ⟨d,post,?_⟩
  simp only [NativeClassGates14.binary,live.valid.read,growth,journal,lastCuts]
  apply NativeClassGates14.append
  simp only [release,read,size,NativeClassGates14.consume_exact paid,delivered]
  rfl

theorem exact (m : Meter) (cursor : Nat) (live : Live c ops w v)
    (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip) :
    ∃ d, Post c w start close clip mode v.words d ∧
      run m cursor c w start close mode clip =
        gates m (publicationTrace cursor mode v (value clip mode v.words)) d := by
  obtain ⟨args,made,held⟩ := NativeAlphabetHeld14.succeeds (clip := clip) live.valid.loop live.valid.fence
    (nextIndex_above _) (nextIndex_positive _) (domain_room room)
  obtain ⟨d,post,result⟩ := binary_exact (start := start) m cursor live locals endpoint room made held
  refine ⟨d,post,?_⟩
  rw [run,NativeClassGates14.begin_exact (c := c) m cursor mode clip live.valid (domain_room room) made,
    trace]
  exact NativeClassGates14.append m _ _ _ _ _ result

end RegexRel.SourceMatch.Trust.NativeClassPaid14
