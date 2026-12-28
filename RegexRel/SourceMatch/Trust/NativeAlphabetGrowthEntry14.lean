module

public import RegexRel.SourceMatch.Trust.NativeAlphabetGrowth14
public import RegexRel.SourceMatch.Trust.NativeAlphabetHeld14

/-! Use the actual early-held class accumulator and alphabet-domain loan
to enter the suffix-funded complement or clipping call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetGrowthEntry14

open NativeAlphabetGrowth14 (Prepared Ready Admitted emitted operation)
open NativeAlphabetHeld14 (Arguments)
open NativeNormalize14 (read)
open NativeLoan14 (Place)
open NativeSuffix14 (header data)
open NativeDomainOwners14 (State)
open MirNormalization14 (WordInterval project)

def bound (clip : Bool) (mode : Alphabet) (raw : List WordInterval) : Nat :=
  let domain := (RustCharsetPrimitives.alphabetIntervals mode).length
  if clip then NativeGrowingCalls14.upper .intersect raw.length domain
  else NativeGrowingCalls14.upper .subtract domain raw.length

structure Entered (args : Arguments) (kept : List Place) (clip : Bool) (mode : Alphabet)
    (index : Nat) (raw : List WordInterval) (out : Prepared) : Prop where
  admitted : Admitted args.state kept index clip out (bound clip mode raw)
  left : out.left = args.left clip
  right : out.right = args.right clip
  frame : out.frame = NativeSetCall14.moved (NativeDomainOwners14.alphabetSite clip)
    NativeDomainOwners14.localFrame args.frame
  leftWords : out.xs.map project =
    if clip then raw.map project else RustCharsetPrimitives.alphabetIntervals mode
  rightWords : out.ys.map project =
    if clip then RustCharsetPrimitives.alphabetIntervals mode else raw.map project

theorem enter {s : State} {p : Place} {kept : List Place} {mode : Alphabet}
    {domainIndex index : Nat} {clip : Bool} {args : Arguments} {raw : List WordInterval}
    (held : NativeAlphabetHeld14.Ready s p kept mode domainIndex clip args)
    (rawRead : read s.bytes s.owners p = some raw)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index)
    (positive : 0 < index) (budget : NativeGrowSuffix14.Budget (data index) (bound clip mode raw)) :
    ∃ out, NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode raw) 0) = some out ∧
      Entered args kept clip mode index raw out := by
  have ac := held.accPlace
  have dom := held.domainPlace
  have distinct : args.domain ≠ p := by
    intro eq
    exact held.distinct (by simp [eq])
  have leftLive : NativeFrameGuard14.LiveShared args.state.owners (args.left clip) := by
    cases clip
    · exact held.domainLive
    · exact held.accLive
  have rightLive : NativeFrameGuard14.LiveShared args.state.owners (args.right clip) := by
    cases clip
    · exact held.accLive
    · exact held.domainLive
  have places : ∀ q, q ∈ (args.left clip).place :: (args.right clip).place :: kept →
      q ∈ p :: args.domain :: kept := by
    cases clip <;> simp [Arguments.left,Arguments.right,ac,dom,or_left_comm]
  have different : (args.left clip).place ≠ (args.right clip).place := by
    cases clip <;> simp [Arguments.left,Arguments.right,ac,dom,distinct,Ne.symm]
  have room : NativeSuffix14.Space (NativeDotDomain14.mark mode domainIndex) index 0 := by
    unfold NativeGrowSuffix14.Budget NativeGrowSuffix14.mark at budget
    refine ⟨above,positive,by omega,?_,by decide⟩
    unfold NativeSuffix14.endAddress
    omega
  obtain ⟨after,collected,frame⟩ := NativeAlphabetGrowth14.collect clip held.frameLeft held.frameRight
  obtain ⟨out,ran,ready,left,right,moved,bank,lread,rread⟩ :=
    NativeAlphabetGrowth14.prepare_exact collected leftLive rightLive different
      (NativeClassEntry14.restrict held.heap places) (held.fence.restrict places) room
      (bank := NativeGrowSuffix14.plan (data index) (bound clip mode raw) 0)
  have lv : out.xs.map project =
      if clip then raw.map project else RustCharsetPrimitives.alphabetIntervals mode := by
    cases clip
    · have result := held.domainRead
      change NativeSharedState14.readShared args.state.bytes args.state.owners args.domainLoan =
        some out.xs at lread
      rw [lread] at result
      exact Option.some.inj result
    · have h := held.accRead
      rw [rawRead] at h
      have e : out.xs = raw := Option.some.inj (lread.symm.trans h)
      simp [e]
  have rv : out.ys.map project =
      if clip then RustCharsetPrimitives.alphabetIntervals mode else raw.map project := by
    cases clip
    · have h := held.accRead
      rw [rawRead] at h
      have e : out.ys = raw := Option.some.inj (rread.symm.trans h)
      simp [e]
    · have result := held.domainRead
      change NativeSharedState14.readShared args.state.bytes args.state.owners args.domainLoan =
        some out.ys at rread
      rw [rread] at result
      exact Option.some.inj result
  have eq : NativeAlphabetGrowth14.upper clip out.xs out.ys = bound clip mode raw := by
    have hl := congrArg List.length lv
    have hr := congrArg List.length rv
    cases clip <;> simp [NativeAlphabetGrowth14.upper,operation,bound] at hl hr ⊢ <;> rw [hl,hr]
  have admitted := NativeAlphabetGrowth14.admit ready bank budget
    ((NativeAlphabetGrowth14.emitted_bound clip out.xs out.ys).trans_eq eq)
  exact ⟨out,ran,⟨admitted,left,right,moved.trans frame,lv,rv⟩⟩

def value (clip : Bool) (mode : Alphabet) (raw : List WordInterval) : List Interval :=
  if clip then RustCharsetAlphabet.clipped mode (raw.map project)
  else RustCharsetAlphabet.complement mode (raw.map project)

theorem returned {args kept clip mode index raw p funds}
    (entered : Entered args kept clip mode index raw p)
    (done : (p.pay clip funds).stop = none) :
    NativeDomain14.values (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some (value clip mode raw) := by
  obtain ⟨_,result⟩ := NativeAlphabetGrowth14.complete entered.admitted.ready done
  rw [result]
  congr 1
  cases clip
  · simp [emitted,value,NativeSubtract14.subtractWords_project,entered.leftWords,entered.rightWords,
      RustCharsetAlphabet.complement]
  · simp [emitted,value,NativeIntersect14.intersectWords_project,entered.leftWords,entered.rightWords,
      RustCharsetAlphabet.clipped]

def parserLine (clip : Bool) : Nat := if clip then 57560 else 57553

def parserRow (clip : Bool) : String :=
  if clip then "        _22 = CharSet::clipped(move _26, move _27) -> [return: bb23, unwind unreachable];"
  else "        _22 = CharSet::complement(move _24, move _25) -> [return: bb23, unwind unreachable];"

structure Input (raw : ByteArray) (manifest : String) where
  calls : NativeSetCall14.Input raw manifest
  parser : ∀ (clip : Bool), (calls.raw.capture.image.splitOn "\n")[parserLine clip-1]? =
    some (parserRow clip)

def check (calls : NativeSetCall14.Input bytes manifest) : Option (Input bytes manifest) :=
  let rows := calls.raw.capture.image.splitOn "\n"
  if h : rows[parserLine false-1]? = some (parserRow false) ∧
      rows[parserLine true-1]? = some (parserRow true) then
    some ⟨calls,by intro clip; cases clip; exact h.1; exact h.2⟩
  else none

theorem pinned_returned (im : Input bytes manifest) {args kept clip mode index raw p funds}
    (entered : Entered args kept clip mode index raw p) (done : (p.pay clip funds).stop = none) :
    let rows := im.calls.raw.capture.image.splitOn "\n"
    rows[parserLine clip-1]? = some (parserRow clip) ∧
    rows[(NativeDomainOwners14.alphabetSite clip).line-1]? =
      some (NativeDomainOwners14.alphabetSite clip).render ∧
    NativeGrowingCalls14.body (operation clip) p.a p.b p.growth = some (p.pay clip funds).state ∧
    NativeDomain14.values (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some (value clip mode raw) := by
  obtain ⟨site,ran,_,_⟩ := NativeAlphabetGrowth14.complete_pinned im.calls entered.admitted.ready done
  exact ⟨im.parser clip,site,ran,returned entered done⟩

end RegexRel.SourceMatch.Trust.NativeAlphabetGrowthEntry14
