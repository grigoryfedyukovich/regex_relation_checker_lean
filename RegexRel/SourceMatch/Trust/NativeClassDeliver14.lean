module

public import RegexRel.SourceMatch.Trust.NativeAlphabetReturnHeap14
public import RegexRel.SourceMatch.Trust.NativeAlphabetTyped14
public import RegexRel.SourceMatch.Trust.NativeClassTail14

/-! From the two actual arguments at the alphabet call, return through
bb23 and bb75, preserving the same allocation history through bb76. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassDeliver14

open NativeAlphabetGrowthEntry14 (Entered bound value)
open NativeAlphabetHeld14 (Arguments)
open NativeAlphabetGrowth14 (Prepared)
open NativeClassReturn14 (Result Locals)
open NativeClassReplay14 (Caller)
open NativeClassJournal14 (Op)
open NativeClassExit14 (Live)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence header data)
open NativeHistory14 (Future Gone)
open NativeClassEntry14 (Owned)
open NativeFrame14 (Region)
open MirPaidClassUnion14 (State)
open MirNormalization14 (WordInterval)

structure Delivered where
  out : Result
  result : Place
  limit : Nat

def deliver (cap : Nat) (f : Region) (w : NativeClassStep14.Machine)
    (start close : Nat) (clip : Bool) (args : Arguments) (p : Prepared)
    (amount limit : Nat) : Option Delivered := do
  let ret ← NativeAlphabetReturn14.run clip args p amount
  let out ← NativeClassReturn14.run cap f w.stack start close ret
  return ⟨out,ret.result,limit⟩

structure Post (c : Caller) (w : NativeClassStep14.Machine) (start close : Nat)
    (clip : Bool) (mode : Alphabet) (words : List WordInterval) (d : Delivered) : Prop where
  next : d.out.next = 76
  placed : d.out.stack (c.f.base+0) = .initialized (.ok d.result start (close+1))
  dropped : d.out.stack (c.f.base+9) = .vacant
  gone : Gone d.out.state.owners w.owner
  owned : Owned d.out.state.owners d.result
  fresh : d.result ∉ c.kept
  heap : NativeHeapGuard14.Valid d.out.state.bytes d.out.state.owners (d.result :: c.kept)
  fence : Fence d.out.state.bytes d.out.state.owners (d.result :: c.kept) d.limit
  read : d.out.state.read d.result = some (value clip mode words)
  future : Future c.u.owners d.out.state.owners
  remaining : ∀ q, ∀ (_mem : q ∈ c.kept),
    d.out.state.owners.atAddress q.address = w.heap.owners.atAddress q.address
  reads : ∀ q, ∀ (_mem : q ∈ c.kept), d.out.state.read q = w.heap.read q

def mark (clip : Bool) (mode : Alphabet) (words : List WordInterval) (index : Nat) :=
  NativeGrowSuffix14.mark (data index) (bound clip mode words)

theorem succeeds {c : Caller} {ops : List Op} {w : NativeClassStep14.Machine} {v : State}
    {args : Arguments} {p : Prepared} {clip : Bool} {mode : Alphabet}
    {domainIndex index start close amount : Nat}
    (live : Live c ops w v) (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64)
    (made : NativeAlphabetHeld14.prepare w.heap w.owner mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready w.heap w.owner c.kept mode domainIndex clip args)
    (entered : Entered args c.kept clip mode index v.words p)
    (growth : NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode v.words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index)
    (paid : (p.pay clip amount).stop = none) :
    ∃ d, deliver c.cap c.f w start close clip args p amount (mark clip mode v.words index) = some d ∧
      Post c w start close clip mode v.words d := by
  obtain ⟨ret,retRun,effect,preserved⟩ := NativeAlphabetReturnHeap14.returns
    live.valid.loop.heap live.valid.loop.distinct made held entered growth above paid
  have rearrange : ∀ q, q ∈ w.owner :: ret.result :: c.kept → q ∈ ret.result :: w.owner :: c.kept := by
    simp [or_left_comm]
  have fresh : w.owner ∉ ret.result :: c.kept := by
    have ne : ret.result ≠ w.owner := fun eq => preserved.fresh (List.mem_cons.mpr (.inl eq))
    simpa only [List.mem_cons,not_or] using And.intro (Ne.symm ne) live.valid.loop.distinct
  obtain ⟨out,ran,post⟩ := NativeClassReturn14.succeeds (start := start) locals effect.frame.1 effect.block endpoint
    preserved.rawOwned (NativeClassEntry14.restrict preserved.heap rearrange) fresh
  refine ⟨⟨out,ret.result,mark clip mode v.words index⟩,by simp [deliver,retRun,ran],
    ⟨post.block,post.result,post.dropped,post.gone,post.owned preserved.owned,
    (fun h => preserved.fresh (List.mem_cons_of_mem _ h)),post.heap,post.fence (preserved.fence.restrict rearrange),
    ?_,live.future.trans (preserved.future.trans post.future),?_,?_⟩⟩
  · have eq := preserved.value
    rw [NativeDomainOwners14.State.read_words] at eq
    change out.state.read ret.result = _
    rw [NativeDomainOwners14.State.read_words,post.reads _ (by simp)]
    exact eq
  · intro q mem
    exact (post.allocations q (by simp [mem])).trans (preserved.allocations q mem)
  · intro q mem
    change out.state.read q = _
    rw [NativeDomainOwners14.State.read_words,NativeDomainOwners14.State.read_words,
      post.reads _ (by simp [mem]),preserved.reads _ (by simp [mem])]

end RegexRel.SourceMatch.Trust.NativeClassDeliver14
