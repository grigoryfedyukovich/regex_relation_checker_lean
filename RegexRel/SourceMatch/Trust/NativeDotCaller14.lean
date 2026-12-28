module

public import RegexRel.SourceMatch.Trust.NativeDotSkip14
public import RegexRel.SourceMatch.Trust.NativeDotOperands14
public import RegexRel.SourceMatch.Trust.NativeDotPrice14
public import RegexRel.SourceMatch.Trust.NativeDotReturnHeap14
public import RegexRel.SourceMatch.Trust.NativeDotReturnEntry14

/-! From a caller heap to the false arm of CharSet::any. The domain,
singleton, result header and growth bank occupy successive vacant spans.
The *growth* meter is distinct from the space proof for those spans. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotCaller14

open NativeSuffix14 (Fence Space header data nextIndex endAddress)
open NativeDomainOwners14 (State Returned)
open NativeHeapGuard14 (Valid)
open NativeLoan14 (Place Pointer)
open NativeDotGrowth14 (Prepared)
open NativeDotPlan14 (upper Admitted)
open NativeDotDomain14 (layout)
open NativeDotOperands14 (storage)
open NativeFrame14 (Stack)
open NativeSetCall14 (Value)

def single (limit : Nat) (mode : Alphabet) :=
  nextIndex (NativeDotDomain14.mark mode (nextIndex limit))

def dest (limit : Nat) (mode : Alphabet) := nextIndex (endAddress (single limit mode) 1)

def bound (limit : Nat) (mode : Alphabet) :=
  NativeGrowSuffix14.mark (data (dest limit mode)) (upper mode)

def prepare (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet) :=
  NativeDotGrowth14.enter s (layout mode (nextIndex limit)) (storage (single limit mode)) mode
    kept (header (dest limit mode))
    (NativeGrowSuffix14.plan (data (dest limit mode)) (upper mode) 0)

inductive Outcome where
  | denied (cost : Nat) (live : Prepared)
  | returned (remaining : Nat) (out : Returned)

def run (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (amount : Nat) : Option Outcome := do
  let p ← prepare s kept limit mode
  let receipt := p.pay amount
  match receipt.stop with
  | some .invalid => none
  | some (.denied n) => return .denied n p
  | none => return .returned receipt.remaining (← NativeDotReturn14.run p amount)

structure Prefix (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (p : Prepared) (before : State) : Prop where
  entered : prepare s kept limit mode = some p
  plan : Admitted before kept mode (dest limit mode) p
  sources : NativeDotReturn14.Sources p
  left : p.leftLoan.place ∉ kept
  right : p.rightLoan.place ∉ kept
  future : NativeHistory14.Future s.owners p.memory
  counter : p.memory.nextId = s.owners.nextId+4
  frame : ∀ q ∈ kept, before.owners.atAddress q.address = s.owners.atAddress q.address

variable {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
  {p : Prepared} {before : State}

theorem room (space : bound limit mode < 2^63) :
    NativeDotDomain14.mark mode (nextIndex limit) ≤ 2^64 ∧
    Space (NativeDotDomain14.mark mode (nextIndex limit)) (single limit mode) 1 := by
  have one : NativeDotDomain14.mark mode (nextIndex limit) ≤ header (single limit mode) :=
    NativeSuffix14.nextIndex_above _
  have two : endAddress (single limit mode) 1 ≤ header (dest limit mode) :=
    NativeSuffix14.nextIndex_above _
  unfold bound NativeGrowSuffix14.mark data at space
  unfold endAddress data at two
  exact ⟨by omega,⟨one,NativeSuffix14.nextIndex_positive _,by unfold data; omega,
    by unfold endAddress data; omega,by decide⟩⟩

theorem construct (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : bound limit mode < 2^63) :
    ∃ p before, Prefix s kept limit mode p before := by
  obtain ⟨domainSpace,newlineSpace⟩ := room space
  obtain ⟨domain,d,made,h⟩ := NativeDotDomain14.succeeds (s := s) valid fence
    (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) domainSpace
  have fresh := NativeDotSkip14.not_mem valid h
  obtain ⟨before,args,l,r,entered,both⟩ :=
    NativeDotOperands14.succeeds made h.heap h.fence h.owned fresh (by rw [h.counter]; omega)
      newlineSpace
  obtain ⟨p,ran,plan,left,right⟩ :=
    NativeDotPlan14.enter valid.registry entered both.heap both.fence
      (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) space
  have rightFresh : r.place ∉ kept := by
    intro member
    obtain ⟨region,_,reg,_⟩ := h.heap.live r.place (by simp [member])
    have low := (h.fence.bounds r.place (by simp [member]) region reg).1
    have high := newlineSpace.above
    rw [both.rightAddress] at low
    omega
  have allocated := (NativeHeapGuard14.checked_allocatePublish_spec plan.allocated).2
  obtain ⟨⟨q,t⟩,alloc,rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
  cases pair
  have count := (NativeLoan14.allocate_spec alloc).2.2.2.1
  refine ⟨p,before,ran,plan,NativeDotReturnEntry14.sources entered ran plan left right,
    by rw [left,both.leftPlace]; exact fresh,by rw [right]; exact rightFresh,
    h.future.trans (both.future.trans (NativeHistory14.allocated alloc)),?_,?_⟩
  · rw [count,both.nextId,h.counter]
  · intro q member
    exact (both.allocations q member).trans (h.slots q member)

theorem Prefix.denied (h : Prefix s kept limit mode p before) {amount : Nat} (low : amount < 32) :
    run s kept limit mode amount = some (.denied 32 p) ∧
    p.pay amount = ⟨p.growth,amount,0,some (.denied 32)⟩ ∧
    NativeDotReturn14.run p amount = none := by
  have refused := NativeDotPrice14.short h.plan low
  exact ⟨by simp [run,h.entered,refused],refused,by simp [NativeDotReturn14.run,refused]⟩

structure Post (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (out : Returned) : Prop where
  block : out.block = 8
  value : out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode false)
  slot : out.frame 0 = .initialized (.owned out.result)
  heap : Valid out.state.bytes out.state.owners (out.result :: kept)
  fence : Fence out.state.bytes out.state.owners (out.result :: kept) (bound limit mode)
  owned : NativeClassEntry14.Owned out.state.owners out.result
  fresh : out.result ∉ kept
  future : NativeHistory14.Future s.owners out.state.owners
  counter : out.state.owners.nextId = s.owners.nextId+4
  frame : ∀ q ∈ kept, out.state.owners.atAddress q.address = s.owners.atAddress q.address

theorem Prefix.paid (h : Prefix s kept limit mode p before) (im : NativeDotReturn14.Image raw manifest)
    {amount : Nat} (funds : 32 ≤ amount) :
    ∃ out, run s kept limit mode amount = some (.returned (amount-32) out) ∧
      Post s kept limit mode out ∧ NativeHistory14.Gone out.state.owners p.leftLoan.place ∧
      NativeHistory14.Gone out.state.owners p.rightLoan.place := by
  have ok := (NativeDotPrice14.threshold h.plan amount).mpr funds
  obtain ⟨_,_,price⟩ := NativeDotPrice14.paid h.plan funds
  obtain ⟨out,ran,effect,value,_⟩ := im.execution h.plan.ready h.sources ok
  have survivor := NativeDotReturnHeap14.preserves h.plan ok effect ran h.left h.right
  refine ⟨out,?_,⟨effect.block,value,effect.stack.1,survivor.heap,survivor.fence,
    survivor.owned,survivor.fresh,h.future.trans effect.future,effect.nextId.trans h.counter,?_⟩,
    survivor.operandRetired⟩
  · simp [run,h.entered,price,ran]
  · exact fun q mem => (survivor.allocations q mem).trans (h.frame q mem)

theorem execute (im : NativeDotReturn14.Image raw manifest)
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : bound limit mode < 2^63) (amount : Nat) :
    (amount < 32 ∧ ∃ p before, Prefix s kept limit mode p before ∧
      run s kept limit mode amount = some (.denied 32 p) ∧
      p.pay amount = ⟨p.growth,amount,0,some (.denied 32)⟩) ∨
    (32 ≤ amount ∧ ∃ out, run s kept limit mode amount = some (.returned (amount-32) out) ∧
      Post s kept limit mode out) := by
  obtain ⟨p,b,h⟩ := construct valid fence space
  by_cases enough : 32 ≤ amount
  · obtain ⟨out,ran,post,_⟩ := h.paid im enough
    exact .inr ⟨enough,out,ran,post⟩
  · have low := Nat.lt_of_not_ge enough
    obtain ⟨ran,stopped,_⟩ := h.denied low
    exact .inl ⟨low,p,b,h,ran,stopped⟩

end RegexRel.SourceMatch.Trust.NativeDotCaller14
