module

public import RegexRel.SourceMatch.Trust.NativeUseSearchCaller14
public import RegexRel.SourceMatch.Trust.NativeUseSearchIterator14

/-! The candidate loop consumes a physical IntoIter word before its
poll and checked counter increment. The selected scalar then reaches
the actual left or single NFA step, and the same scalar reaches the
right step of the product worker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchGenerate14

open MirIntervalBytes14 (writeBytes)
open NativeDomainOwners14 (State)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeLoan14 (Place)
open NativeUseSearchCaller14 (Deadline)
open NativeUseSearchFrames14 (OwnedByte GraphsByte)
open NativeUseSearchKey14 (TableAt TableByte)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (GraphsAt Views Frame StepResult)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchIterator14 (currentAddress endAddress)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store Node nodeAt)

/-- The generated-transition local is a native usize. -/
def increment (s : State) (counter old : Nat) : State :=
  ⟨writeBytes s.bytes counter (VecHeader14.encodeWord (old+1)),s.owners⟩

def Outside (base p : Nat) : Prop :=
  p < base ∨ base+8 ≤ p

theorem increment_frame {s : State} {counter old p : Nat} (away : Outside counter p) :
    (increment s counter old).bytes p = s.bytes p :=
  MirIntervalBytes14.write_noninterference _ _ _ _ away

theorem increment_value {s : State} {counter old : Nat} (fits : old+1 < 2^64) :
    WordAt (increment s counter old).bytes counter (old+1) :=
  ⟨MirIntervalBytes14.read_written _ _ _,fits⟩

def resumeBlock : Query → Nat
  | .single _ => 43
  | .product _ _ _ => 52

def timeoutBlock : Query → Nat
  | .single _ => 46
  | .product _ _ _ => 55

inductive Outcome (query : Query) where
  | done (block : Nat)
  | timeout (item : NativeUseSearchIterator14.Yield) (block : Nat)
  | advanced (step : StepResult query) (letter : Scalar) (generated : Nat)

def run (plan : AdvancePlan) (f : Frame) (table id iter counter : Nat)
    (d : Deadline) (elapsed : Nat) (s : State) (query : Query) (profile : Profile query)
    (views : Views query) : Option (Outcome query) := do
  match ← NativeUseSearchIterator14.next s iter with
  | none => return .done (resumeBlock query)
  | some item =>
    if ← d.expired item.state elapsed then return .timeout item (timeoutBlock query)
    else
      let before ← NativeReceiverBytesLayout14.readWord item.state.bytes counter
      guard (before+1 < 2^64)
      let advanced ← NativeUseSearchNext14.call plan f table id (increment item.state counter before)
        item.letter query profile views
      return .advanced advanced item.letter (before+1)

theorem run_empty {query : Query} {s : State} {iter table id counter elapsed : Nat}
    {d : Deadline} {frame : Frame} {views : Views query} (profile : Profile query) (plan : AdvancePlan)
    (done : NativeUseSearchIterator14.At s iter []) :
    run plan frame table id iter counter d elapsed s query profile views =
      some (.done (resumeBlock query)) := by
  simp [run,NativeUseSearchIterator14.next_empty done]

theorem run_timeout {query : Query} {s : State} {table id iter counter elapsed timeout : Nat}
    {d : Deadline} {frame : Frame} {views : Views query} {letter : Scalar} {tail : List Scalar}
    (profile : Profile query) (plan : AdvancePlan)
    (held : NativeUseSearchIterator14.At s iter (letter::tail)) (clock : WordAt s.bytes d.address timeout)
    (clockApart : ∀ p, d.address ≤ p → p < d.address+8 → NativeUseSearchIterator14.Outside iter p)
    (expired : 1000000*timeout ≤ elapsed) :
    ∃ item, run plan frame table id iter counter d elapsed s query profile views =
        some (.timeout item (timeoutBlock query)) ∧ item.letter = letter ∧
      NativeUseSearchIterator14.At item.state iter tail ∧
      ∀ p, NativeUseSearchIterator14.Outside iter p → item.state.bytes p = s.bytes p := by
  obtain ⟨item,loaded,isLetter,remaining,_,frameBytes⟩ := NativeUseSearchIterator14.next_some held
  have cfg : WordAt item.state.bytes d.address timeout :=
    SameBytes.word (fun p lo hi => frameBytes p (clockApart p lo hi)) clock
  exact ⟨item,by simp [run,loaded,Deadline.expired_exact cfg,expired],isLetter,remaining,frameBytes⟩

structure Readable (s : State) (places : List Place) (limit table : Nat)
    (query : Query) (views : Views query) (store : Store query) : Prop where
  heap : Valid s.bytes s.owners places
  fence : Fence s.bytes s.owners places limit
  graphs : GraphsAt s places query views
  nodes : TableAt s table store

def Protected (s : State) (places : List Place) (limit table : Nat)
    (query : Query) (views : Views query) (p : Nat) : Prop :=
  OwnedByte s places p ∨ limit ≤ p ∨ GraphsByte s query views p ∨ TableByte query s table p

theorem read_frame {s t : State} {places : List Place} {limit table : Nat}
    {query : Query} {views : Views query} {store : Store query}
    (known : Readable s places limit table query views store) (owners : t.owners = s.owners)
    (same : ∀ p, Protected s places limit table query views p → t.bytes p = s.bytes p) :
    Readable t places limit table query views store := by
  have held : NativeUseSearchFrames14.Frame s t places := ⟨owners,fun p hit => same p (Or.inl hit)⟩
  exact ⟨held.heap known.heap,held.fence known.fence (fun p high => same p (Or.inr (Or.inl high))),
    NativeUseSearchFrames14.graphs_frame known.graphs known.heap held
      (fun p hit => same p (Or.inr (Or.inr (Or.inl hit)))),
    NativeUseSearchKey14.table_frame known.nodes (fun p hit => same p (Or.inr (Or.inr (Or.inr hit))))⟩

theorem run_live {bytes manifest} (im : NativeUseSearchNext14.Image bytes manifest)
    {query : Query} {s : State} {table id iter counter old limit elapsed timeout : Nat}
    {d : Deadline} {frame : Frame} {places : List Place} {views : Views query}
    {store : Store query} {node : Node query} {letter : Scalar} {tail : List Scalar}
    (profile : Profile query) (frameSpace : frame.Space)
    (known : Readable s places limit table query views store)
    (selected : nodeAt store id = some node) (held : NativeUseSearchIterator14.At s iter (letter::tail))
    (clock : WordAt s.bytes d.address timeout) (generated : WordAt s.bytes counter old)
    (notExpired : elapsed < 1000000*timeout) (fits : old+1 < 2^64)
    (clockApart : ∀ p, d.address ≤ p → p < d.address+8 → NativeUseSearchIterator14.Outside iter p)
    (counterApart : ∀ p, counter ≤ p → p < counter+8 → NativeUseSearchIterator14.Outside iter p)
    (separate : ∀ p, Protected s places limit table query views p →
      NativeUseSearchIterator14.Outside iter p ∧ Outside counter p) :
    ∃ item t, NativeUseSearchIterator14.next s iter = some (some item) ∧
      item.letter = letter ∧ NativeUseSearchIterator14.At item.state iter tail ∧
      run im.step.advance.plan frame table id iter counter d elapsed s query profile views =
        (RustSearchMachine.step query profile node.key letter).map
          (fun key => .advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (old+1)) ∧
      WordAt t.bytes counter (old+1) ∧
      NativeUseBorrow14.Restored (increment item.state counter old) t places limit := by
  obtain ⟨item,loaded,isLetter,remaining,owners,frameBytes⟩ := NativeUseSearchIterator14.next_some held
  have cfg : WordAt item.state.bytes d.address timeout :=
    SameBytes.word (fun p lo hi => frameBytes p (clockApart p lo hi)) clock
  have count : WordAt item.state.bytes counter old :=
    SameBytes.word (fun p lo hi => frameBytes p (counterApart p lo hi)) generated
  let incremented := increment item.state counter old
  have unchanged (p : Nat) (safe : Protected s places limit table query views p) :
      incremented.bytes p = s.bytes p :=
    (increment_frame (separate p safe).2).trans (frameBytes p (separate p safe).1)
  have trans : Readable incremented places limit table query views store :=
    read_frame known (show incremented.owners = s.owners from owners) unchanged
  obtain ⟨t,ran,post⟩ := NativeUseSearchNext14.call_exact im.step profile frameSpace
    trans.heap trans.fence trans.graphs trans.nodes selected letter
  refine ⟨item,t,loaded,isLetter,remaining,?_,?_,post⟩
  · have allowed : ¬1000000*timeout ≤ elapsed := Nat.not_le_of_gt notExpired
    simp only [run,loaded,Option.bind_some,Deadline.expired_exact cfg,allowed,decide_false,
      count.loaded,guard,fits,ite_true,Bind.bind,Pure.pure,isLetter]
    change (NativeUseSearchNext14.call _ _ _ _ incremented _ _ _ _).bind _ = _
    rw [ran]
    cases RustSearchMachine.step query profile node.key letter <;> rfl
  · rw [post.bytes]
    exact increment_value fits

end RegexRel.SourceMatch.Trust.NativeUseSearchGenerate14
