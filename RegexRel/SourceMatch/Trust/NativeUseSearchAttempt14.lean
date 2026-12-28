module

public import RegexRel.SourceMatch.Trust.NativeUseSearchGenerate14
public import RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

/-! Execute one representative candidate all the way from its physical
    iterator through publication of a new FIFO entry. Timeout advances
    the iterator before the poll and never increments the counter. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchAttempt14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeUseSearchCommit14 (Outcome)
open NativeUseSearchCommitGrowth14 (StateAt After)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (Views Frame)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchRegister14 (Layouts WriteRoom child outcomeState)
open RustSearchMachine (Key Profile Query)
open RustSearchStorage (Node)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Program)
open VecHeader14 (Header)

structure Layout where
  storage : NativeUseSearchCommit14.Layout
  iterator : Nat
  generated : Nat
  clock : NativeUseSearchCaller14.Deadline

inductive Result where
  | done (block : Nat)
  | timeout (item : NativeUseSearchIterator14.Yield) (block : Nat)
  | attempted (outcome : Outcome) (letter : Scalar) (generated : Nat)

def run (advance : AdvancePlan) (program : Program) (service : KeyServices14.Service)
    (frame : Frame) (query : Query) (profile : Profile query) (views : Views query) (s : State)
    (l : Layout) (parent elapsed : Nat) (addresses : List Nat) (allocation : Layouts) : Option Result := do
  match ← NativeUseSearchGenerate14.run advance frame l.storage.table parent l.iterator l.generated
      l.clock elapsed s query profile views with
  | .done block => return .done block
  | .timeout item block => return .timeout item block
  | .advanced next letter count =>
    let outcome ← NativeUseSearchRegister14.run program service query next.state l.storage
      addresses allocation parent letter next.key
    return .attempted outcome letter count

structure Readable (s : State) (l : Layout) (q : Descriptor) (h : Header)
    (addresses : List Nat) (places : List Place) (limit states timeout : Nat)
    (query : Query) (views : Views query) (before : RustSearchInit.State query)
    (letters : List Scalar) : Prop where
  graph : NativeUseSearchGenerate14.Readable s places limit l.storage.table query views before.store
  physical : StateAt s l.storage q addresses before.store
  header : VecHeader14.read s.bytes l.storage.table = some h
  bound : WordAt s.bytes l.storage.stateLimit states
  clock : WordAt s.bytes l.clock.address timeout
  generated : WordAt s.bytes l.generated before.generated
  letters : NativeUseSearchIterator14.At s l.iterator letters

def RuntimeByte (s : State) (l : Layout) (p : Nat) : Prop :=
  NativeUseSearchIterator14.ByteAt s l.iterator p ∨ (l.generated ≤ p ∧ p < l.generated+8)

def Protected (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat)
    (places : List Place) (limit : Nat) (query : Query) (views : Views query) (p : Nat) : Prop :=
  NativeUseSearchGenerate14.Protected s places limit l.storage.table query views p ∨
    NativeUseSearchRegister14.Protected s l.storage q addresses query p

structure Writes {query : Query} (program : Program) (s : State) (l : Layout) (q : Descriptor)
    (h : Header) (addresses : List Nat) (allocation : Layouts) (before : RustSearchInit.State query)
    (parent states : Nat) (letter : Scalar) (key : Key query) : Prop where
  room : WriteRoom s allocation key
  separate : ∀ p, NativeUseSearchRegister14.Protected s l.storage q addresses query p →
    NativeUseSearchKeyClone14.Apart allocation.temporary query key p ∧
      NativeUseSearchKeyClone14.Apart allocation.visited query key p
  freshGeometry : ∀ t, NativeUseSearchRegister14.stage program query s allocation key = some t →
    NativeUseSearchKey14.At query t allocation.temporary.base key →
    key ∉ before.store.visited → before.store.nodes.length < states →
    NativeUseSearchPublish14.Ready t l.storage.table l.storage.queue allocation.successor h q
      (child allocation parent letter) key before.store
  retain : ∀ t, NativeUseSearchRegister14.stage program query s allocation key = some t →
    ∀ a ∈ addresses++[allocation.visited.base], ∀ p, NativeUseSearchKey14.KeyByte query t a p →
      allocation.successor.Outside query l.storage.table l.storage.queue h q p
  runtime : ∀ p, RuntimeByte s l p →
    NativeUseSearchKeyClone14.Apart allocation.temporary query key p ∧
      NativeUseSearchKeyClone14.Apart allocation.visited query key p ∧
      allocation.successor.Outside query l.storage.table l.storage.queue h q p

theorem run_empty {query : Query} {s : State} {l : Layout} {frame : Frame} {views : Views query}
    {parent elapsed : Nat} {program : Program} {service : KeyServices14.Service}
    {addresses : List Nat} {allocation : Layouts} (advance : AdvancePlan) (profile : Profile query)
    (done : NativeUseSearchIterator14.At s l.iterator []) :
    run advance program service frame query profile views s l parent elapsed addresses allocation =
      some (.done (NativeUseSearchGenerate14.resumeBlock query)) := by
  simp [run,NativeUseSearchGenerate14.run_empty profile advance done]

theorem run_timeout {query : Query} {s : State} {l : Layout} {frame : Frame} {views : Views query}
    {parent elapsed timeout : Nat} {program : Program} {service : KeyServices14.Service}
    {addresses : List Nat} {allocation : Layouts} {letter : Scalar} {tail : List Scalar}
    (advance : AdvancePlan) (profile : Profile query)
    (held : NativeUseSearchIterator14.At s l.iterator (letter::tail))
    (clock : WordAt s.bytes l.clock.address timeout)
    (clockApart : ∀ p, l.clock.address ≤ p → p < l.clock.address+8 →
      NativeUseSearchIterator14.Outside l.iterator p)
    (expired : 1000000*timeout ≤ elapsed) :
    ∃ item, run advance program service frame query profile views s l parent elapsed addresses allocation =
        some (.timeout item (NativeUseSearchGenerate14.timeoutBlock query)) ∧
      item.letter = letter ∧ NativeUseSearchIterator14.At item.state l.iterator tail ∧
      ∀ p, NativeUseSearchIterator14.Outside l.iterator p → item.state.bytes p = s.bytes p := by
  obtain ⟨item,ran,same,rest,kept⟩ :=
    NativeUseSearchGenerate14.run_timeout (table := l.storage.table) (id := parent)
      (counter := l.generated) (frame := frame) (views := views) profile advance held clock clockApart expired
  exact ⟨item,by simp [run,ran],same,rest,kept⟩

theorem live_refines {bytes manifest rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : CapturedKeys14.Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header} {views : Views query}
    {frame : Frame} {allocation : Layouts} {addresses : List Nat} {places : List Place}
    {limit states timeout parent elapsed : Nat} {before : RustSearchInit.State query}
    {node : Node query} {letter : Scalar} {tail : List Scalar}
    (profile : Profile query) (frameRoom : frame.Space)
    (known : Readable s l q h addresses places limit states timeout query views before (letter::tail))
    (selected : RustSearchStorage.nodeAt before.store parent = some node)
    (valid : RustSearchMachine.Valid query node.key) (live : elapsed < 1000000*timeout)
    (fits : before.generated+1 < 2^64)
    (clockApart : ∀ p, l.clock.address ≤ p → p < l.clock.address+8 →
      NativeUseSearchIterator14.Outside l.iterator p)
    (counterApart : ∀ p, l.generated ≤ p → p < l.generated+8 →
      NativeUseSearchIterator14.Outside l.iterator p)
    (iteratorApart : ∀ item, NativeUseSearchIterator14.next s l.iterator = some (some item) →
      ∀ p, NativeUseSearchIterator14.ByteAt item.state l.iterator p →
        NativeUseSearchGenerate14.Outside l.generated p)
    (separate : ∀ p, Protected s l q addresses places limit query views p →
      NativeUseSearchIterator14.Outside l.iterator p ∧ NativeUseSearchGenerate14.Outside l.generated p)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap states).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (writeRoom : ∀ t key, RustSearchMachine.step query profile node.key letter = some key →
      NativeUseSearchGenerate14.run im.step.advance.plan frame l.storage.table parent l.iterator l.generated
        l.clock elapsed s query profile views =
        some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
      Writes keys.program t l q h addresses allocation before parent states letter key) :
    ∃ key outcome,
      run im.step.advance.plan keys.program service frame query profile views s l parent elapsed addresses allocation =
        some (.attempted outcome letter (before.generated+1)) ∧
      RustSearchSuccessor.attempt profile states before parent letter =
        some (outcome.abstract before (child allocation parent letter) key) ∧
      RustSearchMachine.meaning query key =
        RustSearchMachine.semanticStep query profile (RustSearchMachine.meaning query node.key) letter ∧
      After l.storage q allocation.successor before (child allocation parent letter) key outcome ∧
      NativeUseSearchIterator14.At (outcomeState outcome) l.iterator tail ∧
      WordAt (outcomeState outcome).bytes l.generated (before.generated+1) := by
  obtain ⟨key,computed,_,semantic⟩ := RustSearchMachine.key_step_correct query profile node.key valid letter
  obtain ⟨item,t,loaded,_,remainder,runStep,count,post⟩ :=
    NativeUseSearchGenerate14.run_live im profile frameRoom known.graph selected known.letters known.clock
      known.generated live fits clockApart counterApart (fun p occurs => separate p (Or.inl occurs))
  simp only [computed,Option.map_some] at runStep
  obtain ⟨other,read,_,_,_,frameNext⟩ := NativeUseSearchIterator14.next_some known.letters
  have equal : other = item := Option.some.inj (Option.some.inj (read.symm.trans loaded))
  subst other
  have same (p : Nat) (safe : Protected s l q addresses places limit query views p) :
      t.bytes p = s.bytes p := by
    rw [post.bytes]
    exact (NativeUseSearchGenerate14.increment_frame (separate p safe).2).trans
      (frameNext p (separate p safe).1)
  have physical := NativeUseSearchRegister14.state_frame known.physical
    (fun p live => same p (Or.inr (Or.inl live)))
  have header : SameBytes s.bytes t.bytes l.storage.table 24 :=
    fun p lo hi => same p (Or.inr (Or.inl (Or.inl (Or.inl ⟨lo,hi⟩))))
  have config : WordAt t.bytes l.storage.stateLimit states :=
    SameBytes.word (fun p lo hi => same p (Or.inr (Or.inr ⟨lo,hi⟩))) known.bound
  have rest : NativeUseSearchIterator14.At t l.iterator tail :=
    NativeUseSearchIterator14.frame remainder (fun p live => by
      rw [post.bytes]
      exact NativeUseSearchGenerate14.increment_frame (iteratorApart item loaded p live))
  let writes := writeRoom t key computed runStep
  obtain ⟨outcome,ran,abstract,after,framed⟩ :=
    NativeUseSearchRegister14.run_refines keys service profile selected computed physical config
      (header.read_header.trans known.header) writes.room writes.separate visitedRoom queueRoom
      writes.freshGeometry writes.retain
  have runtime (p : Nat) (needed : RuntimeByte t l p) :
      (outcomeState outcome).bytes p = t.bytes p := by
    obtain ⟨first,second,third⟩ := writes.runtime p needed
    exact framed p first second third
  exact ⟨key,outcome,by simp [run,runStep,ran],abstract,semantic,after,
    NativeUseSearchIterator14.frame rest (fun p live => runtime p (Or.inl live)),
    SameBytes.word (fun p lo hi => runtime p (Or.inr ⟨lo,hi⟩)) count⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchAttempt14
