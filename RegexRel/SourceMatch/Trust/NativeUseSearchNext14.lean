module

public import RegexRel.SourceMatch.Trust.NativeUseSearchSupply14
public import RegexRel.SourceMatch.Trust.NativeUseStep14
public import RegexRel.SourceRelation.Checked.ReachCatalog11

/-! The reached search workers index their node Vec with the popped ID
and project the subset arguments. The representative iterator supplies
the four-byte scalar argument in the same heap. The product worker
performs the right lookup after the left transition returns. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchNext14

open NativeDomainOwners14 (State)
open NativeFrame14 (Stack Cell)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeLoan14 (Place)
open NativeUseAdvance14 (FrameReady Value)
open NativeUseBorrow14 (Restored)
open NativeUseSearchKey14 (TableAt readComponent)
open NativeUseSearchSupply14 (LettersAt)
open NativeUseStep14 (GraphAt NfaView)
open RustSearchMachine (Query Profile Key)
open RustSearchStorage (Store Node nodeAt)

def singleBody : Option PublicPin.Body :=
  SourceRelation.Checked.Reach11.supplements.find? (fun b => b.first == 13901)

def productBody : Option PublicPin.Body :=
  SourceRelation.Checked.Reach11.supplements.find? (fun b => b.first == 13240)

structure Image (bytes : ByteArray) (manifest : String) where
  step : NativeUseScan14.Image bytes manifest
  single : PublicPin.Body
  product : PublicPin.Body
  selectedSingle : singleBody = some single
  selectedProduct : productBody = some product
  boundSingle : PublicPin.Bound single (step.raw.image.splitOn "\n")
  boundProduct : PublicPin.Bound product (step.raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let step ← NativeUseScan14.load bytes manifest
  match a : singleBody, b : productBody with
  | some single, some product =>
    let rows := step.raw.image.splitOn "\n"
    if good : single.check rows = true ∧ product.check rows = true then
      return ⟨step,single,product,a,b,PublicPin.Body.check_iff.mp good.1,
        PublicPin.Body.check_iff.mp good.2⟩
    else none
  | _,_ => none

def Views : Query → Type
  | .single _ => NfaView
  | .product _ _ _ => NfaView × NfaView

def GraphsAt (s : State) (places : List Place) : (query : Query) → Views query → Prop
  | .single nfa, view => GraphAt s places view nfa
  | .product _ left right, (a,b) => GraphAt s places a left ∧ GraphAt s places b right

structure Frame where
  base : Nat
  capacity : Nat
  stack : Stack Value

/-- The scalar argument is initialized by the caller. The three working
    slots used by the reached label call start vacant in the callee. -/
structure Frame.Space (f : Frame) : Prop where
  room : f.base+37 ≤ f.capacity
  scalar : (f.stack (f.base+3)).value = none
  transition : (f.stack (f.base+23)).value = none
  loan : (f.stack (f.base+25)).value = none
  answer : (f.stack (f.base+24)).value = none

def Frame.prepare (f : Frame) (letter : Scalar) : Option (Stack Value) :=
  NativeUseAdvance14.init f.base f.capacity f.stack 3 (.scalar letter)

theorem Frame.prepared {f : Frame} (space : f.Space) (letter : Scalar) :
    ∃ stack, f.prepare letter = some stack ∧ FrameReady f.base f.capacity stack letter := by
  let stack := NativeUseAdvance14.put f.base f.stack 3 (.initialized (.scalar letter))
  refine ⟨stack,NativeUseAdvance14.init_exact space.room (by decide) space.scalar,space.room,?_,?_,?_,?_⟩
  · simp [stack,NativeUseAdvance14.put,NativeFrame14.setCell]
  · simpa [stack,NativeUseAdvance14.put,NativeFrame14.setCell] using space.transition
  · simpa [stack,NativeUseAdvance14.put,NativeFrame14.setCell] using space.loan
  · simpa [stack,NativeUseAdvance14.put,NativeFrame14.setCell] using space.answer

def callSide (plan : AdvancePlan) (f : Frame) (g : RustNfaArena.Nfa)
    (p : RustSearchMachine.Side g) (view : NfaView) (s : State)
    (ids : List Nat) (letter : Scalar) : Option NativeUseStep14.Returned := do
  let stack ← f.prepare letter
  NativeUseStep14.step plan f.base f.capacity p.capacity view g ids s stack

theorem call_side_exact {bytes manifest} (im : NativeUseScan14.Image bytes manifest)
    {s : State} {places : List Place} {limit : Nat} {view : NfaView} {g : RustNfaArena.Nfa}
    {f : Frame} (p : RustSearchMachine.Side g)
    (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (graph : GraphAt s places view g) (space : f.Space) (ids : List Nat) (letter : Scalar) :
    ∃ t stack, callSide im.advance.plan f g p view s ids letter =
        (RustNfaStep.step g p.capacity ids letter).map (fun next => ⟨stack,t,next,21⟩) ∧
      Restored s t places limit := by
  obtain ⟨_,prepared,ready⟩ := Frame.prepared space letter
  obtain ⟨t,stack,ran,post,_⟩ := NativeUseStep14.step_exact im heap fence graph ready (slots := p.capacity) ids
  exact ⟨t,stack,by simp [callSide,prepared,ran],post⟩

structure StepResult (query : Query) where
  state : State
  key : Key query
  block : Nat

def stepBlock : Query → Nat
  | .single _ => 52
  | .product _ _ _ => 64

def call (plan : AdvancePlan) (f : Frame) (table id : Nat) (s : State) (letter : Scalar) :
    (query : Query) → Profile query → Views query → Option (StepResult query)
  | query@(.single g), profile, view => do
    let ids ← readComponent query s table id 0
    let answer ← callSide plan f g profile view s ids letter
    return ⟨answer.state,answer.states,52⟩
  | query@(.product _ left right), (a,b), (av,bv) => do
    let first ← readComponent query s table id 0
    let aOut ← callSide plan f left a av s first letter
    let second ← readComponent query aOut.state table id 24
    let bOut ← callSide plan f right b bv aOut.state second letter
    return ⟨bOut.state,(aOut.states,bOut.states),64⟩

theorem call_exact {bytes manifest} (im : NativeUseScan14.Image bytes manifest)
    {query : Query} {s : State} {table id limit : Nat} {places : List Place}
    {store : Store query} {node : Node query} {f : Frame} {views : Views query}
    (profile : Profile query) (space : f.Space)
    (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (graphs : GraphsAt s places query views)
    (nodes : TableAt s table store) (selected : nodeAt store id = some node) (letter : Scalar) :
    ∃ t, call im.advance.plan f table id s letter query profile views =
        (RustSearchMachine.step query profile node.key letter).map
          (fun k => ⟨t,k,stepBlock query⟩) ∧ Restored s t places limit := by
  cases query with
  | single g =>
    have read := NativeUseSearchKey14.single_component nodes selected
    obtain ⟨t,stack,ran,post⟩ := call_side_exact im profile heap fence graphs space node.key letter
    refine ⟨t,?_,post⟩
    cases stepped : RustNfaStep.step g profile.capacity node.key letter <;>
      simp [call,read,ran,RustSearchMachine.step,stepped,stepBlock]
  | product kind left right =>
    obtain ⟨a,b⟩ := profile
    obtain ⟨av,bv⟩ := views
    obtain ⟨ga,gb⟩ := graphs
    have first := (NativeUseSearchKey14.product_components nodes selected).1
    obtain ⟨t,stack,ran,post⟩ :=
      call_side_exact im a heap fence ga space node.key.1 letter
    cases aStep : RustNfaStep.step left a.capacity node.key.1 letter with
    | none =>
      exact ⟨t,by simp [call,first,ran,RustSearchMachine.step,aStep],post⟩
    | some aKey =>
      have kept := NativeUseSearchKey14.table_frame nodes (fun p _ => congrFun post.bytes p)
      have second := (NativeUseSearchKey14.product_components kept selected).2
      obtain ⟨u,last,more,fresh⟩ :=
        call_side_exact im b post.heap post.fence (gb.later post) space node.key.2 letter
      refine ⟨u,?_,post.trans fresh⟩
      cases stepped : RustNfaStep.step right b.capacity node.key.2 letter <;>
        simp [call,first,ran,aStep,second,more,RustSearchMachine.step,stepped,stepBlock]

structure Candidate (query : Query) where
  step : StepResult query
  letter : Scalar
  cursor : Nat

def candidate (plan : AdvancePlan) (f : Frame) (table id vec cursor : Nat) (s : State)
    (query : Query) (profile : Profile query) (views : Views query) : Option (Option (Candidate query)) := do
  let item ← NativeUseSearchSupply14.next s vec cursor
  match item with
  | none => return none
  | some (letter,next) =>
    let advanced ← call plan f table id s letter query profile views
    return some ⟨advanced,letter,next⟩

theorem candidate_end {query : Query} {s : State} {table id vec : Nat} {letters : List Scalar}
    {f : Frame} {views : Views query} (profile : Profile query) (plan : AdvancePlan)
    (characters : LettersAt s vec letters) :
    candidate plan f table id vec letters.length s query profile views = some none := by
  simp [candidate,NativeUseSearchSupply14.next_exact characters]

theorem candidate_exact {bytes manifest} (im : Image bytes manifest)
    {query : Query} {s : State} {table id vec cursor limit : Nat} {places : List Place}
    {store : Store query} {node : Node query} {f : Frame} {views : Views query}
    {letters : List Scalar} {letter : Scalar}
    (profile : Profile query) (space : f.Space)
    (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (graphs : GraphsAt s places query views)
    (nodes : TableAt s table store) (selected : nodeAt store id = some node)
    (characters : LettersAt s vec letters) (next : letters[cursor]? = some letter) :
    ∃ t, candidate im.step.advance.plan f table id vec cursor s query profile views =
        (RustSearchMachine.step query profile node.key letter).map
          (fun key => some ⟨⟨t,key,stepBlock query⟩,letter,cursor+1⟩) ∧ Restored s t places limit := by
  have selectedLetter := NativeUseSearchSupply14.next_exact characters cursor
  simp [next,(List.getElem?_eq_some_iff.mp next).1.le] at selectedLetter
  obtain ⟨t,ran,post⟩ := call_exact im.step profile space heap fence graphs nodes selected letter
  refine ⟨t,?_,post⟩
  cases stepped : RustSearchMachine.step query profile node.key letter <;>
    simp [candidate,selectedLetter,ran,stepped]

theorem checked_candidate {bytes manifest} (im : Image bytes manifest)
    {query : Query} {s : State} {table id vec cursor limit : Nat} {places : List Place}
    {store : Store query} {node : Node query} {f : Frame} {views : Views query}
    {letters : List Scalar} {letter : Scalar}
    (profile : Profile query) (space : f.Space)
    (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (graphs : GraphsAt s places query views)
    (nodes : TableAt s table store) (selected : nodeAt store id = some node)
    (valid : RustSearchMachine.Valid query node.key)
    (characters : LettersAt s vec letters) (next : letters[cursor]? = some letter) :
    PublicPin.Bound im.single (im.step.raw.image.splitOn "\n") ∧
      PublicPin.Bound im.product (im.step.raw.image.splitOn "\n") ∧
      PublicPin.Bound PublicPin.pin51507 (im.step.raw.image.splitOn "\n") ∧
      ∃ t key, candidate im.step.advance.plan f table id vec cursor s query profile views =
          some (some ⟨⟨t,key,stepBlock query⟩,letter,cursor+1⟩) ∧
        Restored s t places limit ∧ RustSearchMachine.Valid query key ∧
        RustSearchMachine.meaning query key =
          RustSearchMachine.semanticStep query profile (RustSearchMachine.meaning query node.key) letter := by
  obtain ⟨key,computed,admitted,meaning⟩ := RustSearchMachine.key_step_correct query profile node.key valid letter
  obtain ⟨t,ran,post⟩ := candidate_exact im profile space heap fence graphs nodes selected characters next
  exact ⟨im.boundSingle,im.boundProduct,im.step.advance.body,t,key,by simpa [computed] using ran,
    post,admitted,meaning⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchNext14
