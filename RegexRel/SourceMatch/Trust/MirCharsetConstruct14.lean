module

public import RegexRel.SourceMatch.Trust.MirBox14
public import RegexRel.SourceMatch.Trust.MirNormalizationAdmission14
public import RegexRel.MatchRelA3CharsetMergeRefine

/-! Connect the actual interval constructor call to the one-element
box initialization, box_assume_init_into_vec, and full normalization
callee. Neither interval contents nor normalized output is supplied
by a caller. These are logical executions under E1/E4's layout and
ordinary allocation/primitive contracts, not a native allocator proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCharsetConstruct14

open MirBox14 (Layout Box Usize)
open MirNormalization14 (WordInterval Vector project)
open MirInterval14 (scalarWord)

def pack (layout : Layout) (b : Box) (item : WordInterval) : Option (Box × Vector) := do
  let ptr ← MirBox14.exposePointer b
  let after ← MirBox14.storeItem layout b ptr item
  MirBox14.intoVec after

theorem pack_exact (layout : Layout) (owner : Nat) (address : Usize) (item : WordInterval)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    pack layout (MirBox14.fresh owner address) item =
      some (MirBox14.dead (MirBox14.fresh owner address),MirBorrow14.fresh (owner+1) [item]) := by
  rw [pack,MirBox14.fresh_pointer]
  change (MirBox14.storeItem layout (MirBox14.fresh owner address)
    (MirBox14.pointer (MirBox14.fresh owner address)) item).bind MirBox14.intoVec = _
  rw [MirBox14.initialized_exact layout owner address item admitted]
  exact MirBox14.vector_exact (MirBox14.fresh owner address) item rfl

theorem pack_refuses_guards (layout : Layout) (owner : Nat) (address : Usize) (item : WordInterval)
    (failed : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = false) :
    pack layout (MirBox14.fresh owner address) item = none := by
  rw [pack,MirBox14.fresh_pointer]
  change (MirBox14.storeItem layout (MirBox14.fresh owner address)
    (MirBox14.pointer (MirBox14.fresh owner address)) item).bind MirBox14.intoVec = none
  rw [MirBox14.guards_required _ _ _ _ failed]
  rfl

def endpoints (lo hi : Scalar) : WordInterval := ⟨scalarWord lo,scalarWord hi⟩
def intervalValue (lo hi : Scalar) : Interval := ⟨lo.val,hi.val⟩

@[simp] theorem endpoints_project (lo hi : Scalar) : project (endpoints lo hi) = intervalValue lo hi := rfl

structure RangeReceipt where
  box : Box
  normalizer : MirNormalizationEntry14.FullReceipt

/-- CharSet::from_interval: allocate first, cast and move both scalar
arguments to Interval::new, move its actual returned _5 interval into
initialized memory, consume the box to a Vec and invoke normalization
on that actual Vec. -/
def fromInterval (layout : Layout) (owner : Nat) (address : Usize) (lo hi : Scalar) : Option RangeReceipt := do
  let b := MirBox14.fresh owner address
  let f ← MirInterval14.fromCall (MirInterval14.charEntry lo hi)
  let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable f (.move 5) | none
  let (dead,vec) ← pack layout b ⟨a,z⟩
  let normalized ← MirNormalizationEntry14.body vec
  return ⟨dead,normalized⟩

theorem actual_returned_interval (lo hi : Scalar) :
    MirFrame14.fetch MirInterval14.copyable (MirInterval14.callFrame lo hi) (.move 5) =
      some (.interval (scalarWord lo) (scalarWord hi),MirFrame14.put (MirInterval14.callFrame lo hi) 5 none) := by
  simp [MirFrame14.fetch,MirInterval14.caller_locals lo hi]

theorem range_success (layout : Layout) (owner : Nat) (address : Usize) (lo hi : Scalar)
    (ordered : lo.val ≤ hi.val)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    ∃ receipt, fromInterval layout owner address lo hi = some receipt ∧
      receipt.box.live = false ∧ receipt.box.payload = none ∧
      receipt.normalizer.source.contents = none ∧
      receipt.normalizer.loop.iterator.contents = none ∧
      receipt.normalizer.loop.accumulator.contents = none ∧
      receipt.normalizer.loop.value.map project = RustCharsetPrimitives.range lo hi := by
  let input := MirBorrow14.fresh (owner+1) [endpoints lo hi]
  obtain ⟨normalized,ran,sourceDead,finished,output⟩ := MirNormalizationEntry14.body_exact input
    [endpoints lo hi] rfl rfl (by change 1 < 2^64; decide)
  refine ⟨⟨MirBox14.dead (MirBox14.fresh owner address),normalized⟩,?_,rfl,rfl,sourceDead,
    finished.2.1,finished.2.2.1,?_⟩
  · unfold fromInterval
    rw [MirInterval14.child_call_exact lo hi,if_pos ordered]
    change (do
      let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable (MirInterval14.callFrame lo hi) (.move 5) | none
      let (dead,vec) ← pack layout (MirBox14.fresh owner address) ⟨a,z⟩
      let result ← MirNormalizationEntry14.body vec
      return (⟨dead,result⟩ : RangeReceipt)) = _
    rw [actual_returned_interval]
    change (pack layout (MirBox14.fresh owner address) (endpoints lo hi)).bind (fun (dead,vec) =>
      (MirNormalizationEntry14.body vec).bind (fun result => some (⟨dead,result⟩ : RangeReceipt))) = _
    rw [pack_exact layout owner address (endpoints lo hi) admitted]
    change (MirNormalizationEntry14.body input).bind (fun result => some (⟨MirBox14.dead (MirBox14.fresh owner address),result⟩ : RangeReceipt)) = _
    rw [ran]
    rfl
  · rw [output, List.map_singleton,endpoints_project,MatchRelA3Charset.pinned_normalize_exact]
    rfl

theorem range_reversed (layout : Layout) (owner : Nat) (address : Usize) (lo hi : Scalar)
    (reversed : hi.val < lo.val) : fromInterval layout owner address lo hi = none := by
  simp [fromInterval,MirInterval14.child_call_exact lo hi,Nat.not_le_of_gt reversed]

theorem range_projection (layout : Layout) (owner : Nat) (address : Usize) (lo hi : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    (fromInterval layout owner address lo hi).map (fun r => r.normalizer.loop.value.map project) =
      RustCharsetPrimitives.checkedRange lo hi := by
  by_cases ordered : lo.val ≤ hi.val
  · obtain ⟨r,ran,_,_,_,_,_,value⟩ := range_success layout owner address lo hi ordered admitted
    simp [ran,value,RustCharsetPrimitives.checkedRange,ordered]
  · rw [range_reversed layout owner address lo hi (Nat.lt_of_not_ge ordered)]
    simp [RustCharsetPrimitives.checkedRange,ordered]

def singletonArgs (letter : Scalar) : MirFrame14.Frame MirInterval14.Value := MirFrame14.args [.scalar letter]

/-- Singleton's bb0/bb1 performs one cast and then copies that very
    same word into both formal parameters of Interval::new. -/
def singletonCall (letter : Scalar) : Option (MirFrame14.Frame MirInterval14.Value) := do
  let f ← MirInterval14.Instr.exec (.castChar 2 (.copy 1)) (singletonArgs letter)
  MirFrame14.call MirInterval14.copyable MirInterval14.result f [.copy 2,.copy 2] 5

def singletonFrame (letter : Scalar) : MirFrame14.Frame MirInterval14.Value :=
  MirFrame14.put (MirFrame14.put (singletonArgs letter) 2 (some (.word (scalarWord letter)))) 5
    (some (.interval (scalarWord letter) (scalarWord letter)))

theorem singleton_call_exact (letter : Scalar) : singletonCall letter = some (singletonFrame letter) := by
  have h := MirInterval14.return_exact (scalarWord letter) (scalarWord letter)
  change MirInterval14.result (MirFrame14.put (MirFrame14.put MirFrame14.empty 1 (some (.word (scalarWord letter)))) 2
    (some (.word (scalarWord letter)))) = _ at h
  simp [singletonCall,singletonArgs,singletonFrame,MirInterval14.Instr.exec,MirInterval14.readScalar,
    MirFrame14.fetch,MirFrame14.call,MirFrame14.collect,MirFrame14.init,MirFrame14.args,
    MirFrame14.install,MirFrame14.put,MirFrame14.empty,MirInterval14.copyable,h]

structure SingletonReceipt where
  box : Box
  vector : Vector
  value : List WordInterval

def singleton (layout : Layout) (owner : Nat) (address : Usize) (letter : Scalar) : Option SingletonReceipt := do
  let b := MirBox14.fresh owner address
  let f ← singletonCall letter
  let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable f (.move 5) | none
  let (dead,vec) ← pack layout b ⟨a,z⟩
  let (moved,items) ← MirVectorLoans14.moveOut vec
  return ⟨dead,moved,items⟩

theorem singleton_exact (layout : Layout) (owner : Nat) (address : Usize) (letter : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    ∃ r, singleton layout owner address letter = some r ∧ r.box.live = false ∧
      r.vector.contents = none ∧ r.value.map project = RustCharsetPrimitives.singleton letter := by
  let value := endpoints letter letter
  let vec := MirBorrow14.fresh (owner+1) [value]
  refine ⟨⟨MirBox14.dead (MirBox14.fresh owner address),MirVectorLoans14.moved vec,[value]⟩,?_,rfl,rfl,rfl⟩
  have loaded :
      MirFrame14.fetch MirInterval14.copyable (singletonFrame letter) (.move 5) =
        some (.interval (scalarWord letter) (scalarWord letter),MirFrame14.put (singletonFrame letter) 5 none) := by
    simp [singletonFrame,MirFrame14.fetch]
  unfold singleton
  rw [singleton_call_exact letter]
  change (do
    let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable (singletonFrame letter) (.move 5) | none
    let (dead,vec) ← pack layout (MirBox14.fresh owner address) ⟨a,z⟩
    let (moved,items) ← MirVectorLoans14.moveOut vec
    return (⟨dead,moved,items⟩ : SingletonReceipt)) = _
  rw [loaded]
  change (do
    let (dead,vec) ← pack layout (MirBox14.fresh owner address) value
    let (moved,items) ← MirVectorLoans14.moveOut vec
    return (⟨dead,moved,items⟩ : SingletonReceipt)) = _
  rw [pack_exact layout owner address value admitted]
  change (MirVectorLoans14.moveOut vec).bind (fun (dead,items) => some (⟨MirBox14.dead (MirBox14.fresh owner address),dead,items⟩ : SingletonReceipt)) = _
  rw [MirVectorLoans14.move_exact vec [value] rfl rfl]
  rfl

end RegexRel.SourceMatch.Trust.MirCharsetConstruct14
