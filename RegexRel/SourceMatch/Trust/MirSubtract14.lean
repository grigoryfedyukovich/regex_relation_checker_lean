module

public import RegexRel.SourceMatch.Trust.MirIntersect14
public import RegexRel.RustCharsetSubtract

/-! Typed subtraction with restarted removal iterators, the actual checked
predecessor and saturating successor operands, and output ownership.
The iterator operations are logical contracts for Rust's slice machinery. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSubtract14

open MirInterval14 (U32)
open MirNormalization14 (WordInterval Vector project upper saturatingOne)
open MirVectorLoans14
abbrev maximum := RustCharsetPrimitives.u32Max

def predecessor (w : U32) : U32 := ⟨w.val-1,by have h := w.isLt; omega⟩

def nextCursor (cur : U32) (removed : WordInterval) : U32 :=
  upper cur (saturatingOne removed.hi)

theorem next_value (cur : U32) (removed : WordInterval) :
    (nextCursor cur removed).val = max cur.val (RustCharsetNormalize.saturatingSuccessor maximum removed.hi.val) := by
  simp [nextCursor,MirNormalization14.upper_value,MirNormalization14.saturating_value,
    RustCharsetNormalize.saturatingSuccessor,RustCharsetPrimitives.u32Max]

def emit (out : Vector) (lo hi : U32) : Option Vector := do
  let .interval a b ← MirInterval14.result (MirInterval14.entry lo hi) | none
  append out ⟨a,b⟩

theorem emit_exact (out : Vector) (lo hi : U32) (acc : List WordInterval)
    (ordered : lo.val ≤ hi.val) (free : out.loans = []) (contents : out.contents = some acc) :
    emit out lo hi = some (appended out acc ⟨lo,hi⟩) := by
  rw [emit,MirInterval14.return_exact,if_pos ordered]
  exact append_exact out acc ⟨lo,hi⟩ free contents

def finish (out : Vector) (cur ending : U32) : Option Vector :=
  if cur.val ≤ ending.val then emit out cur ending else some out

def before (out : Vector) (cur : U32) (removed : WordInterval) : Option Vector :=
  if cur.val < removed.lo.val then
    if 0 < removed.lo.val then emit out cur (predecessor removed.lo) else none
  else some out

def beforeValues (cur : U32) (removed : WordInterval) : List Interval :=
  if cur.val < removed.lo.val then [⟨cur.val,removed.lo.val-1⟩] else []

structure Exit (out : Vector) (acc : List WordInterval) (values : List Interval) where
  cell : Vector
  rev : List WordInterval
  contents : cell.contents = some rev
  free : cell.loans = []
  owner : cell.owner = out.owner
  exactValue : rev.reverse.map project = acc.reverse.map project ++ values

theorem finish_exact (out : Vector) (cur ending : U32) (acc : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some acc) :
    ∃ r : Exit out acc (RustCharsetSubtract.remainder cur.val ending.val),
      finish out cur ending = some r.cell := by
  by_cases h : cur.val ≤ ending.val
  · refine ⟨⟨appended out acc ⟨cur,ending⟩,⟨cur,ending⟩::acc,rfl,free,rfl,?_⟩,?_⟩
    · simp [RustCharsetSubtract.remainder,h,project]
    · simp [finish,h,emit_exact out cur ending acc h free contents]
  · exact ⟨⟨out,acc,contents,free,rfl,by simp [RustCharsetSubtract.remainder,h]⟩,by simp [finish,h]⟩

theorem before_exact (out : Vector) (cur : U32) (removed : WordInterval) (acc : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some acc) :
    ∃ r : Exit out acc (beforeValues cur removed), before out cur removed = some r.cell := by
  by_cases h : cur.val < removed.lo.val
  · have pos : 0 < removed.lo.val := by omega
    have ordered : cur.val ≤ (predecessor removed.lo).val := by change cur.val ≤ removed.lo.val-1; omega
    refine ⟨⟨appended out acc ⟨cur,predecessor removed.lo⟩,⟨cur,predecessor removed.lo⟩::acc,rfl,free,rfl,?_⟩,?_⟩
    · simp [beforeValues,h,project,predecessor]
    · simp [before,h,pos,emit_exact out cur (predecessor removed.lo) acc ordered free contents]
  · exact ⟨⟨out,acc,contents,free,rfl,by simp [beforeValues,h]⟩,by simp [before,h]⟩

/-- bb9 advances the actual removal iterator; bb14-16 emit the interval
    only after the checked subtraction; bb19 stops once the cursor crosses. -/
def scan : Nat → Vector → Vector → U32 → U32 → Option Vector
  | 0,_,_,_,_ => none
  | fuel+1,it,out,cur,ending => do
    let (tail,item) ← nextItem it
    match item with
    | none => finish out cur ending
    | some removed =>
      if removed.hi.val < cur.val ∨ ending.val < removed.lo.val then
        scan fuel tail out cur ending
      else
        let acc ← before out cur removed
        let next := nextCursor cur removed
        if ending.val < next.val then some acc
        else scan fuel tail acc next ending

theorem scan_exact (it out : Vector) (xs acc : List WordInterval) (cur ending : U32)
    (itFree : it.loans = []) (itContents : it.contents = some xs)
    (outFree : out.loans = []) (outContents : out.contents = some acc) :
    ∃ r : Exit out acc (RustCharsetSubtract.scan maximum ending.val cur.val (xs.map project)),
      scan (xs.length+1) it out cur ending = some r.cell := by
  induction xs generalizing it out acc cur with
  | nil =>
    obtain ⟨receipt,ran⟩ := finish_exact out cur ending acc outFree outContents
    exact ⟨receipt,by simpa [scan,next_exact it [] itFree itContents] using ran⟩
  | cons removed rest ih =>
    have iter := next_exact it (removed::rest) itFree itContents
    let tail := pulled it (removed::rest)
    have tailFree : tail.loans = [] := itFree
    have tailContents : tail.contents = some rest := rfl
    let next := nextCursor cur removed
    have nextVal := next_value cur removed
    by_cases missed : removed.hi.val < cur.val ∨ ending.val < removed.lo.val
    · have missedFin : removed.hi < cur ∨ ending < removed.lo := missed
      obtain ⟨receipt,ran⟩ := ih tail out acc cur tailFree tailContents outFree outContents
      refine ⟨⟨receipt.cell,receipt.rev,receipt.contents,receipt.free,receipt.owner,?_⟩,?_⟩
      · simpa [RustCharsetSubtract.scan,project,missed,missedFin] using receipt.exactValue
      · rw [show (removed::rest).length+1 = (rest.length+1)+1 from by simp,scan,iter]
        simpa [missed,missedFin,tail] using ran
    · have missedFin : ¬ (removed.hi < cur ∨ ending < removed.lo) := missed
      obtain ⟨pre,pushed⟩ := before_exact out cur removed acc outFree outContents
      by_cases crossed : ending.val < next.val
      · refine ⟨⟨pre.cell,pre.rev,pre.contents,pre.free,pre.owner,?_⟩,?_⟩
        · have stop : ending.val < max cur.val (RustCharsetNormalize.saturatingSuccessor maximum removed.hi.val) := by rwa [← nextVal]
          simpa [RustCharsetSubtract.scan,project,missed,missedFin,stop,beforeValues] using pre.exactValue
        · rw [show (removed::rest).length+1 = (rest.length+1)+1 from by simp,scan,iter]
          simp [missed,missedFin,pushed,show ending < nextCursor cur removed from crossed]
      · obtain ⟨later,ran⟩ := ih tail pre.cell pre.rev next tailFree tailContents pre.free pre.contents
        refine ⟨⟨later.cell,later.rev,later.contents,later.free,later.owner.trans pre.owner,?_⟩,?_⟩
        · rw [later.exactValue,pre.exactValue,List.append_assoc]
          have stop : ¬ ending.val < max cur.val (RustCharsetNormalize.saturatingSuccessor maximum removed.hi.val) := by rwa [← nextVal]
          by_cases keep : cur.val < removed.lo.val
          · simp [RustCharsetSubtract.scan,project,missed,missedFin,stop,beforeValues,keep,show cur < removed.lo from keep,next,nextVal]
          · simp [RustCharsetSubtract.scan,project,missed,missedFin,stop,beforeValues,keep,show ¬ cur < removed.lo from keep,next,nextVal]
        · rw [show (removed::rest).length+1 = (rest.length+1)+1 from by simp,scan,iter]
          simpa [missed,missedFin,pushed,show ¬ ending < nextCursor cur removed from crossed,tail,next] using ran

structure Receipt where
  output : Vector
  value : List WordInterval

/-- Each yielded source interval constructs a NEW removal iterator from
    the original receiver list, not the previous iterator's suffix. -/
def outer (removed : List WordInterval) : Nat → Vector → Vector → Option Receipt
  | 0,_,_ => none
  | fuel+1,it,out => do
    let (tail,item) ← nextItem it
    match item with
    | none =>
      let (dead,rev) ← moveOut out
      return ⟨dead,rev.reverse⟩
    | some source =>
      let inner := MirBorrow14.fresh (max tail.owner out.owner+1) removed
      let after ← scan (removed.length+1) inner out source.lo source.hi
      outer removed fuel tail after

theorem outer_exact (removed source acc : List WordInterval) (it out : Vector)
    (itFree : it.loans = []) (itContents : it.contents = some source)
    (outFree : out.loans = []) (outContents : out.contents = some acc) :
    ∃ receipt, outer removed (source.length+1) it out = some receipt ∧
      receipt.output.contents = none ∧ receipt.output.owner = out.owner ∧
      receipt.value.map project = acc.reverse.map project ++
        RustCharsetSubtract.subtract maximum (source.map project) (removed.map project) := by
  induction source generalizing it out acc with
  | nil =>
    refine ⟨⟨moved out,acc.reverse⟩,?_,rfl,rfl,?_⟩
    · simp [outer,next_exact it [] itFree itContents,move_exact out acc outFree outContents]
    · simp [RustCharsetSubtract.subtract]
  | cons source rest ih =>
    let tail := pulled it (source::rest)
    let inner := MirBorrow14.fresh (max tail.owner out.owner+1) removed
    obtain ⟨step,ran⟩ := scan_exact inner out removed acc source.lo source.hi rfl rfl outFree outContents
    obtain ⟨receipt,finished,dead,owner,output⟩ := ih step.rev tail step.cell itFree rfl step.free step.contents
    refine ⟨receipt,?_,dead,owner.trans step.owner,?_⟩
    · rw [show (source::rest).length+1 = (rest.length+1)+1 from by simp,outer,next_exact it (source::rest) itFree itContents]
      simpa [tail,inner,ran] using finished
    · rw [output,step.exactValue,List.append_assoc]
      rfl

def body (left right : Vector) (l r : MirBorrow14.Ref) : Option Receipt := do
  let source ← MirBorrow14.read left l
  let remove ← MirBorrow14.read right r
  let it := MirBorrow14.fresh (max left.owner right.owner+1) source
  let out := MirBorrow14.fresh (it.owner+1) []
  outer remove (source.length+1) it out

theorem body_exact (left right : Vector) (l r : MirBorrow14.Ref) (source remove : List WordInterval)
    (hl : MirBorrow14.read left l = some source) (hr : MirBorrow14.read right r = some remove) :
    ∃ receipt, body left right l r = some receipt ∧ receipt.output.contents = none ∧
      receipt.value.map project = RustCharsetSubtract.subtract maximum (source.map project) (remove.map project) := by
  let it := MirBorrow14.fresh (max left.owner right.owner+1) source
  let out := MirBorrow14.fresh (it.owner+1) ([] : List WordInterval)
  obtain ⟨receipt,ran,dead,_,output⟩ := outer_exact remove source [] it out rfl rfl rfl rfl
  refine ⟨receipt,?_,dead,by simpa using output⟩
  simpa [body,hl,hr,it,out] using ran

theorem membership (left right : Vector) (l r : MirBorrow14.Ref) (source remove : List WordInterval)
    (hl : MirBorrow14.read left l = some source) (hr : MirBorrow14.read right r = some remove)
    (headroom : ∀ i ∈ source.map project, i.hi < maximum)
    (ordR : ∀ i ∈ remove, i.lo.val ≤ i.hi.val)
    (normL : RustIntervals.Normalized (source.map project))
    (normR : RustIntervals.Normalized (remove.map project)) :
    ∃ receipt, body left right l r = some receipt ∧
      RustIntervals.Normalized (receipt.value.map project) ∧
      ∀ ch, RustIntervals.test (receipt.value.map project) ch = true ↔
        RustIntervals.test (source.map project) ch = true ∧ RustIntervals.test (remove.map project) ch = false := by
  obtain ⟨receipt,ran,_,output⟩ := body_exact left right l r source remove hl hr
  refine ⟨receipt,ran,?_⟩
  rw [output]
  obtain ⟨norm,_,member⟩ := RustCharsetSubtract.subtract_contract maximum
    (source.map project) (remove.map project) headroom (MirNormalizeLookup14.bounded remove ordR) normL normR
  exact ⟨norm,member⟩

end RegexRel.SourceMatch.Trust.MirSubtract14
