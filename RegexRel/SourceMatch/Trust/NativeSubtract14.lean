module

public import RegexRel.SourceMatch.Trust.NativeGrow14
public import RegexRel.SourceMatch.Trust.MirSubtractAdmission14

/-! Execution of the pinned subtraction body on two byte-backed source slots
and an initialized empty destination. The loops hold indices into the source
allocations and reload interval bytes from the current heap. The inner index
starts at zero for each source interval, and both emission sites push online. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSubtract14

open MirInterval14 (U32)
open MirIntervalBytes14 (readInterval)
open MirNormalization14 (WordInterval project)
open MirSubtract14 (maximum predecessor nextCursor)
open NativeDomain14 (Slot fetch apart)
open NativeGrow14 (State push fold)

def emit (a b : Slot) (s : State) (lo hi : U32) : Option State := do
  let .interval l h ← MirInterval14.result (MirInterval14.entry lo hi) | none
  push [a,b] s ⟨l,h⟩

def finish (a b : Slot) (s : State) (cur ending : U32) : Option State :=
  if cur.val ≤ ending.val then emit a b s cur ending else some s

def before (a b : Slot) (s : State) (cur : U32) (removed : WordInterval) : Option State :=
  if cur.val < removed.lo.val then
    if 0 < removed.lo.val then emit a b s cur (predecessor removed.lo) else none
  else some s

/-- The removal iterator carries a byte-backed slice index and remaining
length. Its exhausted branch performs the final push at bb22. -/
def scan (a b : Slot) : Nat → Nat → State → U32 → U32 → Option State
  | 0,_,s,cur,ending => finish a b s cur ending
  | remaining+1,j,s,cur,ending => do
    let removed ← readInterval s.bytes (b.region.data+8*j)
    if removed.hi.val < cur.val ∨ ending.val < removed.lo.val then
      scan a b remaining (j+1) s cur ending
    else
      let acc ← before a b s cur removed
      let next := nextCursor cur removed
      if ending.val < next.val then finish a b acc next ending
      else scan a b remaining (j+1) acc next ending

def outer (a b : Slot) (removeCount : Nat) : Nat → Nat → State → Option State
  | 0,_,s => some s
  | remaining+1,i,s => do
    let source ← readInterval s.bytes (a.region.data+8*i)
    let after ← scan a b removeCount 0 s source.lo source.hi
    outer a b removeCount remaining (i+1) after

def Separated (a b d : Slot) : Prop := apart a b ∧ apart a d ∧ apart b d

instance (a b d : Slot) : Decidable (Separated a b d) := by
  unfold Separated
  infer_instance

def subtract (a b : Slot) (s : State) : Option State := do
  if Separated a b s.slot then
    let source ← fetch s.bytes a
    let removed ← fetch s.bytes b
    let [] ← fetch s.bytes s.slot | none
    outer a b removed.length source.length 0 s
  else none

/-- Bind the executable entry point to the complete captured MIR body. -/
def pinned (rows : List String) (a b : Slot) (s : State) : Option State := do
  let _ ← MirSubtractAdmission14.load rows
  subtract a b s

/-! These lists are used only to state and prove loop refinement. The
runner above neither constructs nor consumes them. -/

def finishWords (cur ending : U32) : List WordInterval :=
  if cur.val ≤ ending.val then [⟨cur,ending⟩] else []

def beforeWords (cur : U32) (removed : WordInterval) : List WordInterval :=
  if cur.val < removed.lo.val then [⟨cur,predecessor removed.lo⟩] else []

def scanWords (ending cur : U32) : List WordInterval → List WordInterval
  | [] => finishWords cur ending
  | removed::rest =>
    if removed.hi.val < cur.val ∨ ending.val < removed.lo.val then scanWords ending cur rest
    else
      let next := nextCursor cur removed
      beforeWords cur removed ++ (if ending.val < next.val then [] else scanWords ending next rest)

def subtractWords (source removed : List WordInterval) : List WordInterval :=
  source.flatMap fun i => scanWords i.hi i.lo removed

theorem scanWords_project (ending cur : U32) (removed : List WordInterval) :
    (scanWords ending cur removed).map project =
      RustCharsetSubtract.scan maximum ending.val cur.val (removed.map project) := by
  induction removed generalizing cur with
  | nil =>
    simp only [scanWords,finishWords,List.map_nil,RustCharsetSubtract.scan,RustCharsetSubtract.remainder]
    split <;> rfl
  | cons removed rest ih =>
    by_cases missed : removed.hi.val < cur.val ∨ ending.val < removed.lo.val
    · simpa only [scanWords,List.map_cons,RustCharsetSubtract.scan,project,ite_eq_left missed] using ih cur
    · have value := MirSubtract14.next_value cur removed
      simp only [scanWords,List.map_cons,RustCharsetSubtract.scan,project,ite_eq_right missed,
        List.map_append,beforeWords,← value]
      by_cases crossed : ending.val < (nextCursor cur removed).val <;>
        by_cases emits : cur.val < removed.lo.val <;>
        simp only [crossed,emits,ite_true,ite_false,ih,project,predecessor,
          List.map_cons,List.map_nil,List.nil_append,List.cons_append,List.append_nil]

theorem subtractWords_project (source removed : List WordInterval) :
    (subtractWords source removed).map project =
      RustCharsetSubtract.subtract maximum (source.map project) (removed.map project) := by
  induction source with
  | nil => rfl
  | cons source rest ih =>
    simp only [subtractWords,List.flatMap_cons,List.map_append,scanWords_project,
      List.map_cons,RustCharsetSubtract.subtract,project] at ih ⊢
    rw [ih]

private theorem emit_eq_push {a b s lo hi} (ordered : lo.val ≤ hi.val) :
    emit a b s lo hi = push [a,b] s ⟨lo,hi⟩ := by
  simp [emit,MirInterval14.return_exact,ordered]

private theorem finish_eq_fold (a b : Slot) (s : State) (cur ending : U32) :
    finish a b s cur ending = fold [a,b] s (finishWords cur ending) := by
  by_cases h : cur.val ≤ ending.val
  · simp [finish,finishWords,h,emit_eq_push h,fold]
  · simp [finish,finishWords,h,fold]

private theorem before_eq_fold (a b : Slot) (s : State) (cur : U32) (removed : WordInterval) :
    before a b s cur removed = fold [a,b] s (beforeWords cur removed) := by
  by_cases h : cur.val < removed.lo.val
  · have pos : 0 < removed.lo.val := by omega
    have ordered : cur.val ≤ (predecessor removed.lo).val := by
      change cur.val ≤ removed.lo.val-1
      omega
    simp [before,beforeWords,h,pos,emit_eq_push ordered,fold]
  · simp [before,beforeWords,h,fold]

private theorem at_index {whole seen rest : List WordInterval} (splitAt : whole = seen ++ rest)
    (step : rest.head? = some x) : whole[seen.length]? = some x := by
  rw [splitAt,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  cases rest with
  | nil => simp at step
  | cons => exact step

/-- A removal suffix emits exactly its specified pieces, with all writes
and allocation failures inherited from its live pushes. -/
theorem scan_eq_fold {a b : Slot} {removed : List WordInterval}
    (seen rest : List WordInterval) (s : State) (cur ending : U32)
    (right : fetch s.bytes b = some removed) (splitAt : removed = seen ++ rest) :
    scan a b rest.length seen.length s cur ending =
      fold [a,b] s (scanWords ending cur rest) := by
  induction rest generalizing seen s cur with
  | nil => exact finish_eq_fold a b s cur ending
  | cons rem rest ih =>
    have byte := NativeSet14.item right (at_index splitAt (show (rem::rest).head? = some rem from rfl))
    have advance : removed = (seen ++ [rem]) ++ rest := by
      simpa only [List.append_assoc,List.singleton_append] using splitAt
    have index : (seen ++ [rem]).length = seen.length+1 := by simp
    simp only [List.length_cons,scan,byte,Bind.bind,Option.bind_some,scanWords]
    by_cases missed : rem.hi.val < cur.val ∨ ending.val < rem.lo.val
    · rw [ite_eq_left missed,ite_eq_left missed,← index]
      exact ih (seen ++ [rem]) s cur right advance
    · rw [ite_eq_right missed,ite_eq_right missed,before_eq_fold,NativeGrow14.fold_append]
      generalize h : fold [a,b] s (beforeWords cur rem) = result
      cases result with
      | none => rfl
      | some mid =>
        simp only [Option.bind_some]
        by_cases crossed : ending.val < (nextCursor cur rem).val
        · simp only [ite_eq_left crossed,fold,finish,ite_eq_right (Nat.not_le.mpr crossed)]
        · rw [ite_eq_right crossed,ite_eq_right crossed,← index]
          have keep := NativeGrow14.fold_preserved h (show b ∈ [a,b] from by simp) right
          exact ih (seen ++ [rem]) mid (nextCursor cur rem) keep advance

/-- The outer loop reads each source from its current byte address and
starts an independent removal scan over the full second allocation. -/
theorem outer_eq_fold {a b : Slot} {source removed : List WordInterval}
    (seen rest : List WordInterval) (s : State)
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (splitAt : source = seen ++ rest) :
    outer a b removed.length rest.length seen.length s =
      fold [a,b] s (subtractWords rest removed) := by
  induction rest generalizing seen s with
  | nil => rfl
  | cons item rest ih =>
    have byte := NativeSet14.item left (at_index splitAt (show (item::rest).head? = some item from rfl))
    have advance : source = (seen ++ [item]) ++ rest := by
      simpa only [List.append_assoc,List.singleton_append] using splitAt
    have index : (seen ++ [item]).length = seen.length+1 := by simp
    have inner := scan_eq_fold (a := a) [] removed s item.lo item.hi right (List.nil_append _).symm
    simp only [List.length_cons,outer,byte,Bind.bind,Option.bind_some,subtractWords,List.flatMap_cons]
    rw [show scan a b removed.length 0 s item.lo item.hi = _ from inner,NativeGrow14.fold_append]
    generalize h : fold [a,b] s (scanWords item.hi item.lo removed) = result
    cases result with
    | none => rfl
    | some mid =>
      simp only [Option.bind_some,← index]
      have leftMid := NativeGrow14.fold_preserved h (show a ∈ [a,b] from by simp) left
      have rightMid := NativeGrow14.fold_preserved h (show b ∈ [a,b] from by simp) right
      exact ih (seen ++ [item]) mid leftMid rightMid advance

theorem subtract_agrees_fold {a b s source removed}
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot) :
    subtract a b s = fold [a,b] s (subtractWords source removed) := by
  simpa [subtract,sep,left,right,empty] using
    outer_eq_fold [] source s left right (List.nil_append _).symm

abbrev expected (source removed : List WordInterval) : List Interval :=
  RustCharsetSubtract.subtract maximum (source.map project) (removed.map project)

theorem subtractWords_length (source removed : List WordInterval) :
    (subtractWords source removed).length = (expected source removed).length := by
  simpa only [List.length_map] using congrArg List.length (subtractWords_project source removed)

theorem loaded {a b s out} (ran : subtract a b s = some out) :
    ∃ source removed, Separated a b s.slot ∧ fetch s.bytes a = some source ∧
      fetch s.bytes b = some removed ∧ fetch s.bytes s.slot = some [] := by
  unfold subtract at ran
  split at ran
  next sep =>
    obtain ⟨xs,left,afterLeft⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ys,right,afterRight⟩ := Option.bind_eq_some_iff.mp afterLeft
    obtain ⟨acc,empty,body⟩ := Option.bind_eq_some_iff.mp afterRight
    cases acc with
    | nil => exact ⟨xs,ys,sep,left,right,empty⟩
    | cons x rest => contradiction
  next => contradiction

structure Receipt (a b : Slot) (s out : State) (source removed : List WordInterval) : Prop where
  returned : fetch out.bytes out.slot = some (subtractWords source removed)
  projected : NativeDomain14.values out.bytes out.slot = some (expected source removed)
  left : fetch out.bytes a = some source
  right : fetch out.bytes b = some removed
  header : out.slot.place.header = s.slot.place.header
  regionOwner : out.slot.region.owner = s.slot.region.owner
  viewOwner : out.slot.place.owner = s.slot.place.owner
  capacity : (expected source removed).length ≤ out.slot.region.capacity
  scheduled : NativeGrow14.schedule [a,b] s.slot s.plan 0 (expected source removed).length =
    some (out.slot,out.plan)

theorem subtract_exact {a b s source removed out}
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot)
    (ran : subtract a b s = some out) : Receipt a b s out source removed := by
  rw [subtract_agrees_fold left right empty sep] at ran
  have result := NativeGrow14.fold_exact empty ran
  simp only [List.nil_append] at result
  have projection := subtractWords_project source removed
  have len := subtractWords_length source removed
  obtain ⟨header,regionOwner,viewOwner⟩ := NativeGrow14.fold_identity ran
  refine ⟨result,?_,NativeGrow14.fold_preserved ran (by simp) left,
    NativeGrow14.fold_preserved ran (by simp) right,header,regionOwner,viewOwner,?_,?_⟩
  · simp [NativeDomain14.values,result,projection]
  · simpa only [List.length_nil,Nat.zero_add,len] using NativeGrow14.fold_capacity empty ran
  · simpa only [List.length_nil,len] using NativeGrow14.fold_schedule empty ran

theorem subtract_attempt {a b s source removed}
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot)
    (ready : NativeGrow14.PlanReady [a,b] s 0 (expected source removed).length) :
    ∃ out, subtract a b s = some out ∧ Receipt a b s out source removed := by
  have len := subtractWords_length source removed
  obtain ⟨out,ran⟩ := NativeGrow14.fold_attempt (ys := subtractWords source removed) empty
    (by simpa only [List.length_nil,len] using ready)
  have actual : subtract a b s = some out := (subtract_agrees_fold left right empty sep).trans ran
  exact ⟨out,actual,subtract_exact left right empty sep actual⟩

theorem subtract_refused_input {a b s}
    (bad : ¬ Separated a b s.slot ∨ fetch s.bytes a = none ∨ fetch s.bytes b = none ∨
      fetch s.bytes s.slot ≠ some []) :
    subtract a b s = none := by
  cases ran : subtract a b s with
  | none => rfl
  | some out =>
    obtain ⟨xs,ys,sep,left,right,empty⟩ := loaded ran
    simp [sep,left,right,empty] at bad

/-- Even if earlier pushes fit, a rejected allocation in the required
schedule prevents the call from returning a heap or destination. -/
theorem subtract_refused_schedule {a b s source removed}
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (empty : fetch s.bytes s.slot = some []) (sep : Separated a b s.slot)
    (bad : NativeGrow14.schedule [a,b] s.slot s.plan 0 (expected source removed).length = none) :
    subtract a b s = none := by
  cases ran : subtract a b s with
  | none => rfl
  | some out =>
    have scheduled := (subtract_exact left right empty sep ran).scheduled
    rw [bad] at scheduled
    contradiction

theorem subtract_frame {a b s out} (ran : subtract a b s = some out) (q : Nat)
    (head : NativeGrow14.Outside s.slot.place.header 24 q)
    (data : NativeGrow14.Outside s.slot.region.data (8*s.slot.region.capacity) q)
    (plan : ∀ r ∈ s.plan, NativeGrow14.Outside r.data (8*r.capacity) q) :
    out.bytes q = s.bytes q := by
  obtain ⟨xs,ys,sep,left,right,empty⟩ := loaded ran
  rw [subtract_agrees_fold left right empty sep] at ran
  exact NativeGrow14.fold_frame ran q head data plan

private theorem fold_operand_bytes {operands s ys out operand q}
    (ran : fold operands s ys = some out) (member : operand ∈ operands)
    (inside :
      (operand.place.header ≤ q ∧ q < operand.place.header+24) ∨
      (operand.region.data ≤ q ∧ q < operand.region.data+8*operand.region.capacity)) :
    out.bytes q = s.bytes q := by
  induction ys generalizing s with
  | nil => cases ran; rfl
  | cons y ys ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨pre,post⟩ := NativeGrow14.push_apart one
    obtain ⟨_,hh,hd,dh,dd⟩ := (NativeGrow14.allApart_iff _ _).mp pre operand member
    obtain ⟨_,_,hn,_,dn⟩ := (NativeGrow14.allApart_iff _ _).mp post operand member
    rw [ih rest]
    rcases inside with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact NativeGrow14.push_frame one q
        (NativeGrow14.disjoint_outside hh lo hi) (NativeGrow14.disjoint_outside hd lo hi)
        (NativeGrow14.disjoint_outside hn lo hi)
    · exact NativeGrow14.push_frame one q
        (NativeGrow14.disjoint_outside dh lo hi) (NativeGrow14.disjoint_outside dd lo hi)
        (NativeGrow14.disjoint_outside dn lo hi)

/-- Both original source headers and their complete allocation spans
remain byte-identical, including spare capacity. -/
theorem subtract_operand_bytes {a b s out operand q}
    (ran : subtract a b s = some out) (member : operand ∈ [a,b])
    (inside :
      (operand.place.header ≤ q ∧ q < operand.place.header+24) ∨
      (operand.region.data ≤ q ∧ q < operand.region.data+8*operand.region.capacity)) :
    out.bytes q = s.bytes q := by
  obtain ⟨xs,ys,sep,left,right,empty⟩ := loaded ran
  rw [subtract_agrees_fold left right empty sep] at ran
  exact fold_operand_bytes ran member inside

theorem agrees_program {a b s source removed out} (p : CharsetAdmission12.Program)
    (ran : Receipt a b s out source removed) :
    ∃ values, NativeDomain14.values out.bytes out.slot = some values ∧
      p.subtract.val.run (source.map project) (removed.map project) = .ok values := by
  refine ⟨expected source removed,ran.projected,?_⟩
  rw [p.subtract_exact,MatchRelA3Charset.pinned_subtract_exact]

theorem agrees_binary {a b s source removed out logical d}
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (ran : Receipt a b s out source removed)
    (reference : NativeDomain14.binary .subtract s.bytes a b d = some logical) :
    NativeDomain14.values out.bytes out.slot = NativeDomain14.values logical d := by
  have leftValue : NativeDomain14.values s.bytes a = some (source.map project) := by
    simp [NativeDomain14.values,left]
  have rightValue : NativeDomain14.values s.bytes b = some (removed.map project) := by
    simp [NativeDomain14.values,right]
  rw [ran.projected,NativeDomain14.binary_result leftValue rightValue reference]
  rfl

theorem pinned_refused {rows a b s} (bad : MirSubtractAdmission14.load rows = none) :
    pinned rows a b s = none := by simp [pinned,bad]

theorem pinned_execution {rows a b s out} (ran : pinned rows a b s = some out) :
    MirCursorAdmission14.BoundTemplate rows MirSubtractAdmission14.subtract ∧
      subtract a b s = some out := by
  obtain ⟨im,_,body⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨im.bound _ (by simp [MirSubtractAdmission14.templates]),body⟩

theorem agrees_mir {rows a b s out source removed}
    (ran : pinned rows a b s = some out)
    (left : fetch s.bytes a = some source) (right : fetch s.bytes b = some removed)
    (leftCell rightCell : MirNormalization14.Vector) (l r : MirBorrow14.Ref)
    (mirLeft : MirBorrow14.read leftCell l = some source)
    (mirRight : MirBorrow14.read rightCell r = some removed) :
    MirCursorAdmission14.BoundTemplate rows MirSubtractAdmission14.subtract ∧
      ∃ receipt, MirSubtract14.body leftCell rightCell l r = some receipt ∧
        receipt.output.contents = none ∧
        NativeDomain14.values out.bytes out.slot = some (receipt.value.map project) := by
  obtain ⟨bound,body⟩ := pinned_execution ran
  obtain ⟨_,_,sep,_,_,empty⟩ := loaded body
  have bytes := (subtract_exact left right empty sep body).projected
  obtain ⟨receipt,ranMir,moved,value⟩ := MirSubtract14.body_exact leftCell rightCell l r
    source removed mirLeft mirRight
  exact ⟨bound,receipt,ranMir,moved,bytes.trans (congrArg some value.symm)⟩

end RegexRel.SourceMatch.Trust.NativeSubtract14
