module

public import RegexRel.RustMergeRuns
public import RegexRel.RustMergeSlots

@[expose] public section

/-!
# Numeric save, copy and restoration replay for successful merging

The operation trace is obtained from Stage42's comparison events and final
gap metadata. Its memory interpreter reads values only from the current input
or scratch slots. Recorded comparison values never supply a value to a write.
`none` records transferred logical ownership, not cleared physical bytes.
The source correspondence concerns nonzero-sized elements and pure callbacks
returning normally; Rust pointer semantics and unwinding remain separate.
-/

namespace RegexRel.RustMergeReplay

open RustMergeSlots

universe u v
variable {T : Type u}

inductive Op (T : Type u) where
  | compare (rightScratch : Bool) (rightIndex : Nat)
      (leftScratch : Bool) (leftIndex : Nat) (right left : T) (answer : Bool)
  | save (source count : Nat)
  | moveScratch (source destination : Nat)
  | moveInput (source destination : Nat)
  | restore (source destination count : Nat)
  deriving Repr

/-- The interpreter ignores observations and loads all transferred values
from numeric addresses in the current logical buffers. -/
def apply (b : Buffer T) : Op T → Buffer T
  | .compare _ _ _ _ _ _ _ => b
  | .save source count => b.save source count
  | .moveScratch source destination => b.moveScratch source destination
  | .moveInput source destination => b.moveInput source destination
  | .restore source destination count => b.restore source destination count

def replay (b : Buffer T) (ops : List (Op T)) : Buffer T := ops.foldl apply b

@[simp] theorem replay_nil (b : Buffer T) : replay b [] = b := rfl

@[simp] theorem replay_cons (b : Buffer T) (op : Op T) (ops : List (Op T)) :
    replay b (op :: ops) = replay (apply b op) ops := rfl

theorem replay_append (b : Buffer T) (first second : List (Op T)) :
    replay b (first ++ second) = replay (replay b first) second := by
  simp [replay, List.foldl_append]

def upEvent (mid : Nat) (event : RustMergeRuns.Event T) : List (Op T) :=
  [.compare false (mid + event.rightIndex) true event.leftIndex
      event.right event.left event.answer,
    if event.answer then .moveInput (mid + event.rightIndex) event.destinationIndex
    else .moveScratch event.leftIndex event.destinationIndex]

def downEvent (event : RustMergeRuns.Event T) : List (Op T) :=
  [.compare true event.rightIndex false event.leftIndex event.right event.left event.answer,
    if event.answer then .moveInput event.leftIndex event.destinationIndex
    else .moveScratch event.rightIndex event.destinationIndex]

/-- Directional trace of one forward scanner suffix, including its final
possibly empty scratch restoration. -/
def upOps (less : T → T → Bool) (mid li ri out : Nat) (left right : List T) : List (Op T) :=
  let q := RustMergeRuns.scan less li ri out left right
  q.events.flatMap (upEvent mid) ++
    [.restore (li + left.length - q.leftRemaining.length)
      (out + q.events.length) q.leftRemaining.length]

/-- The reversed scanner uses buffered right values as its left list and
unbuffered left values as its right list. Coordinates return to the original
input and scratch directions before replay. -/
def downOps (less : T → T → Bool) (leftLength rightLength li ri out : Nat)
    (left right : List T) : List (Op T) :=
  let q := RustMergeRuns.scan (fun a b => less b a) li ri out left right
  (q.events.map (RustMergeRuns.downEvent leftLength rightLength)).flatMap downEvent ++
    [.restore 0 q.rightRemaining.length q.leftRemaining.length]

def trace (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) : List (Op T) :=
  let q := RustMergeRuns.run less scratchLength mid entries
  match q.direction with
  | none => []
  | some .up => .save 0 q.saveCount ::
      (q.events.flatMap (upEvent mid) ++ [.restore q.gapSource q.gapDestination q.gapLength])
  | some .down => .save mid q.saveCount ::
      (q.events.flatMap downEvent ++ [.restore q.gapSource q.gapDestination q.gapLength])

def execute (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) : Buffer T :=
  replay (Buffer.ofList entries scratchLength) (trace less scratchLength mid entries)

def run (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) : List T :=
  (execute less scratchLength mid entries).input.filterMap id

def OwnedRange (slots : List (Option T)) (start count : Nat) : Prop :=
  start + count ≤ slots.length ∧
    ∃ values : List T, values.length = count ∧ (slots.drop start).take count = values.map some

def HoleRange (slots : List (Option T)) (start count : Nat) : Prop :=
  start + count ≤ slots.length ∧ (slots.drop start).take count = List.replicate count none

def read (b : Buffer T) (scratch : Bool) (index : Nat) : Option T :=
  if scratch then b.scratch[index]?.join else b.input[index]?.join

def Valid (less : T → T → Bool) (b : Buffer T) : Op T → Prop
  | .compare rs ri ls li right left answer =>
      read b rs ri = some right ∧ read b ls li = some left ∧ answer = less right left
  | .save source count => OwnedRange b.input source count ∧ HoleRange b.scratch 0 count
  | .moveScratch source destination =>
      (∃ value, b.scratch[source]? = some (some value)) ∧ b.input[destination]? = some none
  | .moveInput source destination =>
      (∃ value, b.input[source]? = some (some value)) ∧ b.input[destination]? = some none
  | .restore source destination count =>
      OwnedRange b.scratch source count ∧ HoleRange b.input destination count

def ValidTrace (less : T → T → Bool) (b : Buffer T) : List (Op T) → Prop
  | [] => True
  | op :: ops => Valid less b op ∧ ValidTrace less (apply b op) ops

@[simp] theorem validTrace_nil (less : T → T → Bool) (b : Buffer T) : ValidTrace less b [] := trivial

@[simp] theorem validTrace_cons (less : T → T → Bool) (b : Buffer T)
    (op : Op T) (ops : List (Op T)) :
    ValidTrace less b (op :: ops) ↔ Valid less b op ∧ ValidTrace less (apply b op) ops := Iff.rfl

theorem validTrace_append (less : T → T → Bool) (b : Buffer T) (first second : List (Op T)) :
    ValidTrace less b (first ++ second) ↔
      ValidTrace less b first ∧ ValidTrace less (replay b first) second := by
  induction first generalizing b with
  | nil => simp [ValidTrace]
  | cons op ops ih => simp [ValidTrace, ih, and_assoc]

theorem upOps_nil_left (less : T → T → Bool) (mid li ri out : Nat) (right : List T) :
    upOps less mid li ri out [] right = [.restore li out 0] := by
  simp [upOps, RustMergeRuns.scan]

theorem upOps_nil_right (less : T → T → Bool) (mid li ri out : Nat) (left : List T) :
    upOps less mid li ri out left [] = [.restore li out left.length] := by
  cases left <;> simp [upOps, RustMergeRuns.scan]

theorem upOps_cons (less : T → T → Bool) (mid li ri out : Nat)
    (a b : T) (left right : List T) :
    upOps less mid li ri out (a :: left) (b :: right) =
      .compare false (mid + ri) true li b a (less b a) ::
        if less b a then
          .moveInput (mid + ri) out :: upOps less mid li (ri + 1) (out + 1) (a :: left) right
        else
          .moveScratch li out :: upOps less mid (li + 1) ri (out + 1) left (b :: right) := by
  cases h : less b a <;>
    simp [upOps, RustMergeRuns.scan, upEvent, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem downOps_nil_left (less : T → T → Bool) (leftLength rightLength li ri out : Nat)
    (right : List T) :
    downOps less leftLength rightLength li ri out [] right = [.restore 0 right.length 0] := by
  simp [downOps, RustMergeRuns.scan]

theorem downOps_nil_right (less : T → T → Bool) (leftLength rightLength li ri out : Nat)
    (left : List T) :
    downOps less leftLength rightLength li ri out left [] = [.restore 0 0 left.length] := by
  cases left <;> simp [downOps, RustMergeRuns.scan]

theorem downOps_cons (less : T → T → Bool) (leftLength rightLength li ri out : Nat)
    (a b : T) (left right : List T) :
    downOps less leftLength rightLength li ri out (a :: left) (b :: right) =
      .compare true (rightLength - 1 - li) false (leftLength - 1 - ri) a b (less a b) ::
        if less a b then
          .moveInput (leftLength - 1 - ri) (leftLength + rightLength - 1 - out) ::
            downOps less leftLength rightLength li (ri + 1) (out + 1) (a :: left) right
        else
          .moveScratch (rightLength - 1 - li) (leftLength + rightLength - 1 - out) ::
            downOps less leftLength rightLength (li + 1) ri (out + 1) left (b :: right) := by
  cases h : less a b <;>
    simp [downOps, RustMergeRuns.scan, downEvent, RustMergeRuns.downEvent, h]

theorem ownedRange_append (front : List (Option T)) (values : List T)
    (tail : List (Option T)) :
    OwnedRange (front ++ values.map some ++ tail) front.length values.length := by
  constructor
  · simp only [List.length_append, List.length_map]
    omega
  · exact ⟨values, rfl, by simp⟩

theorem holeRange_append (front : List (Option T)) (count : Nat)
    (tail : List (Option T)) :
    HoleRange (front ++ List.replicate count none ++ tail) front.length count := by
  constructor
  · simp only [List.length_append, List.length_replicate]
    omega
  · simp

theorem holeRange_replicate (capacity start count : Nat) (h : start + count ≤ capacity) :
    HoleRange (List.replicate capacity (none : Option T)) start count := by
  constructor
  · simpa using h
  · simp [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega : count ≤ capacity - start)]

theorem valid_save_up (less : T → T → Bool) (left right : List T) (capacity : Nat)
    (h : left.length ≤ capacity) :
    Valid less (Buffer.ofList (left ++ right) capacity) (.save 0 left.length) := by
  constructor
  · simpa [Buffer.ofList] using ownedRange_append ([] : List (Option T)) left (right.map some)
  · exact holeRange_replicate capacity 0 left.length (by simpa using h)

theorem valid_save_down (less : T → T → Bool) (left right : List T) (capacity : Nat)
    (h : right.length ≤ capacity) :
    Valid less (Buffer.ofList (left ++ right) capacity) (.save left.length right.length) := by
  constructor
  · simpa [Buffer.ofList] using ownedRange_append (left.map some) right ([] : List (Option T))
  · exact holeRange_replicate capacity 0 right.length (by simpa using h)

theorem valid_restore_up (less : T → T → Bool) (s : UpState T) :
    Valid less s.buffer (.restore s.consumed s.before.length s.left.length) := by
  constructor
  · simpa [UpState.buffer] using
      ownedRange_append (List.replicate s.consumed none) s.left (List.replicate s.extra none)
  · simpa [UpState.buffer] using holeRange_append (s.before.map some) s.left.length (s.right.map some)

theorem valid_restore_down (less : T → T → Bool) (s : DownState T) :
    Valid less s.buffer (.restore 0 s.left.length s.right.length) := by
  constructor
  · simpa [DownState.buffer] using
      ownedRange_append ([] : List (Option T)) s.right (List.replicate (s.consumed + s.extra) none)
  · simpa [DownState.buffer] using holeRange_append (s.left.map some) s.right.length (s.after.map some)

theorem replay_upOps (less : T → T → Bool) (mid : Nat) (before : List T)
    (li ri extra : Nat) (left right : List T)
    (hmid : mid = li + left.length) (hout : before.length = li + ri) :
    replay (UpState.mk before li left right extra).buffer
      (upOps less mid li ri before.length left right) =
        Buffer.ofList (before ++ RustStableMerge.forward less left right)
          (li + left.length + extra) := by
  induction left generalizing right before li ri with
  | nil =>
      rw [upOps_nil_left]
      simpa [apply, UpState.write, UpState.values, UpState.scratchCapacity] using
        UpState.restore_buffer (UpState.mk before li [] right extra)
  | cons a left ihLeft =>
      induction right generalizing before li ri with
      | nil =>
          rw [upOps_nil_right]
          simpa [apply, UpState.write, UpState.values, UpState.scratchCapacity] using
            UpState.restore_buffer (UpState.mk before li (a :: left) [] extra)
      | cons b right ihRight =>
          rw [upOps_cons]
          cases h : less b a
          · simp only [Bool.false_eq_true, ite_false, replay_cons, apply]
            have step := UpState.takeLeft_buffer (UpState.mk before li (a :: left) (b :: right) extra)
              a left rfl
            change (UpState.mk before li (a :: left) (b :: right) extra).buffer.moveScratch li before.length = _ at step
            rw [step]
            have hm : mid = (li + 1) + left.length := by simp only [List.length_cons] at hmid; omega
            have ho : (before ++ [a]).length = (li + 1) + ri := by simp only [List.length_append, List.length_singleton]; omega
            have next := ihLeft (before := before ++ [a]) (li := li + 1) (ri := ri)
              (right := b :: right) hm ho
            simpa [UpState.takeLeft, RustStableMerge.forward_cons, h, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next
          · simp only [ite_true, replay_cons, apply]
            have hs : mid + ri = before.length + (a :: left).length := by omega
            rw [hs]
            have step := UpState.takeRight_buffer (UpState.mk before li (a :: left) (b :: right) extra)
              b right rfl (by simp)
            change (UpState.mk before li (a :: left) (b :: right) extra).buffer.moveInput
              (before.length + (a :: left).length) before.length = _ at step
            rw [step]
            have ho : (before ++ [b]).length = li + (ri + 1) := by simp only [List.length_append, List.length_singleton]; omega
            have next := ihRight (before := before ++ [b]) (li := li) (ri := ri + 1) hmid ho
            simpa [UpState.takeRight, RustStableMerge.forward_cons, h, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next

theorem replay_downOps (less : T → T → Bool) (leftLength rightLength : Nat)
    (after : List T) (li ri extra : Nat) (left right : List T)
    (hleft : leftLength = ri + right.length) (hright : rightLength = li + left.length)
    (hout : after.length = li + ri) :
    replay (DownState.mk right.reverse left.reverse after li extra).buffer
      (downOps less leftLength rightLength li ri after.length left right) =
        Buffer.ofList ((RustStableMerge.forward (fun a b => less b a) left right).reverse ++ after)
          (left.length + li + extra) := by
  induction left generalizing right after li ri with
  | nil =>
      rw [downOps_nil_left]
      simpa [apply, DownState.values, DownState.scratchCapacity] using
        DownState.restore_buffer (DownState.mk right.reverse [] after li extra)
  | cons a left ihLeft =>
      induction right generalizing after li ri with
      | nil =>
          rw [downOps_nil_right]
          simpa [apply, DownState.values, DownState.scratchCapacity] using
            DownState.restore_buffer (DownState.mk [] (a :: left).reverse after li extra)
      | cons b right ihRight =>
          rw [downOps_cons]
          have hd : leftLength + rightLength - 1 - after.length = right.length + left.length + 1 := by
            simp only [List.length_cons] at hleft hright
            omega
          have hw : right.length + 1 + (left.length + 1) - 1 = right.length + left.length + 1 := by omega
          cases h : less a b
          · simp only [Bool.false_eq_true, ite_false, replay_cons, apply]
            have hs : rightLength - 1 - li = left.length := by simp only [List.length_cons] at hright; omega
            rw [hs, hd]
            have step := DownState.takeRight_buffer
              (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
              a left.reverse (by simp)
            have step' :
                (DownState.mk (b :: right).reverse (a :: left).reverse after li extra).buffer.moveScratch
                  left.length (right.length + left.length + 1) =
                (DownState.mk (b :: right).reverse left.reverse (a :: after) (li + 1) extra).buffer := by
              simpa only [DownState.rightRead, DownState.write, DownState.takeRight, List.length_reverse, List.length_cons, Nat.add_sub_cancel, hw] using step
            rw [step']
            have hr : rightLength = (li + 1) + left.length := by simp only [List.length_cons] at hright; omega
            have ho : (a :: after).length = (li + 1) + ri := by simp only [List.length_cons]; omega
            have next := ihLeft (after := a :: after) (li := li + 1) (ri := ri)
              (right := b :: right) hleft hr ho
            simpa [RustStableMerge.forward_cons, h, List.reverse_cons, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next
          · simp only [ite_true, replay_cons, apply]
            have hs : leftLength - 1 - ri = right.length := by simp only [List.length_cons] at hleft; omega
            rw [hs, hd]
            have step := DownState.takeLeft_buffer
              (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
              b right.reverse (by simp) (by simp)
            have step' :
                (DownState.mk (b :: right).reverse (a :: left).reverse after li extra).buffer.moveInput
                  right.length (right.length + left.length + 1) =
                (DownState.mk right.reverse (a :: left).reverse (b :: after) li extra).buffer := by
              simpa only [DownState.leftRead, DownState.write, DownState.takeLeft, List.length_reverse, List.length_cons, Nat.add_sub_cancel, hw] using step
            rw [step']
            have hl : leftLength = (ri + 1) + right.length := by simp only [List.length_cons] at hleft; omega
            have ho : (b :: after).length = li + (ri + 1) := by simp only [List.length_cons]; omega
            have next := ihRight (after := b :: after) (li := li) (ri := ri + 1) hl hright ho
            simpa [RustStableMerge.forward_cons, h, List.reverse_cons, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next

theorem valid_compare_up (less : T → T → Bool) (s : UpState T) (a b : T)
    (left right : List T) (hl : s.left = a :: left) (hr : s.right = b :: right) :
    Valid less s.buffer (.compare false s.rightRead true s.leftRead b a (less b a)) := by
  simp [Valid, read, UpState.slots_left s a left hl, UpState.slots_right s b right hr]

theorem valid_moveScratch_up (less : T → T → Bool) (s : UpState T) (a : T)
    (left : List T) (hl : s.left = a :: left) :
    Valid less s.buffer (.moveScratch s.leftRead s.write) := by
  exact ⟨⟨a, UpState.slots_left s a left hl⟩, UpState.slots_write s (by simp [hl])⟩

theorem valid_moveInput_up (less : T → T → Bool) (s : UpState T) (b : T)
    (right : List T) (hr : s.right = b :: right) (hl : s.left ≠ []) :
    Valid less s.buffer (.moveInput s.rightRead s.write) := by
  exact ⟨⟨b, UpState.slots_right s b right hr⟩, UpState.slots_write s hl⟩

theorem valid_compare_down (less : T → T → Bool) (s : DownState T) (a b : T)
    (left right : List T) (hl : s.left = left ++ [a]) (hr : s.right = right ++ [b]) :
    Valid less s.buffer (.compare true s.rightRead false s.leftRead b a (less b a)) := by
  simp [Valid, read, DownState.slots_left s a left hl, DownState.slots_right s b right hr]

theorem valid_moveScratch_down (less : T → T → Bool) (s : DownState T) (b : T)
    (right : List T) (hr : s.right = right ++ [b]) :
    Valid less s.buffer (.moveScratch s.rightRead s.write) := by
  exact ⟨⟨b, DownState.slots_right s b right hr⟩, DownState.slots_write s (by simp [hr])⟩

theorem valid_moveInput_down (less : T → T → Bool) (s : DownState T) (a : T)
    (left : List T) (hl : s.left = left ++ [a]) (hr : s.right ≠ []) :
    Valid less s.buffer (.moveInput s.leftRead s.write) := by
  exact ⟨⟨a, DownState.slots_left s a left hl⟩, DownState.slots_write s hr⟩

theorem valid_upOps (less : T → T → Bool) (mid : Nat) (before : List T)
    (li ri extra : Nat) (left right : List T)
    (hmid : mid = li + left.length) (hout : before.length = li + ri) :
    ValidTrace less (UpState.mk before li left right extra).buffer
      (upOps less mid li ri before.length left right) := by
  induction left generalizing right before li ri with
  | nil =>
      rw [upOps_nil_left]
      exact ⟨valid_restore_up less (UpState.mk before li [] right extra), trivial⟩
  | cons a left ihLeft =>
      induction right generalizing before li ri with
      | nil =>
          rw [upOps_nil_right]
          exact ⟨valid_restore_up less (UpState.mk before li (a :: left) [] extra), trivial⟩
      | cons b right ihRight =>
          have hs : mid + ri = before.length + (a :: left).length := by omega
          have vc := valid_compare_up less (UpState.mk before li (a :: left) (b :: right) extra)
            a b left right rfl rfl
          have vc' : Valid less (UpState.mk before li (a :: left) (b :: right) extra).buffer
              (.compare false (mid + ri) true li b a (less b a)) := by
            simpa only [UpState.rightRead, UpState.leftRead, hs] using vc
          rw [upOps_cons]
          refine ⟨vc', ?_⟩
          cases h : less b a
          · simp only [Bool.false_eq_true, ite_false, ValidTrace, apply]
            refine ⟨valid_moveScratch_up less
              (UpState.mk before li (a :: left) (b :: right) extra) a left rfl, ?_⟩
            have step := UpState.takeLeft_buffer (UpState.mk before li (a :: left) (b :: right) extra)
              a left rfl
            change (UpState.mk before li (a :: left) (b :: right) extra).buffer.moveScratch li before.length = _ at step
            rw [step]
            have hm : mid = (li + 1) + left.length := by simp only [List.length_cons] at hmid; omega
            have ho : (before ++ [a]).length = (li + 1) + ri := by simp only [List.length_append, List.length_singleton]; omega
            have next := ihLeft (before := before ++ [a]) (li := li + 1) (ri := ri)
              (right := b :: right) hm ho
            simpa [UpState.takeLeft, Nat.add_assoc] using next
          · simp only [ite_true, ValidTrace, apply]
            rw [hs]
            refine ⟨valid_moveInput_up less
              (UpState.mk before li (a :: left) (b :: right) extra) b right rfl (by simp), ?_⟩
            have step := UpState.takeRight_buffer (UpState.mk before li (a :: left) (b :: right) extra)
              b right rfl (by simp)
            change (UpState.mk before li (a :: left) (b :: right) extra).buffer.moveInput
              (before.length + (a :: left).length) before.length = _ at step
            rw [step]
            have ho : (before ++ [b]).length = li + (ri + 1) := by simp only [List.length_append, List.length_singleton]; omega
            have next := ihRight (before := before ++ [b]) (li := li) (ri := ri + 1) hmid ho
            simpa [UpState.takeRight, Nat.add_assoc] using next

theorem valid_downOps (less : T → T → Bool) (leftLength rightLength : Nat)
    (after : List T) (li ri extra : Nat) (left right : List T)
    (hleft : leftLength = ri + right.length) (hright : rightLength = li + left.length)
    (hout : after.length = li + ri) :
    ValidTrace less (DownState.mk right.reverse left.reverse after li extra).buffer
      (downOps less leftLength rightLength li ri after.length left right) := by
  induction left generalizing right after li ri with
  | nil =>
      rw [downOps_nil_left]
      simpa using And.intro (valid_restore_down less (DownState.mk right.reverse [] after li extra)) trivial
  | cons a left ihLeft =>
      induction right generalizing after li ri with
      | nil =>
          rw [downOps_nil_right]
          simpa using And.intro (valid_restore_down less (DownState.mk [] (a :: left).reverse after li extra)) trivial
      | cons b right ihRight =>
          have hsR : rightLength - 1 - li = left.length := by simp only [List.length_cons] at hright; omega
          have hsL : leftLength - 1 - ri = right.length := by simp only [List.length_cons] at hleft; omega
          have hd : leftLength + rightLength - 1 - after.length = right.length + left.length + 1 := by
            simp only [List.length_cons] at hleft hright
            omega
          have hw : right.length + 1 + (left.length + 1) - 1 = right.length + left.length + 1 := by omega
          have vc := valid_compare_down less
            (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
            b a right.reverse left.reverse (by simp) (by simp)
          have vc' : Valid less (DownState.mk (b :: right).reverse (a :: left).reverse after li extra).buffer
              (.compare true (rightLength - 1 - li) false (leftLength - 1 - ri) a b (less a b)) := by
            simpa only [DownState.rightRead, DownState.leftRead, List.length_reverse,
              List.length_cons, Nat.add_sub_cancel, hsR, hsL] using vc
          rw [downOps_cons]
          refine ⟨vc', ?_⟩
          cases h : less a b
          · simp only [Bool.false_eq_true, ite_false, ValidTrace, apply]
            rw [hsR, hd]
            constructor
            · simpa only [DownState.rightRead, DownState.write, List.length_reverse,
                List.length_cons, Nat.add_sub_cancel, hw] using valid_moveScratch_down less
                  (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
                  a left.reverse (by simp)
            · have step := DownState.takeRight_buffer
                (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
                a left.reverse (by simp)
              have step' :
                  (DownState.mk (b :: right).reverse (a :: left).reverse after li extra).buffer.moveScratch
                    left.length (right.length + left.length + 1) =
                  (DownState.mk (b :: right).reverse left.reverse (a :: after) (li + 1) extra).buffer := by
                simpa only [DownState.rightRead, DownState.write, DownState.takeRight,
                  List.length_reverse, List.length_cons, Nat.add_sub_cancel, hw] using step
              rw [step']
              have hr : rightLength = (li + 1) + left.length := by simp only [List.length_cons] at hright; omega
              have ho : (a :: after).length = (li + 1) + ri := by simp only [List.length_cons]; omega
              exact ihLeft (after := a :: after) (li := li + 1) (ri := ri)
                (right := b :: right) hleft hr ho
          · simp only [ite_true, ValidTrace, apply]
            rw [hsL, hd]
            constructor
            · simpa only [DownState.leftRead, DownState.write, List.length_reverse,
                List.length_cons, Nat.add_sub_cancel, hw] using valid_moveInput_down less
                  (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
                  b right.reverse (by simp) (by simp)
            · have step := DownState.takeLeft_buffer
                (DownState.mk (b :: right).reverse (a :: left).reverse after li extra)
                b right.reverse (by simp) (by simp)
              have step' :
                  (DownState.mk (b :: right).reverse (a :: left).reverse after li extra).buffer.moveInput
                    right.length (right.length + left.length + 1) =
                  (DownState.mk right.reverse (a :: left).reverse (b :: after) li extra).buffer := by
                simpa only [DownState.leftRead, DownState.write, DownState.takeLeft,
                  List.length_reverse, List.length_cons, Nat.add_sub_cancel, hw] using step
              rw [step']
              have hl : leftLength = (ri + 1) + right.length := by simp only [List.length_cons] at hleft; omega
              have ho : (b :: after).length = li + (ri + 1) := by simp only [List.length_cons]; omega
              exact ihRight (after := b :: after) (li := li) (ri := ri + 1) hl hright ho

theorem trace_refused (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (h : mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)) :
    trace less scratchLength mid entries = [] := by
  unfold trace
  rw [RustMergeRuns.run_refused less scratchLength mid entries h]
  rfl

theorem trace_up (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    (hshort : mid ≤ entries.length - mid) :
    trace less scratchLength mid entries =
      .save 0 (entries.take mid).length ::
        upOps less mid 0 0 0 (entries.take mid) (entries.drop mid) := by
  unfold trace
  rw [RustMergeRuns.run_up less scratchLength mid entries hpos hbound hspace hshort]
  simp [RustMergeRuns.executeUp, upOps]

theorem trace_down (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    (hshort : entries.length - mid < mid) :
    trace less scratchLength mid entries =
      .save mid (entries.drop mid).length ::
        downOps less (entries.take mid).length (entries.drop mid).length 0 0 0
          (entries.drop mid).reverse (entries.take mid).reverse := by
  unfold trace
  rw [RustMergeRuns.run_down less scratchLength mid entries hpos hbound hspace hshort]
  rfl

/-- Numeric transfers reconstruct the Stage42 result and relinquish scratch. -/
theorem execute_eq (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    execute less scratchLength mid entries =
      Buffer.ofList (RustMergeRuns.run less scratchLength mid entries).output scratchLength := by
  unfold execute
  by_cases hguard : mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)
  · rw [trace_refused less scratchLength mid entries hguard, replay_nil,
      RustMergeRuns.run_refused less scratchLength mid entries hguard]
    rfl
  · have hpos : 0 < mid := by omega
    have hbound : mid < entries.length := by omega
    have hspace : min mid (entries.length - mid) ≤ scratchLength := by omega
    have hlen : (entries.take mid).length = mid := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hbound)]
    by_cases hshort : mid ≤ entries.length - mid
    · have hs : (entries.take mid).length ≤ scratchLength := by
        rw [Nat.min_eq_left hshort] at hspace
        omega
      rw [trace_up less scratchLength mid entries hpos hbound hspace hshort, replay_cons, apply]
      have hsave : (Buffer.ofList entries scratchLength).save 0 (entries.take mid).length =
          (UpState.mk [] 0 (entries.take mid) (entries.drop mid)
            (scratchLength - (entries.take mid).length)).buffer := by
        simpa only [List.take_append_drop] using
          UpState.save_initial_capacity (entries.take mid) (entries.drop mid) scratchLength hs
      rw [hsave]
      have core := replay_upOps less mid [] 0 0 (scratchLength - (entries.take mid).length)
        (entries.take mid) (entries.drop mid) (by simpa using hlen.symm) (by simp)
      have hc : (entries.take mid).length + (scratchLength - (entries.take mid).length) = scratchLength := by omega
      simp only [List.length_nil] at core
      rw [core, RustMergeRuns.run_up less scratchLength mid entries hpos hbound hspace hshort,
        RustMergeRuns.executeUp_output]
      simp only [List.nil_append, Nat.zero_add, hc]
    · have hd : entries.length - mid < mid := by omega
      have hs : (entries.drop mid).length ≤ scratchLength := by
        rw [Nat.min_eq_right (Nat.le_of_lt hd)] at hspace
        simpa using hspace
      rw [trace_down less scratchLength mid entries hpos hbound hspace hd, replay_cons, apply]
      have hsave : (Buffer.ofList entries scratchLength).save mid (entries.drop mid).length =
          (DownState.mk (entries.take mid) (entries.drop mid) [] 0
            (scratchLength - (entries.drop mid).length)).buffer := by
        simpa only [List.take_append_drop, hlen] using
          DownState.save_initial_capacity (entries.take mid) (entries.drop mid) scratchLength hs
      rw [hsave]
      have core := replay_downOps less (entries.take mid).length (entries.drop mid).length
        [] 0 0 (scratchLength - (entries.drop mid).length)
        (entries.drop mid).reverse (entries.take mid).reverse (by simp) (by simp) (by simp)
      simp only [List.reverse_reverse, List.length_nil] at core
      have hc : (entries.drop mid).length + (scratchLength - (entries.drop mid).length) = scratchLength := by omega
      rw [core, RustMergeRuns.run_down less scratchLength mid entries hpos hbound hspace hd,
        RustMergeRuns.executeDown_output]
      simp only [RustStableMerge.backward, List.length_reverse, List.append_nil, Nat.add_zero, hc]

theorem run_eq (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    run less scratchLength mid entries = (RustMergeRuns.run less scratchLength mid entries).output := by
  simp [run, execute_eq, Buffer.ofList]

@[simp] theorem execute_input (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (execute less scratchLength mid entries).input =
      (RustMergeRuns.run less scratchLength mid entries).output.map some := by
  rw [execute_eq]
  rfl

@[simp] theorem execute_scratch (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (execute less scratchLength mid entries).scratch = List.replicate scratchLength none := by
  rw [execute_eq]
  rfl

/-- Every generated observation and transfer is valid at the buffer reached
by its preceding operations, without any ordering assumption on the inputs. -/
theorem trace_valid (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    ValidTrace less (Buffer.ofList entries scratchLength) (trace less scratchLength mid entries) := by
  by_cases hguard : mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)
  · rw [trace_refused less scratchLength mid entries hguard]
    trivial
  · have hpos : 0 < mid := by omega
    have hbound : mid < entries.length := by omega
    have hspace : min mid (entries.length - mid) ≤ scratchLength := by omega
    have hlen : (entries.take mid).length = mid := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hbound)]
    by_cases hshort : mid ≤ entries.length - mid
    · have hs : (entries.take mid).length ≤ scratchLength := by
        rw [Nat.min_eq_left hshort] at hspace
        omega
      rw [trace_up less scratchLength mid entries hpos hbound hspace hshort]
      constructor
      · simpa only [List.take_append_drop] using
          valid_save_up less (entries.take mid) (entries.drop mid) scratchLength hs
      · change ValidTrace less ((Buffer.ofList entries scratchLength).save 0 (entries.take mid).length) _
        have hsave : (Buffer.ofList entries scratchLength).save 0 (entries.take mid).length =
            (UpState.mk [] 0 (entries.take mid) (entries.drop mid)
              (scratchLength - (entries.take mid).length)).buffer := by
          simpa only [List.take_append_drop] using
            UpState.save_initial_capacity (entries.take mid) (entries.drop mid) scratchLength hs
        rw [hsave]
        exact valid_upOps less mid [] 0 0 (scratchLength - (entries.take mid).length)
          (entries.take mid) (entries.drop mid) (by simpa using hlen.symm) (by simp)
    · have hd : entries.length - mid < mid := by omega
      have hs : (entries.drop mid).length ≤ scratchLength := by
        rw [Nat.min_eq_right (Nat.le_of_lt hd)] at hspace
        simpa using hspace
      rw [trace_down less scratchLength mid entries hpos hbound hspace hd]
      constructor
      · simpa only [List.take_append_drop, hlen] using
          valid_save_down less (entries.take mid) (entries.drop mid) scratchLength hs
      · change ValidTrace less ((Buffer.ofList entries scratchLength).save mid (entries.drop mid).length) _
        have hsave : (Buffer.ofList entries scratchLength).save mid (entries.drop mid).length =
            (DownState.mk (entries.take mid) (entries.drop mid) [] 0
              (scratchLength - (entries.drop mid).length)).buffer := by
          simpa only [List.take_append_drop, hlen] using
            DownState.save_initial_capacity (entries.take mid) (entries.drop mid) scratchLength hs
        rw [hsave]
        simpa only [List.reverse_reverse, List.length_nil] using
          valid_downOps less (entries.take mid).length (entries.drop mid).length
            [] 0 0 (scratchLength - (entries.drop mid).length)
            (entries.drop mid).reverse (entries.take mid).reverse (by simp) (by simp) (by simp)

theorem valid_apply_lengths (less : T → T → Bool) (b : Buffer T) (op : Op T)
    (h : Valid less b op) :
    (apply b op).input.length = b.input.length ∧
      (apply b op).scratch.length = b.scratch.length := by
  cases op with
  | compare => exact ⟨rfl, rfl⟩
  | save source count =>
      exact ⟨Buffer.save_input_length b source count h.1.1,
        Buffer.save_scratch_length b source count h.1.1 (by simpa using h.2.1)⟩
  | moveScratch source destination => simp [apply]
  | moveInput source destination => simp [apply]
  | restore source destination count =>
      exact ⟨Buffer.restore_input_length b source destination count h.2.1 h.1.1,
        Buffer.restore_scratch_length b source destination count h.1.1⟩

theorem valid_apply_owned_perm (less : T → T → Bool) (b : Buffer T) (op : Op T)
    (h : Valid less b op) : (apply b op).owned.Perm b.owned := by
  cases op with
  | compare => exact List.Perm.refl _
  | save source count =>
      obtain ⟨hsource, values, hlength, hsegment⟩ := h.1
      exact Buffer.save_owned_perm b source count values hsource hlength hsegment
        (by simpa using h.2.1) (by simpa using h.2.2)
  | moveScratch source destination =>
      obtain ⟨value, hsource⟩ := h.1
      exact Buffer.moveScratch_owned_perm b source destination value hsource h.2
  | moveInput source destination =>
      obtain ⟨value, hsource⟩ := h.1
      exact Buffer.moveInput_owned_perm b source destination value hsource h.2
  | restore source destination count =>
      obtain ⟨hsource, values, hlength, hsegment⟩ := h.1
      exact Buffer.restore_owned_perm b source destination count values hsource hlength hsegment h.2.1 h.2.2

theorem validTrace_take (less : T → T → Bool) (b : Buffer T) (ops : List (Op T))
    (h : ValidTrace less b ops) (count : Nat) : ValidTrace less b (ops.take count) := by
  have hall := (validTrace_append less b (ops.take count) (ops.drop count)).mp
    (by simpa only [List.take_append_drop] using h)
  exact hall.1

theorem validTrace_replay_lengths (less : T → T → Bool) (b : Buffer T) (ops : List (Op T))
    (h : ValidTrace less b ops) :
    (replay b ops).input.length = b.input.length ∧
      (replay b ops).scratch.length = b.scratch.length := by
  induction ops generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
      have step := valid_apply_lengths less b op h.1
      have tail := ih (apply b op) h.2
      exact ⟨tail.1.trans step.1, tail.2.trans step.2⟩

theorem validTrace_replay_owned_perm (less : T → T → Bool) (b : Buffer T) (ops : List (Op T))
    (h : ValidTrace less b ops) : (replay b ops).owned.Perm b.owned := by
  induction ops generalizing b with
  | nil => exact List.Perm.refl _
  | cons op ops ih =>
      exact (ih (apply b op) h.2).trans (valid_apply_owned_perm less b op h.1)

/-- Every prefix preserves each buffer's capacity and every original owned
occurrence. This includes prefixes ending immediately after save or a copy. -/
theorem prefix_invariant (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (count : Nat) :
    let b := replay (Buffer.ofList entries scratchLength) ((trace less scratchLength mid entries).take count)
    b.input.length = entries.length ∧ b.scratch.length = scratchLength ∧ b.owned.Perm entries := by
  have hv := validTrace_take less (Buffer.ofList entries scratchLength)
    (trace less scratchLength mid entries) (trace_valid less scratchLength mid entries) count
  have hl := validTrace_replay_lengths less (Buffer.ofList entries scratchLength) _ hv
  have hp := validTrace_replay_owned_perm less (Buffer.ofList entries scratchLength) _ hv
  exact ⟨by simpa using hl.1, by simpa using hl.2, by simpa using hp⟩

/-- The next operation at any concrete trace decomposition sees initialized
sources, logical holes at its destinations, and the recorded callback result. -/
theorem operation_valid (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (before after : List (Op T)) (op : Op T)
    (htrace : trace less scratchLength mid entries = before ++ op :: after) :
    Valid less (replay (Buffer.ofList entries scratchLength) before) op := by
  have h := trace_valid less scratchLength mid entries
  rw [htrace] at h
  exact ((validTrace_append less (Buffer.ofList entries scratchLength) before (op :: after)).mp h).2.1

end RegexRel.RustMergeReplay
