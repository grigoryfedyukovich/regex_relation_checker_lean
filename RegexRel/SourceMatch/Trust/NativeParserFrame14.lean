module

public import RegexRel.SourceMatch.Trust.NativeFrame14

/-! Place the recursive parser's MIR locals in the bounded slot model.
The widths are the largest declared local plus one, including the return
slot. The concrete checks against the relocated MIR are in
`NativeParserFramePinned14`. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserFrame14

open NativeFrame14 (Region Stack Cell view setCell splice localCells fetch init collect enter
  argumentCells separate_excludes address_contains locate_of_within)
open MirFrame14 (Operand put)

def altSlots : Nat := 53
def concatSlots : Nat := 36
def repeatSlots : Nat := 89
def atomSlots : Nat := 94
def classSlots : Nat := 100

def RegionEnd (r : Region) : Nat := r.base + r.slots

def nextFrame (r : Region) (slots : Nat) : Region := ⟨RegionEnd r, slots⟩

def repeatFrame (base : Nat) : Region := ⟨base, repeatSlots⟩
def atomFrame (base : Nat) : Region := nextFrame (repeatFrame base) atomSlots
def classFrame (base : Nat) : Region := nextFrame (atomFrame base) classSlots

def classRoom (base capacity : Nat) : Prop :=
  RegionEnd (classFrame base) ≤ capacity

theorem repeat_fits {base capacity : Nat} (room : classRoom base capacity) :
    (repeatFrame base).within capacity := by
  change base + 89 ≤ capacity
  change base + 89 + 94 + 100 ≤ capacity at room
  omega

theorem atom_fits {base capacity : Nat} (room : classRoom base capacity) :
    (atomFrame base).within capacity := by
  change base + 89 + 94 ≤ capacity
  change base + 89 + 94 + 100 ≤ capacity at room
  omega

theorem class_fits {base capacity : Nat} (room : classRoom base capacity) :
    (classFrame base).within capacity :=
  room

theorem repeat_atom_separate (base : Nat) : (repeatFrame base).separate (atomFrame base) :=
  Or.inl (Nat.le_refl _)

theorem atom_class_separate (base : Nat) : (atomFrame base).separate (classFrame base) :=
  Or.inl (Nat.le_refl _)

theorem repeat_class_separate (base : Nat) : (repeatFrame base).separate (classFrame base) := by
  left
  change base + 89 ≤ base + 89 + 94
  omega

/-- Each open parenthesized group retains its outer alt, concat, repeat and
atom activations while making a new call to parse_alt. The root base is the
base of the first parse_alt, so callers below it are already accounted for. -/
def groupedSlots : Nat := altSlots + concatSlots + repeatSlots + atomSlots

def altBase (root depth : Nat) : Nat := root + depth * groupedSlots

def repeatBase (root depth : Nat) : Nat := altBase root depth + altSlots + concatSlots

theorem next_group (root depth : Nat) :
    altBase root (depth+1) = RegionEnd (atomFrame (repeatBase root depth)) := by
  simp [altBase,repeatBase,groupedSlots,RegionEnd,atomFrame,nextFrame,repeatFrame,
    altSlots,concatSlots,repeatSlots,atomSlots]
  omega

theorem class_room_of_depth {root depth limit capacity : Nat} (inside : depth ≤ limit)
    (room : classRoom (repeatBase root limit) capacity) :
    classRoom (repeatBase root depth) capacity := by
  have h := Nat.mul_le_mul_right groupedSlots inside
  change root + depth * groupedSlots + altSlots + concatSlots + repeatSlots + atomSlots +
    classSlots ≤ capacity
  change root + limit * groupedSlots + altSlots + concatSlots + repeatSlots + atomSlots +
    classSlots ≤ capacity at room
  omega

def altFrame (root depth : Nat) : Region := ⟨altBase root depth,altSlots⟩

def concatFrame (root depth : Nat) : Region := nextFrame (altFrame root depth) concatSlots

def groupFrames (root depth : Nat) : List Region :=
  [altFrame root depth,concatFrame root depth,repeatFrame (repeatBase root depth),
    atomFrame (repeatBase root depth)]

theorem repeat_after_concat (root depth : Nat) :
    (repeatFrame (repeatBase root depth)).base = RegionEnd (concatFrame root depth) :=
  rfl

theorem group_before {root depth : Nat} {f : Region} (saved : f ∈ groupFrames root depth) :
    RegionEnd f ≤ altBase root (depth+1) := by
  rw [next_group]
  simp only [groupFrames,List.mem_cons,List.not_mem_nil,or_false] at saved
  rcases saved with rfl | rfl | rfl | rfl <;>
    simp [RegionEnd,altFrame,concatFrame,repeatBase,repeatFrame,atomFrame,nextFrame,
      altSlots,concatSlots,repeatSlots,atomSlots]

theorem group_ancestor_before {root ancestor depth : Nat} {f : Region}
    (saved : f ∈ groupFrames root ancestor) (earlier : ancestor < depth) :
    RegionEnd f ≤ altBase root depth := by
  have depthLe : ancestor + 1 ≤ depth := earlier
  exact Nat.le_trans (group_before saved)
    (Nat.add_le_add_left (Nat.mul_le_mul_right groupedSlots depthLe) root)

theorem group_frame_fits {root depth limit capacity : Nat} {f : Region}
    (saved : f ∈ groupFrames root depth) (inside : depth ≤ limit)
    (room : classRoom (repeatBase root limit) capacity) :
    f.within capacity := by
  have fits := atom_fits (class_room_of_depth inside room)
  have endBound := group_before saved
  rw [next_group] at endBound
  exact Nat.le_trans endBound fits

variable {α : Type}

/-- Unallocated bounded stack after the current activation. Every new
parser frame gets its vacancy from this one stack invariant. -/
def VacantAbove (top capacity : Nat) (s : Stack α) : Prop :=
  ∀ addr, top ≤ addr → addr < capacity → s addr = .vacant

def AgreesOutside (r : Region) (s t : Stack α) : Prop :=
  ∀ addr, ¬r.contains addr → t addr = s addr

theorem AgreesOutside.view {parent child : Region} {s t : Stack α}
    (same : AgreesOutside child s t) (sep : parent.separate child) :
    view parent t = view parent s := by
  funext j
  by_cases inside : j < parent.slots
  · simp [NativeFrame14.view,inside,same _ (separate_excludes sep (address_contains inside))]
  · simp [NativeFrame14.view,inside]

theorem AgreesOutside.localCells {parent child : Region} {s t : Stack α}
    (same : AgreesOutside child s t) (sep : parent.separate child) :
    localCells parent t = localCells parent s := by
  funext j
  by_cases inside : j < parent.slots
  · simp [NativeFrame14.localCells,inside,same _ (separate_excludes sep (address_contains inside))]
  · simp [NativeFrame14.localCells,inside]

theorem agreesOutside_splice (r : Region) (s locals : Stack α) :
    AgreesOutside r s (splice r s locals) :=
  fun _ outside => NativeFrame14.splice_outside outside

/-- Project a checked body's local changes back into the same activation.
This makes the enclosing frame independent of all cells the body may have
carried outside its own region. -/
def installLocals (r : Region) (s result : Stack α) : Stack α :=
  splice r s (localCells r result)

theorem installLocals_inside {r : Region} {s result : Stack α} {slot : Nat}
    (inside : slot < r.slots) :
    installLocals r s result (r.base + slot) = result (r.base + slot) := by
  simp [installLocals,NativeFrame14.splice_inside inside,localCells,inside]

theorem installLocals_outside (r : Region) (s result : Stack α) :
    AgreesOutside r s (installLocals r s result) :=
  agreesOutside_splice r s (localCells r result)

theorem VacantAbove.after {lo hi capacity : Nat} {s : Stack α}
    (fresh : VacantAbove lo capacity s) (ordered : lo ≤ hi) :
    VacantAbove hi capacity s :=
  fun addr after bound => fresh addr (Nat.le_trans ordered after) bound

theorem VacantAbove.preserve {r : Region} {capacity : Nat} {s t : Stack α}
    (fresh : VacantAbove (RegionEnd r) capacity s) (agree : AgreesOutside r s t) :
    VacantAbove (RegionEnd r) capacity t := by
  intro addr after bound
  rw [agree addr (fun inside => (Nat.not_lt_of_ge after) inside.2)]
  exact fresh addr after bound

theorem enter_vacant {r : Region} {capacity : Nat} {s : Stack α} {vs : List α}
    (within : r.within capacity) (fresh : VacantAbove r.base capacity s)
    (argsFit : vs.length < r.slots) :
    enter r s vs = some (splice r s (argumentCells vs)) := by
  have vacant : (List.range r.slots).all (fun k => (s (r.base+k)).isVacant) = true := by
    apply List.all_eq_true.mpr
    intro k mem
    have inside := List.mem_range.mp mem
    change r.base + r.slots ≤ capacity at within
    rw [fresh (r.base+k) (by omega) (by omega)]
    rfl
  simp [enter,argsFit,vacant]

/-- The saved receiver, and the saved receiver plus opening byte, are copies
in the two nested parser instructions. A copy does not mutate caller cells. -/
def push (capacity : Nat) (parent child : Region) (copyable : α → Bool)
    (s : Stack α) (slots : List Nat) : Option (Stack α) := do
  if parent.within capacity ∧ child.within capacity ∧ RegionEnd parent = child.base then
    let (vs,middle) ← collect capacity parent copyable s (slots.map Operand.copy)
    enter child middle vs
  else none

theorem fetch_copy_exact {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s : Stack α} {slot : Nat} {v : α} (within : r.within capacity) (inside : slot < r.slots)
    (read : s (r.base+slot) = .initialized v) (legal : copyable v = true) :
    fetch capacity r copyable s (.copy slot) = some (v,s) := by
  simp [fetch,locate_of_within within inside,read,Cell.value,legal]

theorem push_exact {capacity : Nat} {parent child : Region} {copyable : α → Bool}
    {s : Stack α} {slots : List Nat} {vs : List α}
    (parentFit : parent.within capacity) (childFit : child.within capacity)
    (adjacent : RegionEnd parent = child.base) (fresh : VacantAbove (RegionEnd parent) capacity s)
    (argsFit : vs.length < child.slots)
    (copied : collect capacity parent copyable s (slots.map Operand.copy) = some (vs,s)) :
    push capacity parent child copyable s slots = some (splice child s (argumentCells vs)) := by
  have free : VacantAbove child.base capacity s := adjacent ▸ fresh
  simp [push,parentFit,childFit,adjacent,copied,enter_vacant childFit free argsFit]

theorem push_restores {capacity : Nat} {parent child : Region} {copyable : α → Bool}
    {s t : Stack α} {slots : List Nat}
    (ran : push capacity parent child copyable s slots = some t) :
    AgreesOutside child s t ∧ localCells parent t = localCells parent s ∧
    (VacantAbove (RegionEnd parent) capacity s → VacantAbove (RegionEnd child) capacity t) := by
  unfold push at ran
  split at ran
  · rename_i layouts
    obtain ⟨⟨vs,middle⟩, copied, entered⟩ := Option.bind_eq_some_iff.mp ran
    have unchanged := (NativeFrame14.collect_refines copied).2
    have middleEq : middle = s := by
      funext addr
      apply unchanged
      intro k move
      simp at move
    subst middle
    have same := (NativeFrame14.enter_refines entered).2.1
    have sep : parent.separate child := Or.inl (Nat.le_of_eq layouts.2.2)
    refine ⟨same,AgreesOutside.localCells same sep,?_⟩
    intro fresh
    apply VacantAbove.preserve _ same
    apply fresh.after
    change RegionEnd parent ≤ child.base + child.slots
    rw [layouts.2.2]
    omega
  · simp at ran

theorem repeat_push {base cap : Nat} {copyable : α → Bool} {s : Stack α} {receiver : α}
    (room : classRoom base cap) (fresh : VacantAbove (RegionEnd (repeatFrame base)) cap s)
    (read : s ((repeatFrame base).base+1) = .initialized receiver)
    (legal : copyable receiver = true) :
    push cap (repeatFrame base) (atomFrame base) copyable s [1] =
      some (splice (atomFrame base) s (argumentCells [receiver])) := by
  apply push_exact (repeat_fits room) (atom_fits room) rfl fresh (by change 1 < 94; decide)
  simp [collect,fetch_copy_exact (repeat_fits room) (show 1 < repeatSlots by decide) read legal]

theorem atom_push {base cap : Nat} {copyable : α → Bool} {s : Stack α} {receiver start : α}
    (room : classRoom base cap) (fresh : VacantAbove (RegionEnd (atomFrame base)) cap s)
    (readReceiver : s ((atomFrame base).base+1) = .initialized receiver)
    (readStart : s ((atomFrame base).base+2) = .initialized start)
    (legalReceiver : copyable receiver = true) (legalStart : copyable start = true) :
    push cap (atomFrame base) (classFrame base) copyable s [1,2] =
      some (splice (classFrame base) s (argumentCells [receiver,start])) := by
  apply push_exact (atom_fits room) (class_fits room) rfl fresh (by change 2 < 100; decide)
  simp [collect,
    fetch_copy_exact (atom_fits room) (show 1 < atomSlots by decide) readReceiver legalReceiver,
    fetch_copy_exact (atom_fits room) (show 2 < atomSlots by decide) readStart legalStart]

/-- Release the popped frame after the body has performed the selected exit's
cleanup. Clearing the slots models stack deallocation. Any resource still
owned by the body must have a separate return or drop in that exit. -/
def clear (r : Region) (s : Stack α) : Stack α :=
  splice r s (fun _ => .vacant)

def pop (capacity : Nat) (parent child : Region) (s : Stack α) (dest : Nat) :
    Option (Stack α) := do
  if parent.within capacity ∧ child.within capacity ∧ RegionEnd parent = child.base then
    let (v,moved) ← fetch capacity child (fun _ => false) s (.move 0)
    init capacity parent (clear child moved) dest v
  else none

theorem pop_exact {capacity : Nat} {parent child : Region} {s : Stack α} {dest : Nat} {v : α}
    (parentFit : parent.within capacity) (childFit : child.within capacity)
    (adjacent : RegionEnd parent = child.base) (destFit : dest < parent.slots)
    (retFit : 0 < child.slots) (returned : s child.base = .initialized v)
    (vacant : (s (parent.base+dest)).value = none) :
    pop capacity parent child s dest =
      some (setCell (clear child s) (parent.base+dest) (.initialized v)) := by
  have sep : parent.separate child := Or.inl (Nat.le_of_eq adjacent)
  have outside := separate_excludes sep (address_contains destFit)
  have clearMove : clear child (setCell s child.base (.moved : Cell α)) = clear child s := by
    funext a
    by_cases inside : child.contains a
    · simp [clear,splice,inside]
    · have other : a ≠ child.base := by
        intro same
        rw [same] at inside
        exact inside (by simpa using address_contains retFit)
      simp [clear,splice,inside,setCell,other]
  have read : fetch capacity child (fun _ => false) s (.move 0) =
      some (v,setCell s child.base .moved) := by
    simp [fetch,locate_of_within childFit retFit,returned,Cell.value]
  have nothing : (clear child s (parent.base+dest)).value = none :=
    (congrArg Cell.value (NativeFrame14.splice_outside outside)).trans vacant
  simp [pop,parentFit,childFit,adjacent,read,clearMove,init,locate_of_within parentFit destFit,nothing]

/-- After a normal return, the entire resumed caller frame is the old one
with one initialized destination. The entire child frame has been released. -/
theorem pop_restores {capacity : Nat} {parent child : Region} {s t : Stack α} {dest : Nat}
    (ran : pop capacity parent child s dest = some t) :
    ∃ v, s child.base = .initialized v ∧ dest < parent.slots ∧
      t (parent.base+dest) = .initialized v ∧
      view parent t = put (view parent s) dest (some v) ∧
      (∀ addr, ¬ child.contains addr → addr ≠ parent.base+dest → t addr = s addr) ∧
      (VacantAbove (RegionEnd child) capacity s → VacantAbove (RegionEnd parent) capacity t) := by
  unfold pop at ran
  split at ran
  · rename_i layouts
    obtain ⟨⟨v,moved⟩, returned, stored⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨retLocated, ret, rfl⟩ := NativeFrame14.fetch_move_storage returned
    obtain ⟨retFit,_,_⟩ := NativeFrame14.locate_iff.mp retLocated
    obtain ⟨destLocated, _, rfl⟩ := NativeFrame14.init_storage stored
    obtain ⟨destFit,_,_⟩ := NativeFrame14.locate_iff.mp destLocated
    have sep : parent.separate child := Or.inl (Nat.le_of_eq layouts.2.2)
    let cleared := clear child (setCell s (child.base + 0) .moved)
    have same : AgreesOutside child s cleared := by
      intro addr outside
      have diff : addr ≠ child.base + 0 := fun h => outside (h ▸ address_contains retFit)
      dsimp only [cleared,clear]
      rw [NativeFrame14.splice_outside outside]
      exact ite_eq_right diff
    refine ⟨v,by simpa using ret,destFit,by simp [setCell],?_,?_,?_⟩
    · rw [NativeFrame14.view_setCell destFit,AgreesOutside.view same sep]
      rfl
    · intro addr outside diff
      exact (ite_eq_right diff).trans (same addr outside)
    · intro fresh addr after bounded
      have diff : addr ≠ parent.base + dest := by
        intro eq
        rw [eq] at after
        change parent.base + parent.slots ≤ parent.base + dest at after
        omega
      by_cases inside : child.contains addr
      · simp [setCell,diff,clear,splice,inside]
      · have endpoint : RegionEnd child ≤ addr := by
          have start : child.base ≤ addr := layouts.2.2 ▸ after
          change child.base + child.slots ≤ addr
          exact Nat.le_of_not_gt (fun h => inside ⟨start,h⟩)
        exact (ite_eq_right diff).trans ((same addr inside).trans (fresh addr endpoint bounded))
  · simp at ran

theorem class_pop {base cap : Nat} {s : Stack α} {v : α}
    (room : classRoom base cap) (ret : s (classFrame base).base = .initialized v)
    (openDest : (s ((atomFrame base).base+0)).value = none) :
    pop cap (atomFrame base) (classFrame base) s 0 =
      some (setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v)) :=
  pop_exact (atom_fits room) (class_fits room) rfl (by change 0 < 94; decide) (by change 0 < 100; decide) ret openDest

theorem atom_pop {base cap : Nat} {s : Stack α} {v : α}
    (room : classRoom base cap) (ret : s (atomFrame base).base = .initialized v)
    (openDest : (s ((repeatFrame base).base+4)).value = none) :
    pop cap (repeatFrame base) (atomFrame base) s 4 =
      some (setCell (clear (atomFrame base) s) ((repeatFrame base).base+4) (.initialized v)) :=
  pop_exact (repeat_fits room) (atom_fits room) rfl (by change 4 < 89; decide) (by change 0 < 94; decide) ret openDest

theorem pop_parent_cell {capacity : Nat} {parent child : Region} {s t : Stack α}
    {dest slot : Nat} (sep : parent.separate child) (inside : slot < parent.slots)
    (untouched : slot ≠ dest) (ran : pop capacity parent child s dest = some t) :
    t (parent.base+slot) = s (parent.base+slot) := by
  obtain ⟨_,_,_,_,_,same,_⟩ := pop_restores ran
  exact same _ (separate_excludes sep (address_contains inside)) (by omega)

theorem clear_outside (r : Region) (s : Stack α) : AgreesOutside r s (clear r s) :=
  agreesOutside_splice r s _

theorem clear_inside {r : Region} {s : Stack α} {slot : Nat} (inside : slot < r.slots) :
    clear r s (r.base+slot) = .vacant :=
  NativeFrame14.splice_inside inside

/-- The class branch resumes atom at its return block. The class value
therefore travels from class _0 via atom _0 straight to repeat _4. -/
def returnClass (capacity base : Nat) (s : Stack α) : Option (Stack α) := do
  let atom ← pop capacity (atomFrame base) (classFrame base) s 0
  pop capacity (repeatFrame base) (atomFrame base) atom 4

theorem returnClass_exact {capacity base : Nat} {s : Stack α} {v : α}
    (room : classRoom base capacity) (returned : s (classFrame base).base = .initialized v)
    (atomDest : (s (atomFrame base).base).value = none)
    (repeatDest : (s ((repeatFrame base).base+4)).value = none) :
    returnClass capacity base s =
      some (setCell (clear (atomFrame base) (clear (classFrame base) s))
        ((repeatFrame base).base+4) (.initialized v)) := by
  have src : (setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v))
      (atomFrame base).base = .initialized v := by simp [setCell]
  have distinct : (repeatFrame base).base+4 ≠ (atomFrame base).base + 0 := by
    change base + 4 ≠ base + 89 + 0
    omega
  have repeatOut := separate_excludes (repeat_class_separate base)
    (address_contains (r := repeatFrame base) (show 4 < repeatSlots by decide))
  have vacant : ((setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v))
      ((repeatFrame base).base+4)).value = none := by
    rw [show setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v)
      ((repeatFrame base).base+4) = clear (classFrame base) s ((repeatFrame base).base+4) from
      ite_eq_right distinct, clear_outside _ s _ repeatOut]
    exact repeatDest
  have wipe : clear (atomFrame base)
      (setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v)) =
      clear (atomFrame base) (clear (classFrame base) s) := by
    funext addr
    by_cases inside : (atomFrame base).contains addr
    · simp [clear,splice,inside]
    · have other : addr ≠ (atomFrame base).base+0 :=
        fun eq => inside (eq ▸ address_contains (show 0 < atomSlots by decide))
      unfold clear
      rw [NativeFrame14.splice_outside inside, NativeFrame14.splice_outside inside]
      exact ite_eq_right other
  unfold returnClass
  rw [class_pop room returned (by simpa using atomDest)]
  change pop capacity (repeatFrame base) (atomFrame base)
    (setCell (clear (classFrame base) s) ((atomFrame base).base+0) (.initialized v)) 4 = _
  rw [atom_pop room src vacant,wipe]

theorem returnClass_restores {capacity base : Nat} {s t : Stack α}
    (ran : returnClass capacity base s = some t) :
    ∃ v, s (classFrame base).base = .initialized v ∧
      t ((repeatFrame base).base+4) = .initialized v ∧
      view (repeatFrame base) t = put (view (repeatFrame base) s) 4 (some v) ∧
      (∀ addr, ¬ (atomFrame base).contains addr → ¬ (classFrame base).contains addr →
        addr ≠ (repeatFrame base).base+4 → t addr = s addr) ∧
      (VacantAbove (RegionEnd (classFrame base)) capacity s →
        VacantAbove (RegionEnd (repeatFrame base)) capacity t) := by
  obtain ⟨middle,classRan,atomRan⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,ret,_,atomRet,_,beforeAtom,freedClass⟩ := pop_restores classRan
  obtain ⟨w,found,_,repeatRet,repeatView,beforeRepeat,freedAtom⟩ := pop_restores atomRan
  have eq : v = w := Cell.initialized.inj ((by simpa using atomRet :
    middle (atomFrame base).base = .initialized v).symm.trans found)
  subst w
  have repeatUnchanged : view (repeatFrame base) middle = view (repeatFrame base) s := by
    funext slot
    by_cases inside : slot < (repeatFrame base).slots
    · have inRepeat := address_contains inside
      have outClass := separate_excludes (repeat_class_separate base) inRepeat
      have outAtom := separate_excludes (repeat_atom_separate base) inRepeat
      have other : (repeatFrame base).base + slot ≠ (atomFrame base).base+0 := by
        intro eq
        exact outAtom (eq ▸ address_contains (show 0 < atomSlots by decide))
      simp [view,inside,beforeAtom _ outClass other]
    · simp [view,inside]
  rw [repeatUnchanged] at repeatView
  refine ⟨v,ret,repeatRet,repeatView,?_,fun fresh => freedAtom (freedClass fresh)⟩
  intro addr outsideAtom outsideClass notDest
  have other : addr ≠ (atomFrame base).base+0 := by
    intro eq
    exact outsideAtom (eq ▸ address_contains (show 0 < atomSlots by decide))
  exact (beforeRepeat addr outsideAtom notDest).trans (beforeAtom addr outsideClass other)

theorem returnClass_preserves_below {capacity base addr : Nat} {s t : Stack α}
    (ran : returnClass capacity base s = some t) (below : addr < base) :
    t addr = s addr := by
  obtain ⟨_,_,_,_,keep,_⟩ := returnClass_restores ran
  apply keep
  · intro inside
    have first := inside.1
    change base + 89 ≤ addr at first
    omega
  · intro inside
    have first := inside.1
    change base + 89 + 94 ≤ addr at first
    omega
  · change addr ≠ base+4
    omega

theorem returnClass_saved_locals {capacity base : Nat} {r : Region} {s t : Stack α}
    (ran : returnClass capacity base s = some t) (saved : RegionEnd r ≤ base) :
    localCells r t = localCells r s := by
  funext slot
  by_cases inside : slot < r.slots
  · have below : r.base+slot < base := by
      change r.base + r.slots ≤ base at saved
      omega
    simp [localCells,inside,returnClass_preserves_below ran below]
  · simp [localCells,inside]

theorem returnClass_ancestor_locals {capacity root ancestor depth : Nat} {r : Region} {s t : Stack α}
    (ran : returnClass capacity (repeatBase root depth) s = some t)
    (saved : r ∈ groupFrames root ancestor) (earlier : ancestor < depth) :
    localCells r t = localCells r s :=
  returnClass_saved_locals ran (Nat.le_trans (group_ancestor_before saved earlier) (by
    unfold repeatBase
    omega))

end RegexRel.SourceMatch.Trust.NativeParserFrame14
