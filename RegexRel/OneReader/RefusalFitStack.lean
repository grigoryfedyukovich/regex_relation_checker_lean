import RegexRel.OneReader.RefusalFitStore
import RegexRel.OneReader.ClosedStack

namespace RegexRel.OneReader.RefusalFit

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem finish_plain {bound : Nat} {args : List Val} {s initial out : Store} {v : Val}
    (base : initial = ClosedStack.enter bound args s)
    (kept : privateUpdate bound initial out) (decoded : ClosedStack.pop bound (out 0) = some v) :
    ClosedStack.finish bound out = some (v,s) := by
  have parent : ClosedStack.parent bound out = s := by
    rw [← ClosedStack.parent_enter bound args s,← base]
    funext i
    simp [ClosedStack.parent,kept (i+bound) (by omega)]
  simp [ClosedStack.finish,decoded,parent]

theorem push_string (k : Nat) (str : String) : ClosedStack.push k (.str str) = .str str := rfl
theorem push_nat (k n : Nat) : ClosedStack.push k (.nat n) = .nat n := rfl
theorem push_bool (k : Nat) (b : Bool) : ClosedStack.push k (.bool b) = .bool b := rfl
theorem push_released (k : Nat) : ClosedStack.push k .released = .released := rfl
theorem push_ref (k i : Nat) (path : List Nat) : ClosedStack.push k (.ref i path) = .ref (i+k) path := rfl
theorem push_dyn (k i : Nat) (tag : String) (path : List Nat) :
    ClosedStack.push k (.dynRef tag i path) = .dynRef tag (i+k) path := rfl

theorem push_node (k : Nat) (tag : String) (xs : List Val) :
    ClosedStack.push k (.node tag xs) = .node tag (xs.map (ClosedStack.push k)) := by
  have mapped (vs : List Val) :
      ClosedStack.changeList (ClosedStack.up k) vs = some (vs.map (ClosedStack.push k)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨u,eq,_⟩ := ClosedStack.inverse k v
      simp [ClosedStack.changeList,ClosedStack.push,eq,ih]
  simp [ClosedStack.push,ClosedStack.changeRoots,mapped]

theorem push_strings (k : Nat) (xs : List String) :
    (xs.map Val.str).map (ClosedStack.push k) = xs.map Val.str := by
  induction xs <;> simp [push_string, *]

theorem pop_inert {k : Nat} {v : Val} (unchanged : ClosedStack.push k v = v) :
    ClosedStack.pop k v = some v := by
  exact (congrArg (ClosedStack.pop k) unchanged).symm.trans (ClosedStack.pop_push k v)

theorem enter_parent_slot (k i : Nat) (args : List Val) (s : Store) :
    ClosedStack.enter k args s (i+k) = ClosedStack.push k (s i) := by
  simp [ClosedStack.enter,show ¬ i+k < k by omega]

theorem update_same (s : Store) (i : Nat) (x : Val) (h : s i = x) : s.set i x = s := by
  funext j
  by_cases same : j = i <;> simp [Store.set,same,h]

theorem enter_unchanged_at_zero {width : Nat} (pos : 0 < width) (args : List Val) (s : Store) :
    ClosedStack.enter width args s 0 = .released := by simp [ClosedStack.enter,pos]

theorem finish_write {k root : Nat} {args : List Val} {s t : Store} {v replacement : Val}
    (kept : privateUpdate k ((ClosedStack.enter k args s).set (root+k) (ClosedStack.push k replacement)) t)
    (decoded : ClosedStack.pop k (t 0) = some v) :
    ClosedStack.finish k t = some (v,s.set root replacement) := by
  have parent : ClosedStack.parent k t = s.set root replacement := by
    rw [← ClosedStack.parent_enter k args s,← ClosedStack.parent_write]
    funext i
    simp [ClosedStack.parent,kept (i+k) (by omega)]
  simp [ClosedStack.finish,decoded,parent]

end RegexRel.OneReader.RefusalFit
