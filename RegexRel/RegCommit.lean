module

public import RegexRel.RegLookup

@[expose] public section
namespace RegexRel.RegCommit

open RegFile RegPrefix RegLookup
open RustNfaMatch (Key)
open MirLocals (Context)

def cloned (s : Store) (k : Key) :=
  let u := write (write s 58 (.ptr true 8)) 60 (.ptr false 37)
  write (clear u 60) 59 (.key k)

def inserted (s : Store) (seen : Finset Key) (k : Key) :=
  let u := clear (clear (cloned s k) 58) 59
  write (write u 8 (.keys (insert k seen))) 57 (.bit (decide (k ∉ seen)))

def displaced (s : Store) (k : Key) := clear (write (clear s 37) 61 (.key k)) 7
def committed (s : Store) (k : Key) := write (clear (displaced s k) 61) 7 (.key k)

variable (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) (k : Key)

theorem clone_key :
    let s := checked c cur seen i a k
    let u := cloned s k
    tickAt 31 s = some (32,u) ∧ u 58 = some (.ptr true 8) ∧
    u 59 = some (.key k) ∧ u 37 = some (.key k) ∧ u 60 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem insert_key :
    let s := checked c cur seen i a k
    let u := inserted s seen k
    tickAt 32 (cloned s k) = some (33,u) ∧ u 58 = none ∧ u 59 = none ∧
    u 37 = some (.key k) ∧ u 8 = some (.keys (insert k seen)) ∧
    u 57 = some (.bit (decide (k ∉ seen))) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem move_drop {s : Store} {old : Key} (orig : s 7 = some (.key old))
    (next : s 37 = some (.key k)) :
    tickAt 33 s = some (34,displaced s k) ∧
    displaced s k 7 = none ∧ displaced s k 37 = none ∧ displaced s k 61 = some (.key k) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have e : RegInstr.exec (.assign 61 (.take 37)) s = some (write (clear s 37) 61 (.key k)) := by
    simp [RegInstr.exec,fetch,next]
  change (((RegInstr.exec (.assign 61 (.take 37)) s).bind
    (RegInstr.many [.drop 7])).bind (RegInstr.leave (.jump 34))) = _
  rw [e]
  simp [RegInstr.many,RegInstr.exec,RegInstr.leave,write,clear,orig,displaced]

theorem replace_key (s : Store) :
    tickAt 34 (displaced s k) = some (9,committed s k) ∧
    committed s k 7 = some (.key k) ∧ committed s k 61 = none ∧
    committed s k 37 = none := ⟨rfl,rfl,rfl,rfl⟩

theorem live_frame (s : Store) (j : Nat) (h : j ≠ 7 ∧ j ≠ 37 ∧ j ≠ 61) :
    committed s k j = s j := by
  simp [committed,displaced,write,clear,h.1,h.2.1,h.2.2]

def before (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) (k : Key) :=
  if k ∈ seen then after c cur seen i a k else inserted (checked c cur seen i a k) seen k

theorem both :
    let s := before c cur seen i a k
    let u := committed s k
    s 7 = some (.key cur) ∧ s 37 = some (.key k) ∧ u 7 = some (.key k) ∧
    u 8 = some (.keys (insert k seen)) ∧ u 13 = some (.word (i+1)) ∧
    u 37 = none ∧ u 61 = none := by
  unfold before
  by_cases known : k ∈ seen
  · rw [ite_eq_left known,Finset.insert_eq_of_mem known]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [ite_eq_right known]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.RegCommit
