module

public import RegexRel.MirStep

@[expose] public section
namespace RegexRel.MirLimit

open MirTrace MirLocals MirEntry MirStep
open RustNfaMatch (Key atLimit)
open SliceBackend (Table intern snapshot card_view intern_eq mem_view)

def limitTrace := capacity ++ [27,28,29,30,47,48]
def advanceTrace (known : Bool) := if known then repeatTrace else freshTrace

variable {c : Context} {i : Nat} {a : Scalar} {cur k : Key} {t : Table}

theorem refusal (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (newKey : t.contains k = false) (full : c.cap ≤ t.size)
    (w : List Scalar) (scratch : Key) :
    run (machine c) limitTrace (head (a :: w) cur t i scratch) =
      some (halt (answer c (atLimit (snapshot cur t i) k) w.length)) := by
  have h := inspect early fits moved newKey w scratch
  rw [ite_eq_left full] at h
  unfold answer atLimit snapshot
  rw [card_view]
  exact join h (ys := [27,28,29,30,47,48]) rfl

theorem charged_without_insert (c : Context) (i : Nat) (cur : Key) (t : Table) (k : Key)
    (n : Nat) (freshKey : t.contains k = false) :
    let pos := snapshot cur t i
    let raw := answer c (atLimit pos k) n
    raw.generated = pos.cursor+1 ∧ raw.visited = t.size ∧ k ∉ pos.seen ∧
    raw.analysisMs = ms c (i+1) ∧ raw.reads = i+2 ∧ raw.remaining = n := by
  have miss := Std.HashSet.contains_eq_false_iff_not_mem.mp freshKey
  exact ⟨rfl,card_view _,fun h => miss ((mem_view _ _).mp h),rfl,rfl,rfl⟩

theorem advance (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (pass : ¬ (!t.contains k && decide (c.cap ≤ t.size)) = true)
    (w : List Scalar) (scratch : Key) :
    run (machine c) (advanceTrace (t.contains k)) (head (a :: w) cur t i scratch) =
      some (head w k (intern t k) (i+1) []) := by
  cases known : t.contains k with
  | true => exact repeated early fits moved known w scratch
  | false =>
    have space : t.size < c.cap := by simpa [known] using pass
    exact fresh early fits moved known space w scratch

theorem growth (t : Table) (k : Key) :
    (intern t k).size = t.size + (if t.contains k then 0 else 1) := by
  cases known : t.contains k with
  | true => simp [intern,known]
  | false =>
    have miss : k ∉ SliceBackend.view t := by
      rw [mem_view]
      exact Std.HashSet.contains_eq_false_iff_not_mem.mp known
    rw [← card_view,intern_eq,Finset.card_insert_of_notMem miss,card_view]
    rfl

end RegexRel.MirLimit
