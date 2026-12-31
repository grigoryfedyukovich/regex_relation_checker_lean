import RegexRel.OneReader.RelocateFrontendAnswers
import RegexRel.OneReader.ValueCallSites

/-! A by-value frame adapter for projections and constructors.
The caller can pass arbitrary values in unused fields or in fields that are
copied to the result. Stand-ins for those fields prevent a hidden assumption
that none of those values contains a reference. The numbered private slots
are the only paired cells. -/
namespace RegexRel.OneReader.Relocate.ByValue
open ValueMemory ClosedStack
open ClosedRegistry.ParseFit (finish_push)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def slotMap (f : Nat → Val) : Map where
  cell i j p := isLocal i = true ∧ i = j ∧ p = []
  tok name v := v = f name.length

def hole (i : Nat) : Val := .dynRef (String.ofList (List.replicate i 'v')) 0 []

variable {f : Nat → Val}

theorem slotMap_fit (f : Nat → Val) : (slotMap f).Fit where
  one a b := ⟨a.2.1.symm.trans b.2.1,a.2.2.trans b.2.2.symm⟩
  inj a b := a.2.1.trans b.2.1.symm

theorem map_hole (f : Nat → Val) (i : Nat) : Same (slotMap f) (hole i) (f i) := by
  apply Same.token
  simp [slotMap]

mutual
def fill (f : Nat → Val) : Val → Val
  | .dynRef tag _ _ => f tag.length
  | .node tag vs => .node tag (fillList f vs)
  | v => v
def fillList (f : Nat → Val) : List Val → List Val
  | [] => []
  | v::vs => fill f v :: fillList f vs
end

mutual
theorem filled : ∀ {v V : Val}, Same (slotMap f) v V → V = fill f v
  | .node _ _, _, .node _ fields => by rw [fill,filledList fields]
  | .ref .., _, .ref _ ⟨_,rfl,rfl⟩ => rfl
  | .dynRef .., _, .dyn _ _ no _ => (no _ rfl).elim
  | .dynRef .., _, .token _ _ _ eq => eq
  | .boxPointer .., _, .box _ _ _ ⟨_,rfl,rfl⟩ => rfl
  | .rawPointer .., _, .raw _ _ _ ⟨_,rfl,rfl⟩ => rfl
  | .nat _, _, .nat _ => rfl
  | .bool _, _, .bool _ => rfl
  | .str _, _, .str _ => rfl
  | .int _, _, .int _ => rfl
  | .char _, _, .char _ => rfl
  | .erasedPointer _, _, .erased _ => rfl
  | .released, _, .released => rfl
theorem filledList : ∀ {xs ys : List Val}, SameL (slotMap f) xs ys → ys = fillList f xs
  | [], _, .nil => rfl
  | _::_, _, .cons x xs => by rw [fillList,filled x,filledList xs]
end

def holes (offset : Nat) : List Val → List Val
  | [] => []
  | _::xs => hole offset :: holes (offset+1) xs

theorem map_holes (xs : List Val) (offset : Nat)
    (get : ∀ i x, xs[i]? = some x → f (offset+i) = x) :
    SameL (slotMap f) (holes offset xs) xs := by
  induction xs generalizing offset with
  | nil => exact .nil
  | cons x xs ih =>
    apply SameL.cons
    · have eq : f offset = x := get 0 x rfl
      exact eq ▸ map_hole f offset
    · exact ih (offset+1) fun i y e => by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact get (i+1) y (by simpa using e)

theorem frame_rel {args vs : List Val} {k : Nat} (room : 200 < k)
    (paired : SameL (slotMap f) args (vs.map (push k))) (S : Store) :
    Rel (slotMap f) (FrontendErrors.frame args) (enter k vs S) := by
  rintro i j p ⟨loc,rfl,rfl⟩
  simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at loc
  have below : i < k := by omega
  refine ⟨_,rfl,?_⟩
  rw [FrontendErrors.frame,enter,ite_eq_left below]
  split
  · exact .released
  · cases haveArg : args[i-1]? with
    | some v =>
      obtain ⟨V,hit,same⟩ := paired.get haveArg
      rw [List.getElem?_map] at hit
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [hx]
      exact same
    | none =>
      have missing := paired.none haveArg
      rw [List.getElem?_map,Option.map_eq_none_iff] at missing
      rw [missing]
      exact .released

theorem transport {args vs : List Val} {k fuel n : Nat} {g : List Code}
    {t : Store} {old W : World} {ret : Val}
    (room : 200 < k) (paid : n ≤ fuel) (checked : low g = true)
    (ops : Ops (slotMap f) old W)
    (paired : SameL (slotMap f) args (vs.map (push k)))
    (ran : run old g n 0 (FrontendErrors.frame args) = some t)
    (out : Same (slotMap f) (t 0) (push k ret))
    (services : ∀ r : CallRecord, r.name ∈ callNames g → r.Exact old → Answers (slotMap f) W r)
    (S : Store) :
    (run W g fuel 0 (enter k vs S)).bind (finish k) = some (ret,S) := by
  have fixed : ∀ i, isLocal i = true → slotMap f i i [] := fun _ h => ⟨h,rfl,rfl⟩
  obtain ⟨records,rec_,exact_⟩ := runCalls_exists ran
  obtain ⟨T,done,rel,kept⟩ := run_moves (slotMap_fit f) ops (low_fixed fixed checked)
    (frame_rel room paired S) rec_ (fun r mem => services r (runCalls_name_in_code rec_ mem) (exact_ r mem))
  obtain ⟨V,read,same⟩ := rel 0 0 [] (fixed 0 rfl)
  have result : T 0 = push k ret :=
    (Option.some.inj read).trans ((filled same).trans (filled out).symm)
  rw [← Nat.add_sub_of_le paid,run_more done,Option.bind_some]
  refine finish_push (args := vs) ?_ result
  intro j hj
  apply (kept j).1
  rintro i p ⟨loc,rfl,_⟩
  simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at loc
  omega

end RegexRel.OneReader.Relocate.ByValue
