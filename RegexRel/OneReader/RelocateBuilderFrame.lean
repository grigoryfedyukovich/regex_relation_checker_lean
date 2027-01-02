import RegexRel.OneReader.RelocateBuilderTree
import RegexRel.OneReader.RelocateDeadAudit
import RegexRel.OneReader.RelocateLeafFrame

/-! The old Builder owner in 180 stays borrowed in the installed frame.
The older expression owners in 100 at the entry and 181 in recursive
frames are paired with the installed private reader view in slot 198. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack ClosedRegistry
open ClosedRegistry.ParseFit (push_sub)
open BuilderLeaves (builderOwner builderRef)
open BuilderBuildLeaf (exprOwner)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def builderMap (k c : Nat) (path : List Nat) : Map where
  cell r q p :=
    (isLocal r = true ∧ q = r ∧ p = []) ∨
    (r = builderOwner ∧ q = c+k ∧ p = path) ∨
    (r = exprOwner ∧ q = treeSlot ∧ p = [])

def builderEntryMap : Map where
  cell r q p :=
    (isLocal r = true ∧ q = r ∧ p = []) ∨ (r = 100 ∧ q = treeSlot ∧ p = [])

theorem builderMap_local (k c r : Nat) (path : List Nat) (h : isLocal r = true) :
    builderMap k c path r r [] := Or.inl ⟨h,rfl,rfl⟩

theorem builderMap_owner (k c : Nat) (path : List Nat) :
    builderMap k c path builderOwner (c+k) path := Or.inr (.inl ⟨rfl,rfl,rfl⟩)

theorem builderMap_tree (k c : Nat) (path : List Nat) :
    builderMap k c path exprOwner treeSlot [] := Or.inr (.inr ⟨rfl,rfl,rfl⟩)

private theorem local_small {r : Nat} (loc : isLocal r = true) : r < 100 ∨ r = 200 := by
  simpa [isLocal,Bool.or_eq_true, beq_iff_eq] using loc

theorem builderMap_fit {k c : Nat} {p : List Nat} (room : 200 < k) : (builderMap k c p).Fit := by
  constructor
  · rintro x y z b d (⟨a,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
        (⟨h,e,rfl⟩ | ⟨e,f,rfl⟩ | ⟨e,f,rfl⟩)
    all_goals simp_all [isLocal,builderOwner,exprOwner,treeSlot]
  · rintro x y z b d (⟨a,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
        (⟨h,e,rfl⟩ | ⟨e,f,rfl⟩ | ⟨e,f,rfl⟩)
    all_goals simp_all [isLocal,builderOwner,exprOwner,treeSlot]; all_goals omega

theorem builderEntryMap_fit : builderEntryMap.Fit := by
  constructor
  · rintro x y z p q (⟨a,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) (⟨h,e,rfl⟩ | ⟨e,f,rfl⟩)
    · exact ⟨e.symm,rfl⟩
    · have := local_small a; omega
    · have := local_small h; omega
    · exact ⟨f.symm,rfl⟩
  · rintro x y z p q (⟨a,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) (⟨h,e,rfl⟩ | ⟨e,f,rfl⟩)
    · exact e
    · have := local_small a; simp only [treeSlot] at f; omega
    · have := local_small h; simp only [treeSlot] at e; omega
    · exact e.symm

theorem builder_free {k c q : Nat} {p : List Nat} (room : 200 < k) (apart : q ≠ c) :
    ∀ r path, ¬ builderMap k c p r (q+k) path := by
  rintro r path (⟨h,at_,_⟩ | ⟨_,at_,_⟩ | ⟨_,at_,_⟩)
  · have := local_small h; omega
  · omega
  · simp only [treeSlot] at at_; omega

theorem builder_entry_free {k q : Nat} (room : 200 < k) :
    ∀ r path, ¬ builderEntryMap r (q+k) path := by
  rintro r path (⟨h,at_,_⟩ | ⟨_,at_,_⟩)
  · have := local_small h; omega
  · simp only [treeSlot] at at_; omega

theorem solid_push {v : Val} (k : Nat) (flat : solid v = true) : push k v = v := by
  simp [push,solid_roots _ flat]

theorem solid_pop {v : Val} (k : Nat) (flat : solid v = true) : pop k v = some v :=
  solid_roots _ flat

theorem builder_finish {k c : Nat} {p : List Nat} {original initial final old : Store} {v : Val}
    (room : 200 < k) (held : sub (original c) p = some v)
    (tail : ∀ q, initial (q+k) = push k (original q))
    (result : solid (old 0) = true) (next : solid (old builderOwner) = true)
    (related : Rel (builderMap k c p) old final) (kept : Kept (builderMap k c p) initial final) :
    ∃ Y, put (old builderOwner) (original c) p = some Y ∧
      finish k final = some (old 0,original.set c Y) := by
  obtain ⟨out,seen,answer⟩ := related _ _ _ (builderMap_local k c 0 p (by decide))
  have value : final 0 = old 0 := (Option.some.inj seen).trans (solid_same result answer)
  obtain ⟨owner,where_,same⟩ := related _ _ _ (builderMap_owner k c p)
  rw [solid_same next same] at where_
  obtain ⟨Y,wrote,_⟩ := put_some held (old builderOwner)
  have update : final (c+k) = push k Y := by
    have eq := kept_put kept (builderMap_owner k c p) where_
    rw [← solid_push k next, tail, push_put wrote] at eq
    exact (Option.some.inj eq).symm
  have whole : parent k final = original.set c Y := by
    funext q
    by_cases this : q = c
    · subst q; simp [parent,update,Store.set]
    · simp [parent,(kept (q+k)).1 (builder_free room this),tail,Store.set,this]
  exact ⟨Y,wrote,by simp [finish,value,solid_pop _ result,whole]⟩

theorem builder_entry_finish {k : Nat} {original initial final old : Store}
    (room : 200 < k) (tail : ∀ q, initial (q+k) = push k (original q))
    (result : solid (old 0) = true) (related : Rel builderEntryMap old final)
    (kept : Kept builderEntryMap initial final) :
    finish k final = some (old 0,original) := by
  obtain ⟨v,seen,answer⟩ := related 0 0 [] (Or.inl ⟨by decide,rfl,rfl⟩)
  have value : final 0 = old 0 := (Option.some.inj seen).trans (solid_same result answer)
  have whole : parent k final = original := by
    funext q
    simp [parent,(kept (q+k)).1 (builder_entry_free room),tail]
  simp [finish,value,solid_pop _ result,whole]

theorem builder_run_records {w : World} {g : List Code} {fuel pc : Nat} {s t : Store}
    (ran : run w g fuel pc s = some t) :
    ∃ records, runCalls w g fuel pc s = some (t,records) := by
  have erased := runCalls_erased w g fuel pc s
  rw [ran] at erased
  obtain ⟨⟨result,records⟩,audit,eq⟩ := Option.map_eq_some_iff.mp erased
  subst t
  exact ⟨records,audit⟩

end RegexRel.OneReader.Relocate
