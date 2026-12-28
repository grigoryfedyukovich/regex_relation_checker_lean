module

public import RegexRel.SourceMatch.Trust.NativeJointStates14

/-! Preserve each set footprint while writing or updating unrelated
graph metadata. The original receiver and parts prefix is immutable. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointGraphHeap14

open NativeJointStates14 (start filled available Layout blank)
open NativeParserStore14 (Arena)
open NativeVecPayStore14 (State Carries withArena)
open NativeJointCursor14 (Active reattach)
open NativeJointLabel14 (Label)
open NativeNormalize14 (registered footprint)
open MirIntervalBytes14 (Heap)

def alter (a : Arena) (bytes : Heap) (tip : Nat) : Arena :=
  ⟨⟨bytes,a.u.owners⟩,a.kept,tip⟩

def Stable (a : Arena) (bytes : Heap) :=
  ∀ p ∈ a.kept, ∀ r, registered a.u.owners p = some r →
    ∀ j, footprint p r j → bytes j = a.u.bytes j

theorem refresh {a : Arena} {bytes : Heap} {tip : Nat}
    (valid : a.Valid) (forward : a.limit ≤ tip)
    (tail : ∀ j, tip ≤ j → bytes j = a.u.bytes j) (stable : Stable a bytes) :
    (alter a bytes tip).Valid ∧
      ∀ p (_member : p ∈ a.kept), (alter a bytes tip).u.read p = a.u.read p := by
  have fence := valid.fence.advance forward
  refine ⟨⟨NativeHeapGuard14.preserve valid.heap valid.heap.registry (fun _ _ => rfl) stable,
    ⟨fence.memory,fun j high => (tail j high).trans (fence.bytes j high),fence.bounds⟩,valid.exact⟩,?_⟩
  intro p mem
  obtain ⟨r,words,reg,read⟩ := valid.heap.live p mem
  have decoded := NativeHeapGuard14.read_frame read (stable p mem r reg)
  rw [NativeDomainOwners14.State.read_words,NativeDomainOwners14.State.read_words]
  simp [alter,NativeNormalize14.read,reg,decoded,read]

def seed (s : State) : State :=
  withArena s (alter s.arena (filled s.arena.u.bytes (start s)) (start s+216))

theorem seeded {s : State} {xs c loans gen x rows} (active : Active s xs c loans gen)
    (label : Label s.arena x rows) (small : s.arena.limit+512 < 2^63) :
    Active (seed s) xs c loans gen ∧ Label (seed s).arena x rows ∧
    Layout (seed s).arena.u.bytes (start s) blank ∧
    Carries s.arena (seed s).arena ∧ (seed s).arena.limit+128 < 2^63 := by
  obtain ⟨room,above,limit⟩ := available small
  have v := active.shared.storage.census
  have safe : Stable s.arena (filled s.arena.u.bytes (start s)) := by
    intro p mem r reg j hit
    obtain ⟨h,d⟩ := v.fence.bounds p mem r reg
    apply NativeJointStates14.outside
    unfold footprint at hit
    omega
  obtain ⟨valid,kept⟩ := refresh (tip := start s+216) v (by omega)
    (fun j high => NativeJointStates14.outside _ (.inr (by omega))) safe
  have step : Carries s.arena (seed s).arena :=
    ⟨valid,above.trans (Nat.le_add_right _ _),
      fun _ low => NativeJointStates14.outside _ (.inl (low.trans_le above)),
      fun _ mem => mem,fun _ mem _ reg => .inl ⟨mem,reg⟩⟩
  exact ⟨reattach active (NativeJointHeap14.extend active.shared step),
    ⟨label.resident,label.owner,(kept _ label.resident).trans label.value,label.normalized⟩,
    NativeJointStates14.made room _,step,limit⟩

theorem patch {s : State} {a : Arena} {bytes : Heap} {tip : Nat}
    (prior : s.arena.Valid) (base : Carries s.arena (seed s).arena)
    (above : s.arena.limit ≤ start s)
    (extended : Carries (seed s).arena a) (forward : a.limit ≤ tip)
    (edits : ∀ j, (j < start s+48 ∨ start s+72 ≤ j) → bytes j = a.u.bytes j) :
    Carries s.arena (alter a bytes tip) ∧
      ∀ p (_member : p ∈ a.kept), (alter a bytes tip).u.read p = a.u.read p := by
  have bound : start s+216 ≤ a.limit := extended.forward
  have safe : Stable a bytes := by
    intro p mem r reg j hit
    apply edits
    rcases extended.footprints p mem r reg with old | fresh
    · obtain ⟨h,d⟩ := prior.fence.bounds p old.1 r old.2
      unfold footprint at hit
      omega
    · have high : start s+216 ≤ j := fresh _ hit
      omega
  obtain ⟨v,kept⟩ := refresh extended.valid forward (fun j high => edits j (by omega)) safe
  have all := NativeJointHandoff14.compose base extended
  exact ⟨⟨v,all.forward.trans forward,fun j low => (edits j (by omega)).trans (all.bytes j low),
    all.oldOwners,all.footprints⟩,kept⟩

end RegexRel.SourceMatch.Trust.NativeJointGraphHeap14
