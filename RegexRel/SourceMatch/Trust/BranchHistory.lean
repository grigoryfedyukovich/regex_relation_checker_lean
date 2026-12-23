module
public import RegexRel.SourceMatch.Trust.BranchTrace
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchTrace
open NestedFrames (Trace Answer)
open ReleaseOrigins (keys)
open RustParserRecursive (Parsed)
variable {r l d r' l' d' start : Nat} {a b : Answer} {x y : Trace}

theorem Region.prior (h : Region r l d a x) (h' : Region r' l' d' b y)
    (parent : r' < start) (child : start ≤ r) (later : start ≤ l)
    (gap : ∀ k ∈ keys x.returns, stamp k < l') (next : start ≤ l') :
    Region r' start d' b (x.join y) := by
  have before : ∀ k ∈ keys x.returns, start ≤ stamp k := by
    intro k hk
    rcases h.low k hk with e|after
    · rw [e]; exact child
    · exact later.trans after
  refine ⟨(clean_join _ _).mpr ⟨h.clean,h'.clean⟩,?_,?_,fun t eq => next.trans (h'.room t eq),?_⟩
  · rw [keys_join,List.nodup_append]
    refine ⟨h.once,h'.once,?_⟩
    intro k hk j hj eq
    subst j
    have lower := before k hk
    have upper := gap k hk
    rcases h'.low k hj with a|a <;> omega
  · rw [keys_join]
    intro k hk
    rcases List.mem_append.mp hk with head|tail
    · exact .inr (before k head)
    · exact (h'.low k tail).imp_right (fun h => next.trans h)
  · intro t eq k hk
    rw [keys_join] at hk
    exact (List.mem_append.mp hk).elim
      (fun head => (gap k head).trans_le (h'.room t eq)) (h'.high t eq k)

theorem Region.prepend_ok {t : Parsed} (h : Region r l d (.ok t) x) (h' : Region r' l' d' b y)
    (parent : r' < start) (child : start ≤ r) (later : start ≤ l)
    (fits : 5*t.next+d ≤ l') : Region r' start d' b (x.join y) :=
  h.prior h' parent child later (fun k hk => (h.high t rfl k hk).trans_le fits)
    ((later.trans (h.room t rfl)).trans fits)

theorem Region.close (h : Region r l d a x) (e : ParserFrames.Event)
    (events : List RecursiveCleanup.Event) (parent : r' < start) (child : start ≤ r)
    (later : start ≤ l) (pos : stamp (FrameOwnership.key e) = r') (ok : Clean e)
    (move : ∀ t, b = .ok t → ∃ u, a = .ok u ∧ 5*u.next + d ≤ 5*t.next + d') :
    Region r' start d' b (x.join ⟨[e],events⟩) := by
  have before : ∀ k ∈ keys x.returns, start ≤ stamp k := by
    intro k hk
    rcases h.low k hk with e|after
    · rw [e]; exact child
    · exact later.trans after
  have space : ∀ t, b = .ok t → start ≤ 5*t.next + d' := by
    intro t ht
    obtain ⟨u,hu,gap⟩ := move t ht
    exact later.trans ((h.room u hu).trans gap)
  have last := single e events b r' start d' pos ok space
    (fun t ht => parent.trans_le (space t ht))
  have member : ∀ k ∈ keys [e], stamp k = r' := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    cases List.mem_singleton.mp (List.mem_filter.mp hv).1
    exact pos
  refine ⟨(clean_join _ _).mpr ⟨h.clean,last.clean⟩,?_,?_,space,?_⟩
  · rw [keys_join,List.nodup_append]
    refine ⟨h.once,last.once,?_⟩
    intro k hk j hj eq
    subst j
    have lower := before k hk
    rw [member k hj] at lower
    exact (Nat.not_le_of_gt parent) lower
  · rw [keys_join]
    intro k hk
    exact (List.mem_append.mp hk).elim (fun head => .inr (before k head)) (last.low k)
  · intro t ht k hk
    rw [keys_join] at hk
    obtain ⟨u,hu,gap⟩ := move t ht
    exact (List.mem_append.mp hk).elim (fun head => (h.high u hu k head).trans_le gap)
      (last.high t ht k)

theorem Region.seed (h : Region r l d a x) :
    Region r l d a (NestedFrames.seedTransfer.join x) := by
  refine ⟨(clean_join _ _).mpr ⟨?_,h.clean⟩,h.once,h.low,h.room,h.high⟩
  simp [CleanTrace,NestedFrames.seedTransfer]
end RegexRel.SourceMatch.Trust.BranchTrace
