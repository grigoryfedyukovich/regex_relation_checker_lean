module
public import RegexRel.SourceMatch.Trust.BranchCallKeys
public import RegexRel.SourceMatch.Trust.NestedAlt

/-! Number the five nested calls at one scalar in caller-to-child order.
The index is used for separation, never to decide which PC returned. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchTrace
open NestedFrames (Trace Answer)
open ParserReleases (Routine)
open BranchCallKeys (Key terminal)
open ReleaseOrigins (keys)
open ParserFrames (Event)

def Clean (e : ParserFrames.Event) : Prop :=
  e.routine = .atom → e.pc ≠ 6 ∧ e.pc ≠ 49 ∧ e.pc ≠ 68

def CleanTrace (t : Trace) := ∀ e ∈ t.returns, Clean e

def ordinal : Routine → Nat
  | .alternate => 0
  | .concat => 1
  | .repeat => 2
  | .atom => 3
  | .characterClass => 4
  | .inner => 5

def stamp (key : Key) := 5 * key.2 + ordinal key.1

theorem keys_join (x y : Trace) :
    keys (x.join y).returns = keys x.returns ++ keys y.returns := by
  simp [keys,Trace.join]

theorem clean_join (x y : Trace) :
    CleanTrace (x.join y) ↔ CleanTrace x ∧ CleanTrace y := by
  simp only [CleanTrace,Trace.join,List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩,
    fun ⟨a,b⟩ e he => he.elim (a e) (b e)⟩

/-- A partially evaluated vector retains its original call cursor even
when its unvisited children all begin strictly to its right. -/
structure Region (root lo pad : Nat) (answer : Answer) (log : Trace) : Prop where
  clean : CleanTrace log
  once : (keys log.returns).Nodup
  low : ∀ k ∈ keys log.returns, stamp k = root ∨ lo ≤ stamp k
  room : ∀ t, answer = .ok t → lo ≤ 5*t.next + pad
  high : ∀ t, answer = .ok t → ∀ k ∈ keys log.returns, stamp k < 5*t.next + pad

theorem single (e : ParserFrames.Event) (events : List RecursiveCleanup.Event) (a : Answer)
    (root lo pad : Nat) (pos : stamp (FrameOwnership.key e) = root)
    (ok : Clean e) (space : ∀ t, a = .ok t → lo ≤ 5*t.next + pad)
    (inside : ∀ t, a = .ok t → root < 5*t.next + pad) :
    Region root lo pad a ⟨[e],events⟩ := by
  have here : ∀ k ∈ keys [e], stamp k = root := by
    intro k hk
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hk
    cases List.mem_singleton.mp (List.mem_filter.mp h).1
    exact pos
  refine ⟨?_,?_,fun k h => .inl (here k h),space,fun t ht k he => by rw [here k he]; exact inside t ht⟩
  · intro x hx
    cases List.mem_singleton.mp hx
    exact ok
  · cases flag : terminal e <;> simp [keys,flag]

theorem failed (e : ParserFrames.Event) (events : List RecursiveCleanup.Event)
    (err : MatchRelA4Unsupported.FrontendError) (root lo pad : Nat)
    (pos : stamp (FrameOwnership.key e) = root) (ok : Clean e) :
    Region root lo pad (.error err) ⟨[e],events⟩ :=
  single _ _ _ _ _ _ pos ok (by intro t ht; contradiction) (by intro t ht; contradiction)
end RegexRel.SourceMatch.Trust.BranchTrace
