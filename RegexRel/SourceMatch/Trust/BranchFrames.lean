module
public import RegexRel.SourceMatch.Trust.BarConcatHistory
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchTrace
open NestedFrames (Trace Answer Attempt)
open RustParserRecursive (Parsed)
open ParserFrames (Event)
variable {r l d r' l' d' : Nat} {cond : Nat → Prop} {a : Answer} {x : Trace}

theorem one {e : ParserFrames.Event} {events : List RecursiveCleanup.Event} {b : Answer}
    (pos : stamp (FrameOwnership.key e) = r) (ok : Clean e)
    (room : ∀ t, b = .ok t → l ≤ 5*t.next+d)
    (inside : ∀ t, b = .ok t → r < 5*t.next+d) (post : Post cond b) :
    Shows r l d cond (some (b,⟨[e],events⟩)) := by
  intro answer log ran
  cases ran
  exact ⟨single e events b r l d pos ok room inside,post⟩

theorem after {e : ParserFrames.Event} {events : List RecursiveCleanup.Event} {b : Answer}
    (old : Region r l d a x) (parent : r' < l') (child : l' ≤ r) (later : l' ≤ l)
    (pos : stamp (FrameOwnership.key e) = r') (ok : Clean e)
    (move : ∀ t, b = .ok t → ∃ u, a = .ok u ∧ 5*u.next + d ≤ 5*t.next + d')
    (post : Post cond b) :
    Shows r' l' d' cond (NestedFrames.before x (some (b,⟨[e],events⟩))) := by
  intro answer log ran
  cases ran
  exact ⟨old.close e events parent child later pos ok move,post⟩

theorem after_error {e : ParserFrames.Event} {events : List RecursiveCleanup.Event}
    {err : MatchRelA4Unsupported.FrontendError}
    (old : Region r l d a x) (parent : r' < l') (child : l' ≤ r) (later : l' ≤ l)
    (pos : stamp (FrameOwnership.key e) = r') (ok : Clean e) :
    Shows r' l' d' cond (NestedFrames.before x (some (.error err,⟨[e],events⟩))) :=
  after old parent child later pos ok (by intro _ h; contradiction) (by intro _ h; contradiction)

theorem shows_bind (input : Option α) (f : α → Attempt)
    (all : ∀ x, Shows r l d cond (f x)) : Shows r l d cond (input >>= f) := by
  cases input with
  | none => exact absent
  | some x => exact all x

theorem clean_other (e : ParserFrames.Event) (other : e.routine ≠ .atom) : Clean e :=
  fun h => False.elim (other h)
end RegexRel.SourceMatch.Trust.BranchTrace
