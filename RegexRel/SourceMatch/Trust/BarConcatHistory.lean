module
public import RegexRel.SourceMatch.Trust.BarConcat
public import RegexRel.SourceMatch.Trust.BranchHistory
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchTrace
open NestedFrames (Trace Answer Attempt)
open BarConcat (stop closed)

/-- The endpoint condition is required only on a successful return. -/
def Post (cond : Nat → Prop) (a : Answer) :=
  ∀ t, a = .ok t → cond t.next

def Shows (root lo pad : Nat) (cond : Nat → Prop) (out : Attempt) :=
  ∀ a t, out = some (a,t) → Region root lo pad a t ∧ Post cond a

abbrev AnyEnd (_ : Nat) : Prop := True
abbrev AtomOK (i : Nat) := Shows (5*i+3) (5*i+4) 0 AnyEnd
abbrev RepeatOK (i : Nat) := Shows (5*i+2) (5*i+3) 0 AnyEnd
abbrev Seq (input : String) (call i : Nat) := Shows (5*call+1) (5*i+2) 2 (stop input)
abbrev Arms (input : String) (call i : Nat) := Shows (5*call) (5*i+2) 2 (closed input)
abbrev Alt (input : String) (i : Nat) := Shows (5*i) (5*i+1) 2 (closed input)

theorem absent {r l pad : Nat} {cond : Nat → Prop} : Shows r l pad cond none := by intro a log h; contradiction
theorem zero_error (r l pad : Nat) (cond : Nat → Prop) (e : MatchRelA4Unsupported.FrontendError) :
    Shows r l pad cond (some (.error e,⟨[],[]⟩)) := by
  intro a log h
  cases h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> simp [CleanTrace,ReleaseOrigins.keys,Post]

theorem combine {r l d r' l' d' start : Nat} {t : RustParserRecursive.Parsed}
    {x : Trace} {cond : Nat → Prop} {later : Attempt} (h : Region r l d (.ok t) x)
    (rest : Shows r' l' d' cond later)
    (parent : r' < start) (child : start ≤ r) (after : start ≤ l)
    (fits : 5*t.next+d ≤ l') :
    Shows r' start d' cond (NestedFrames.before x later) := by
  rcases later with _|⟨b,y⟩
  · exact absent
  · intro a z ran
    cases ran
    obtain ⟨last,post⟩ := rest b y rfl
    exact ⟨h.prepend_ok last parent child after fits,post⟩

theorem seeded {r l d : Nat} {cond : Nat → Prop} {out : Attempt} (h : Shows r l d cond out) :
    Shows r l d cond (NestedFrames.before NestedFrames.seedTransfer out) := by
  rcases out with _|⟨a,t⟩
  · exact absent
  · intro b u ran
    cases ran
    obtain ⟨ok,endAt⟩ := h a t rfl
    exact ⟨ok.seed,endAt⟩
end RegexRel.SourceMatch.Trust.BranchTrace
