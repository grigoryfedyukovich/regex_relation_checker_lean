module
public import RegexRel.SourceMatch.Trust.BranchClassCalls
public import RegexRel.SourceMatch.Trust.BranchGroupSpans
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchAtomCalls
open NestedFrames (Answer Trace Attempt)
open ParserFrames (Image Event)
open LeafFrames (cursor selector)
open ParserReleases (canonical)
open BranchTrace
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
variable {mir : String}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def Local (i : Nat) (out : Attempt) := ∀ a t, out = some (a,t) →
  ∃ e, t.returns = [e] ∧ e.routine = .atom ∧ e.pos = i ∧ Clean e

theorem record (i pc : Nat) (out : Option ParserReleases.Returned)
    (safe : pc ≠ 6 ∧ pc ≠ 49 ∧ pc ≠ 68) : Local i (LeafFrames.record i pc out) := by
  intro a t h
  obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact ⟨_,rfl,rfl,rfl,fun _ => safe⟩

theorem local_bind (i : Nat) (x : Option α) (k : α → Attempt) (h : ∀ v, Local i (k v)) :
    Local i (x >>= k) := by
  cases x with
  | none => intro a t he; contradiction
  | some v => exact h v

theorem local_call (i : Nat) (out : Attempt) (oneEvent : Local i out)
    (advance : ∀ tree log, out = some (.ok tree,log) → i < tree.next) : AtomOK i out := by
  intro a t h
  obtain ⟨e,only,kind,pos,clean⟩ := oneEvent a t h
  cases t with
  | mk es events =>
    dsimp only at only
    subst es
    refine ⟨single _ _ _ _ _ _ ?_ clean ?_ ?_,fun _ _ => trivial⟩
    · simp [FrameOwnership.key,stamp,kind,pos,ordinal]
    · intro tree ht; subst a; have := advance tree _ h; omega
    · intro tree ht; subst a; have := advance tree _ h; omega

theorem targets (im : Image mir) (c : Char) :
    ((selector im).select.target c = 16 → c = '[') ∧
    ((selector im).select.target c = 10 → c = ')') := by
  rw [LeafFrames.selector_exact im]
  by_cases h₁ : c = '('
  · subst c; decide
  by_cases h₂ : c = '['
  · subst c; decide
  by_cases h₃ : c = '.'
  · subst c; decide
  by_cases h₄ : c = '\\'
  · subst c; decide
  by_cases h₅ : c = '^'
  · subst c; decide
  by_cases h₆ : c = '$'
  · subst c; decide
  by_cases h₇ : c = '*'
  · subst c; decide
  by_cases h₈ : c = '+'
  · subst c; decide
  by_cases h₉ : c = '?'
  · subst c; decide
  by_cases h₁₀ : c = '{'
  · subst c; decide
  by_cases h₁₁ : c = ')'
  · subst c; decide
  simp [Atom.canonical, Atom.Table.target, Atom.lookup, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]

theorem dispatch (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (e : RustParserStream.Entry) (next : Nat) (notClose : e.character ≠ ')') :
    Local i (LeafFrames.dispatch canonical im a p s i e next) := by
  unfold LeafFrames.dispatch
  apply local_bind
  intro _
  apply local_bind
  intro span
  split
  · have at69 : (cursor im).lexical.parser.routes.atomSpan = 69 := by
      rw [(cursor im).lexical.parser.expected]; rfl
    simp only [LeafFrames.literal,at69]
    apply local_bind
    intro _
    apply local_bind
    intro _
    exact record _ _ _ (by decide)
  · exact False.elim (notClose ((targets im e.character).2 (by assumption)))
  · unfold LeafFrames.localError
    apply local_bind
    intro _
    exact record _ _ _ (by decide)
  · exact record _ _ _ (by decide)
  · exact record _ _ _ (by decide)
  · unfold LeafFrames.escape
    apply local_bind
    intro _
    exact record _ _ _ (by decide)
  · exact record _ _ _ (by decide)
  · intro _ _ h; contradiction

theorem finish_group (im : Image mir) (s : ClassRoute.Ready) (i : Nat) (tree : Parsed)
    (log : Trace) (prior : Region (5*(i+1)) (5*(i+1)+1) 2 (.ok tree) log)
    (endAt : BarConcat.closed s.state.input tree.next) :
    AtomOK i (NestedFrames.before log (NestedFrames.groupEnd canonical im s i tree)) := by
  rw [NestedFrames.groupEnd,LeafFrames.selector_exact,Atom.group_end_exact,ParserSites.groupEnd]
  rcases endAt with eof|closed
  · have no : RustParserStream.peek s.state.input tree.next = none := Option.map_eq_none_iff.mp eof
    simp only [eof,reduceCtorEq,ite_false]
    cases returned : FaultReturn.beforeDefault im.faults _ with
    | none => exact absent
    | some e =>
      simp only [Bind.bind,Option.bind_some,no]
      apply after_error prior <;> first | rfl | (simp [Clean]; done) | omega
  · rw [if_pos closed]
    apply after (r' := 5*i+3) (l' := 5*i+4) prior (by omega) (by omega) (by omega) rfl (by simp [Clean])
    · intro t h
      cases h
      exact ⟨tree,rfl,by dsimp only; omega⟩
    · exact fun _ _ => trivial

theorem group (im : Image mir) (s : ClassRoute.Ready) (alt : Nat → Attempt)
    (checked : ∀ i, Alt s.state.input i (alt i)) (i : Nat) :
    AtomOK i (NestedFrames.group canonical im s alt i) := by
  unfold NestedFrames.group
  dsimp only
  split
  · unfold LeafFrames.localError
    apply shows_bind
    intro e
    apply one <;> first | rfl | (simp [Clean]; done) | (intro _ h; contradiction)
  · rcases ran : alt (i+1) with _|⟨err|tree,log⟩
    · exact absent
    · have old := (checked _ _ _ ran).1
      simp only [Bind.bind,Option.bind_some]
      split
      · apply after_error old <;> first | rfl | (simp [Clean]; done) | omega
      · exact absent
    · obtain ⟨old,post⟩ := checked _ _ _ ran
      simp only [Bind.bind,Option.bind_some]
      split
      · exact finish_group im s i tree log old (post tree rfl)
      · exact absent
  · exact absent

theorem atom (decoded : ParserReleases.decode mir = some canonical)
    (im : Image mir) (cl : ClassCleanup.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Attempt) (checked : ∀ i, Alt s.state.input i (alt i))
    (i : Nat) (called : ¬BarConcat.stop s.state.input i)
    (advance : ∀ tree log, NestedFrames.atom canonical im a p s
      (ClassFrames.run canonical cl a p s) alt i = some (.ok tree,log) → i < tree.next) :
    AtomOK i (NestedFrames.atom canonical im a p s (ClassFrames.run canonical cl a p s) alt i) := by
  obtain ⟨e,read,nc,_⟩ := BarConcat.available _ _ called
  simp only [NestedFrames.atom,CursorRoute.bump_exact (cursor im) s.state s.entries s.width,
    read,LeafFrames.start_edge,ite_true] at advance ⊢
  by_cases cls : (selector im).select.target e.character = 16
  · rw [if_pos cls]
    have opener : nextChar s.state.input i = some '[' := by
      rw [nextChar,read,Option.map_some,(targets im e.character).1 cls]
    exact BranchClassCalls.forwarded decoded im cl a p s i opener
  rw [if_neg cls] at advance ⊢
  by_cases gr : (selector im).select.target e.character = 17
  · rw [if_pos gr]
    exact group im s alt checked i
  rw [if_neg gr] at advance ⊢
  exact local_call i _ (dispatch im a p s i e _ nc) advance
end RegexRel.SourceMatch.Trust.BranchAtomCalls
