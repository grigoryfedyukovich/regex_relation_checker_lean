module
public import RegexRel.SourceMatch.Trust.BranchFrames
public import RegexRel.SourceMatch.Trust.NativeVectorFrames

/-! A successful repeat advances past its whole subtrace. On a bar,
the next sequence starts one scalar after the previous terminal
position, even if that sequence was empty. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchVectorCalls
open BranchTrace
open NestedFrames (Attempt Trace Branches Cat)
open NativeVectorFrames (catFinish altFinish cat branches)
open ParserReleases (canonical)
open RustAstAdapter (Expr)
open RustParserRecursive (nextChar)
open BarConcat (stop closed)
variable {mir : String}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def Sequences (input : String) (f : Cat) := ∀ call i parts, call ≤ i →
  BranchTrace.Seq input call i (f call i parts)
def Alternatives (input : String) (f : Branches) := ∀ call i first parts, call ≤ i →
  stop input i → Arms input call i (f call i first parts)

theorem end_seq (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) (inside : call ≤ i) (endAt : stop s.state.input i) :
    BranchTrace.Seq s.state.input call i (catFinish canonical cur s call i parts) := by
  simp only [catFinish,NativeVectorFrames.concatTree,CursorRoute.offset_exact cur s.state s.entries,
    Bind.bind,Option.bind_some]
  split <;> apply one <;> first
    | rfl
    | (apply clean_other; intro h; cases h)
    | (intro t ht; cases ht; exact endAt)
    | (intro t ht; cases ht; dsimp only; omega)

theorem end_alt (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr) (inside : call ≤ i) (endAt : closed s.state.input i) :
    Arms s.state.input call i (altFinish canonical cur s call i x parts) := by
  simp only [altFinish,CursorRoute.offset_exact cur s.state s.entries,Bind.bind,Option.bind_some]
  cases parts <;> apply one <;> first
    | rfl
    | (apply clean_other; intro h; cases h)
    | (intro t ht; cases ht; exact endAt)
    | (intro t ht; cases ht; dsimp only; omega)

theorem sequence (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (rep : Nat → Attempt) (rest : Cat)
    (repeatOK : ∀ i, ¬stop s.state.input i → RepeatOK i (rep i))
    (seq : Sequences s.state.input rest) : Sequences s.state.input (cat canonical cur s rep rest) := by
  intro call i parts inside
  rw [cat]
  dsimp only
  rcases BarConcat.decision cur s i with ⟨edge,endAt⟩|⟨edge,more⟩
  · rw [edge]
    exact end_seq cur s call i parts inside endAt
  · simp only [edge]
    rcases read : rep i with _|⟨e|tree,log⟩
    · exact absent
    · have old := (repeatOK i more _ _ read).1
      dsimp only
      split
      · apply after_error old <;> first | rfl | (apply clean_other; intro h; cases h) | omega
      · exact absent
    · have old := (repeatOK i more _ _ read).1
      have distance := old.room tree rfl
      dsimp only
      split
      · apply combine old (seq call tree.next _ (by omega)) <;> omega
      · exact absent

theorem tails (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (seq : Sequences s.state.input front)
    (more : Alternatives s.state.input rest) :
    Alternatives s.state.input (branches canonical cur s front rest) := by
  intro call i x parts inside stopped
  unfold branches
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed,CursorRoute.character_exact cur s.state s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : nextChar s.state.input i = some '|'
  · obtain ⟨e,blocks,seen⟩ := BarConcat.next_arm cur s i bar
    simp only [ite_eq_left bar,seen]
    rcases ran : front (i+1) (i+1) [] with _|⟨e|tree,log⟩
    · exact absent
    · have old := (seq _ _ _ le_rfl _ _ ran).1
      apply after_error old <;> first | rfl | (apply clean_other; intro h; cases h) | omega
    · obtain ⟨old,post⟩ := seq _ _ _ le_rfl _ _ ran
      have distance := old.room tree rfl
      apply combine old (more call tree.next _ _ (by omega) (post tree rfl)) <;> omega
  · rw [ite_eq_right bar]
    exact end_alt cur s call i x parts inside (BarConcat.no_bar _ _ stopped bar)

theorem alternate (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (seq : Sequences s.state.input front)
    (more : Alternatives s.state.input rest) (i : Nat) :
    Alt s.state.input i (NestedFrames.alternate canonical cur s front rest i) := by
  unfold NestedFrames.alternate
  apply shows_bind
  intro _
  rcases ran : front i i [] with _|⟨e|tree,log⟩
  · exact absent
  · have old := (seq _ _ _ le_rfl _ _ ran).1
    simp only [Bind.bind,Option.bind_some]
    split
    · apply after_error old <;> first | rfl | (apply clean_other; intro h; cases h) | omega
    · exact absent
  · obtain ⟨old,post⟩ := seq _ _ _ le_rfl _ _ ran
    have distance := old.room tree rfl
    simp only [Bind.bind,Option.bind_some]
    split
    · apply combine old (seeded (more i tree.next _ _ (by omega) (post tree rfl))) <;> omega
    · exact absent
end RegexRel.SourceMatch.Trust.BranchVectorCalls
