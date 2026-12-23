module
public import RegexRel.SourceMatch.Trust.NestedAlt
/-! At a sequence boundary only a bar, a closing parenthesis or the end
of the stream may remain. The bar is owned by the alternatives loop. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BarConcat
open RustParserRecursive (nextChar)
open RustParserStream (peek)
variable {mir : String}

def stop (text : String) (i : Nat) : Prop :=
  nextChar text i = none ∨ nextChar text i = some ')' ∨ nextChar text i = some '|'

def closed (text : String) (i : Nat) : Prop :=
  nextChar text i = none ∨ nextChar text i = some ')'

theorem no_bar (text : String) (i : Nat) (endSeq : stop text i)
    (no : nextChar text i ≠ some '|') : closed text i :=
  endSeq.elim Or.inl (fun h => Or.inr (h.resolve_right no))

theorem stop_iff (text : String) (i : Nat) :
    MatchRelB2MirGrammarCaptured.captured.stops text i = true ↔ stop text i := by
  rw [MatchRelB2MirGrammarCaptured.captured_grammar]
  unfold MatchRelB2MirGrammar.Grammar.stops stop
  cases read : nextChar text i with
  | none => simp
  | some c => simp [MatchRelB2MirGrammar.standard]; exact decide_eq_true_iff

theorem decision (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    let d := Concatenation.decision cur.lexical.parser.base.concat
      (CursorRoute.nextChar cur.program s.state i)
    (d = some 16 ∧ stop s.state.input i) ∨ (d = some 9 ∧ ¬stop s.state.input i) := by
  dsimp only
  rw [CursorRoute.character_exact cur s.state s.entries,
    Concatenation.admitted cur.lexical.parser.base.concatenated,Concatenation.decision_exact]
  split
  · exact .inl ⟨rfl,(stop_iff _ _).mp (by assumption)⟩
  · exact .inr ⟨rfl,mt (stop_iff _ _).mpr (by assumption)⟩

theorem available (text : String) (i : Nat) (call : ¬stop text i) :
    ∃ e, peek text i = some e ∧ e.character ≠ ')' ∧ e.character ≠ '|' := by
  unfold stop nextChar at call
  cases h : peek text i with
  | none => simp [h] at call
  | some e =>
    simp only [h,Option.map_some,Option.some.injEq] at call
    exact ⟨e,rfl,fun a => call (.inr (.inl a)),fun b => call (.inr (.inr b))⟩

theorem next_arm (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat)
    (bar : nextChar s.state.input i = some '|') :
    ∃ e blocks, CursorRoute.bump cur.program {s.state with pos := i} = some ⟨some e,i+1,blocks⟩ := by
  obtain ⟨e,h,_⟩ := Option.map_eq_some_iff.mp bar
  rw [CursorRoute.bump_exact cur s.state s.entries s.width i,h]
  exact ⟨_,_,rfl⟩
end RegexRel.SourceMatch.Trust.BarConcat
