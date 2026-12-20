module

public import RegexRel.SourceMatch.ParseClassification

/-!
# Recursive parser termination

Make the zero case an arbitrary family of return values. The proof checks
each edge at which the grammar invokes a recursive continuation. Every
such continuation has positive remaining depth, even on malformed input.
The argument compares complete payloads before erasure to a raw failure.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open ParserSites (Layer Result layer atomStep concatStep branchesStep altStep groupAt repeatAt forget)
open RustParserRecursive (nextChar Parsed Sequence)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (Address)
open MatchRelB2MirCaptured (captured)

def unroll (zero : Layer) (p : Policy) (s : String) : Nat → Layer
  | 0 => zero
  | fuel + 1 =>
    let prev := unroll zero p s fuel
    ⟨atomStep p s prev.alt, concatStep p s prev.leaf prev.cat,
      branchesStep s prev.cat prev.branches, altStep s prev.cat prev.branches⟩

def SafeCalls {α : Type} (s : String) (cost fuel : Nat)
    (actual defaultPhase : Nat → Result α) : Prop :=
  ∀ i, i ≤ s.toList.length → 3 * (s.toList.length - i) + cost ≤ fuel → actual i = defaultPhase i

theorem after_read {s : String} {i : Nat} {c : Char} (read : nextChar s i = some c) :
    i + 1 ≤ s.toList.length := by
  obtain ⟨entry, seen, _⟩ := Option.map_eq_some_iff.mp read
  exact (RustParserStream.bump_success _ _ _ seen).2.1

theorem after_piece {p : Policy} {s : String} {fuel i : Nat} {x : Parsed}
    {body : RustAstAdapter.Expr} {next : Nat}
    (atom : (layer p s fuel).leaf i = .ok x)
    (piece : repeatAt p s x.expr x.next = .ok (body, next)) :
    i < next ∧ next ≤ s.toList.length := by
  have read := (ParserSites.layer_eq p s fuel).1 i
  rw [atom] at read
  obtain ⟨forward, inside⟩ := (RustParserRecursive.phases_progress p s fuel).1 i x read.symm
  have repeatRead := ParserSites.repeat_eq p s x.expr x.next
  rw [piece] at repeatRead
  rcases RustParserRepeat.parse_repeat_contract p s x.expr x.next body next repeatRead.symm with
    ⟨_, _, rfl⟩ | ⟨bounds, scanned, _, _, rfl, _, _, _⟩
  · exact ⟨forward, inside⟩
  · obtain ⟨progress, endIn⟩ := RustParserRepeat.quantifier_progress _ _ _ _ scanned
    exact ⟨forward.trans progress, endIn⟩

theorem after_concat {p : Policy} {s : String} {fuel i : Nat} {x : Sequence}
    (pos : i ≤ s.toList.length) (cat : (layer p s fuel).cat i = .ok x) :
    i ≤ x.next ∧ x.next ≤ s.toList.length := by
  have read := (ParserSites.layer_eq p s fuel).2.1 i
  rw [cat] at read
  obtain ⟨forward, inside, _⟩ := (RustParserRecursive.phases_progress p s fuel).2.1 i x pos read.symm
  exact ⟨forward, inside⟩

/-- The cost counts a call to the current phase plus all further calls
possible without consuming another scalar. A group consumes its opening
before re-entering alternation. -/
theorem safe_calls (zero : Layer) (p : Policy) (s : String) (fuel : Nat) :
    SafeCalls s 1 fuel (unroll zero p s fuel).leaf (layer p s fuel).leaf ∧
    SafeCalls s 2 fuel (unroll zero p s fuel).cat (layer p s fuel).cat ∧
    SafeCalls s 2 fuel (unroll zero p s fuel).branches (layer p s fuel).branches ∧
    SafeCalls s 3 fuel (unroll zero p s fuel).alt (layer p s fuel).alt := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i pos enough <;> omega
  | succ n ih =>
    obtain ⟨atom, cat, tail, alt⟩ := ih
    rw [unroll, layer]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i pos enough
    · simp only [atomStep]
      split
      · rfl
      next h =>
        have bound := after_read h
        rw [groupAt, groupAt, alt (i + 1) bound (by omega)]
      · rfl
    · simp only [concatStep]
      split
      · rfl
      · rw [atom i pos (by omega)]
        cases item : (layer p s n).leaf i with
        | error _ => rfl
        | ok x =>
          simp only [bind, Except.bind]
          cases rep : repeatAt p s x.expr x.next with
          | error _ => rfl
          | ok out =>
            obtain ⟨body, next⟩ := out
            obtain ⟨forward, inside⟩ := after_piece item rep
            simp only
            rw [cat next inside (by omega)]
    · simp only [branchesStep]
      split
      next bar =>
        have bound := after_read bar
        rw [cat (i + 1) bound (by omega)]
        cases out : (layer p s n).cat (i + 1) with
        | error _ => rfl
        | ok x =>
          obtain ⟨forward, inside⟩ := after_concat bound out
          simp only [bind, Except.bind]
          rw [tail x.next inside (by omega)]
      · rfl
    · simp only [altStep]
      rw [cat i pos (by omega)]
      cases out : (layer p s n).cat i with
      | error _ => rfl
      | ok x =>
        obtain ⟨forward, inside⟩ := after_concat pos out
        simp only [bind, Except.bind]
        rw [tail x.next inside (by omega)]

theorem layer_exact (a : Address) (p : Policy) (s : String) (fuel : Nat) :
    MatchRelB2MirEndpoint.layer a p s fuel = layer p s fuel := by
  rw [MatchRelB2MirEndpoint.layer_exact, MatchRelB2MirClassRefine.layer_exact,
    MatchRelB2MirEscapeRefine.layer_exact, MatchRelB2MirCountRefine.combined_layer_exact,
    MatchRelB2MirAtomRefine.captured_layer, MatchRelB2MirGrammarRefine.grammar_layer_exact]

theorem unroll_more (p : Policy) (s : String) (n extra : Nat) :
    unroll (layer p s extra) p s n = layer p s (extra + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unroll, ih, Nat.add_succ, layer]

/-- Any extra rounds and any replacement of the base callbacks have the
same result as the pinned call, including the precise diagnostic. -/
theorem full_alt_saturated (a : Address) (cfg : NativeConfig) (pattern : String)
    (zero : Layer) (fuel : Nat) (enough : 3 * pattern.toList.length + 3 ≤ fuel) :
    (unroll zero cfg.policy pattern fuel).alt 0 =
      MatchRelB2MirEndpoint.fullAlt a (captured.new pattern cfg.policy) := by
  let n := 3 * pattern.toList.length + 3
  have stable (m : Nat) (h : n ≤ m) :
      (layer cfg.policy pattern m).alt 0 = (layer cfg.policy pattern n).alt 0 := by
    have agree := (safe_calls (layer cfg.policy pattern (m - n)) cfg.policy pattern n).2.2.2
      0 (Nat.zero_le _) (by simp [n])
    rw [unroll_more, Nat.sub_add_cancel h] at agree
    exact agree
  change _ = (MatchRelB2MirEndpoint.layer a cfg.policy pattern (6 * (pattern.toList.length + 1))).alt 0
  rw [(safe_calls zero cfg.policy pattern fuel).2.2.2 0 (Nat.zero_le _) (by simpa using enough),
    layer_exact, stable fuel enough, stable (6 * (pattern.toList.length + 1)) (by unfold n; omega)]

end RegexRel.SourceMatch.Parse
