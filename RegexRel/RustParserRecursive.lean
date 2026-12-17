module

public import RegexRel.RustParserClass
public import RegexRel.RustParserRepeat

@[expose] public section

namespace RegexRel.RustParserRecursive

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open RustParserLeaves (Failure)
open RustParserStream (peek peekN sourceSpan)

structure Parsed where
  expr : Expr
  next : Nat

structure Sequence where
  expressions : List Expr
  next : Nat

def nextChar (input : String) (cursor : Nat) : Option Char :=
  (peek input cursor).map RustParserStream.Entry.character

def stopsConcat (input : String) (cursor : Nat) : Bool :=
  match nextChar input cursor with
  | none | some ')' | some '|' => true
  | _ => false

def concatNode (input : String) (start stop : Nat) : List Expr → Expr
  | [] => .empty (sourceSpan input start start)
  | [single] => single
  | pieces => .concat pieces (sourceSpan input start stop)

def altNode (input : String) (start stop : Nat) (first : Expr) : List Expr → Expr
  | [] => first
  | later => .alt (first :: later) (sourceSpan input start stop)

def escapeNode (policy : Policy) (input : String) (slash : Nat) : Except Failure Parsed :=
  match ran : RustParserLeaves.parseEscape policy false input (slash + 1) with
  | .error reason => .error reason
  | .ok ⟨.literal value, span, next⟩ => .ok ⟨.literal (RustDebugChar.ofChar value) span, next⟩
  | .ok ⟨.charSet set, span, next⟩ =>
    let admitted := RustParserLeaves.parsed_escape_set_fits policy false input (slash + 1) set span next ran
    let shape := (RustCharsetAlphabet.encode_class_correct policy.alphabet set admitted).2.1
    let checked : RustAstAdapter.CheckedSet := ⟨RustCharsetAlphabet.encodeClass policy.alphabet set,
      shape.wellFormed, shape.separated⟩
    .ok ⟨.charSet checked span, next⟩

def classNode (policy : Policy) (input : String) (start : Nat) : Except Failure Parsed :=
  match ran : RustParserClass.parseClass policy input start with
  | .error reason => .error reason
  | .ok (ranges, next) =>
    let proof := RustParserClass.parsed_class_uses_the_initial_caret policy input start ranges next ran
    let shape : RustIntervals.Normalized ranges := by
      obtain ⟨_, _, _, _, normal, _⟩ := proof
      exact normal
    .ok ⟨.charSet ⟨ranges, shape.wellFormed, shape.separated⟩ (sourceSpan input start next), next⟩

def dotNode (policy : Policy) (span : Span) : Expr :=
  let valid := (RustCharsetAlphabet.dot_contract policy.alphabet policy.dotMatchesNewline).2.1
  .charSet ⟨RustCharsetAlphabet.dotIntervals policy.alphabet policy.dotMatchesNewline,
    valid.wellFormed, valid.separated⟩ span

def leafNode (policy : Policy) (input : String) (cursor : Nat) (ch : Char) : Except Failure Parsed :=
  let span := sourceSpan input cursor (cursor + 1)
  match ch with
  | '[' => classNode policy input cursor
  | '.' => .ok ⟨dotNode policy span, cursor + 1⟩
  | '\\' => escapeNode policy input cursor
  | '^' => .ok ⟨.anchorStart span, cursor + 1⟩
  | '$' => .ok ⟨.anchorEnd span, cursor + 1⟩
  | '*' | '+' | '?' | '{' => .error ⟨.missingAtom, span⟩
  | ')' => .error ⟨.unmatchedGroup, span⟩
  | other =>
    if RegexSourceLanguage.acceptsChar policy other then
      .ok ⟨.literal (RustDebugChar.ofChar other) span, cursor + 1⟩
    else .error ⟨.nonAlphabetLiteral, span⟩

def fuelRefusal (input : String) (cursor : Nat) : Failure :=
  ⟨.missingAtom, sourceSpan input cursor cursor⟩

mutual
  def atom (policy : Policy) (input : String) : Nat → Nat → Except Failure Parsed
    | 0, cursor => .error (fuelRefusal input cursor)
    | fuel + 1, cursor =>
      match nextChar input cursor with
      | none => .error (fuelRefusal input cursor)
      | some '(' =>
        if nextChar input (cursor + 1) = some '?' then
          .error ⟨.groupPrefix, sourceSpan input cursor (cursor + 2)⟩
        else do
          let inner ← alternating policy input fuel (cursor + 1)
          if nextChar input inner.next = some ')' then
            let next := inner.next + 1
            pure ⟨inner.expr.withSpan (sourceSpan input cursor next), next⟩
          else throw ⟨.unmatchedGroup, sourceSpan input cursor inner.next⟩
      | some ch => leafNode policy input cursor ch

  def concatenating (policy : Policy) (input : String) : Nat → Nat → Except Failure Sequence
    | 0, cursor => .error (fuelRefusal input cursor)
    | fuel + 1, cursor =>
      if stopsConcat input cursor then .ok ⟨[], cursor⟩
      else do
        let first ← atom policy input fuel cursor
        let (repeated, next) ← RustParserRepeat.parseRepeat policy input first.expr first.next
        let later ← concatenating policy input fuel next
        pure ⟨repeated :: later.expressions, later.next⟩

  def alternatives (policy : Policy) (input : String) : Nat → Nat → Except Failure Sequence
    | 0, cursor => .error (fuelRefusal input cursor)
    | fuel + 1, cursor =>
      if nextChar input cursor = some '|' then do
        let branch ← concatenating policy input fuel (cursor + 1)
        let later ← alternatives policy input fuel branch.next
        pure ⟨concatNode input (cursor + 1) branch.next branch.expressions :: later.expressions, later.next⟩
      else .ok ⟨[], cursor⟩

  def alternating (policy : Policy) (input : String) : Nat → Nat → Except Failure Parsed
    | 0, cursor => .error (fuelRefusal input cursor)
    | fuel + 1, cursor => do
      let first ← concatenating policy input fuel cursor
      let later ← alternatives policy input fuel first.next
      pure ⟨altNode input cursor later.next (concatNode input cursor first.next first.expressions)
        later.expressions, later.next⟩
end

def wholeRun (policy : Policy) (input : String) : Except Failure Parsed := do
  let parsed ← alternating policy input (6 * (input.toList.length + 1)) 0
  if nextChar input parsed.next = none then pure parsed
  else throw ⟨.unmatchedGroup, sourceSpan input parsed.next (parsed.next + 1)⟩

theorem leaf_consumes (policy : Policy) (input : String) (cursor : Nat) (ch : Char) (result : Parsed)
    (observed : nextChar input cursor = some ch) (ran : leafNode policy input cursor ch = .ok result) :
    cursor < result.next ∧ result.next ≤ input.toList.length := by
  obtain ⟨entry, read, _⟩ := Option.map_eq_some_iff.mp observed
  have room := (RustParserStream.bump_success input cursor entry read).2.1
  unfold leafNode at ran
  split at ran
  · unfold classNode at ran
    split at ran
    · contradiction
    next actual ranges next classified =>
      obtain rfl := (Except.ok.inj ran).symm
      obtain ⟨entries, _, later, fit, _, _⟩ :=
        RustParserClass.parsed_class_uses_the_initial_caret policy input cursor ranges next classified
      exact ⟨by dsimp at later ⊢; split at later <;> omega, fit⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, room⟩
  · unfold escapeNode at ran
    split at ran
    · contradiction
    next actual value span next classified =>
      obtain rfl := (Except.ok.inj ran).symm
      have correct := RustParserLeaves.leaf_parser_contracts policy input (cursor + 1) false
        ⟨.literal value, span, next⟩ classified
      have escapeRead : ∃ escaped, peek input (cursor + 1) = some escaped := by
        cases readCode : peek input (cursor + 1) with
        | none => simp [RustParserLeaves.parseEscape, readCode] at classified
        | some escaped => exact ⟨escaped, rfl⟩
      obtain ⟨escapeChar, readCode⟩ := escapeRead
      have room2 := (RustParserStream.bump_success input (cursor + 1) escapeChar readCode).2.1
      have nextAt : next = cursor + 1 + 1 := correct.1
      exact ⟨by change cursor < next; omega, by change next ≤ _; omega⟩
    next actual set span next classified =>
      obtain rfl := (Except.ok.inj ran).symm
      have correct := RustParserLeaves.leaf_parser_contracts policy input (cursor + 1) false
        ⟨.charSet set, span, next⟩ classified
      have escapeRead : ∃ escaped, peek input (cursor + 1) = some escaped := by
        cases readCode : peek input (cursor + 1) with
        | none => simp [RustParserLeaves.parseEscape, readCode] at classified
        | some escaped => exact ⟨escaped, rfl⟩
      obtain ⟨escapeChar, readCode⟩ := escapeRead
      have room2 := (RustParserStream.bump_success input (cursor + 1) escapeChar readCode).2.1
      have nextAt : next = cursor + 1 + 1 := correct.1
      exact ⟨by change cursor < next; omega, by change next ≤ _; omega⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, room⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, room⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at ran
    · obtain rfl := (Except.ok.inj ran).symm
      exact ⟨Nat.lt_succ_self _, room⟩
    · contradiction

theorem peek_boundary_exact (input : String) (cursor : Nat) : nextChar input cursor = none ↔
    input.toList.length ≤ cursor := by
  rw [nextChar, Option.map_eq_none_iff, RustParserStream.end_of_input]

private theorem peek_char_fits (input : String) {cursor : Nat} {ch : Char}
    (observed : nextChar input cursor = some ch) : cursor < input.toList.length := by
  obtain ⟨entry, read, _⟩ := Option.map_eq_some_iff.mp observed
  exact (RustParserStream.bump_success input cursor entry read).2.1

private theorem repeat_cursor (policy : Policy) (input : String) (body : Expr) (cursor next : Nat)
    (out : Expr) (room : cursor ≤ input.toList.length)
    (ran : RustParserRepeat.parseRepeat policy input body cursor = .ok (out, next)) :
    cursor ≤ next ∧ next ≤ input.toList.length := by
  rcases RustParserRepeat.parse_repeat_contract policy input body cursor out next ran with
    ⟨_, _, rfl⟩ | ⟨bounds, quantifier, _, _, rfl, _, _, _⟩
  · exact ⟨le_rfl, room⟩
  · obtain ⟨advances, within⟩ := RustParserRepeat.quantifier_progress policy input cursor bounds quantifier
    exact ⟨advances.le, within⟩

def AtomProgress (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor read, atom policy input fuel cursor = .ok read →
    cursor < read.next ∧ read.next ≤ input.toList.length

def ConcatProgress (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor result, cursor ≤ input.toList.length → concatenating policy input fuel cursor = .ok result →
    cursor ≤ result.next ∧ result.next ≤ input.toList.length ∧ stopsConcat input result.next = true

def TailProgress (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor result, cursor ≤ input.toList.length →
    stopsConcat input cursor = true → alternatives policy input fuel cursor = .ok result →
    cursor ≤ result.next ∧ result.next ≤ input.toList.length ∧
    (nextChar input result.next = none ∨ nextChar input result.next = some ')')

def AltProgress (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor read, cursor ≤ input.toList.length → alternating policy input fuel cursor = .ok read →
    cursor ≤ read.next ∧ read.next ≤ input.toList.length ∧
    (nextChar input read.next = none ∨ nextChar input read.next = some ')')

theorem phases_progress (policy : Policy) (input : String) (fuel : Nat) :
    AtomProgress policy input fuel ∧ ConcatProgress policy input fuel ∧
      TailProgress policy input fuel ∧ AltProgress policy input fuel := by
  induction fuel with
  | zero => simp [AtomProgress, ConcatProgress, TailProgress, AltProgress,
      atom, concatenating, alternatives, alternating]
  | succ fuel all =>
    obtain ⟨atoms, concats, tails, alts⟩ := all
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cursor result accepted
      rw [atom] at accepted
      split at accepted
      · contradiction
      next found =>
        have room := peek_char_fits input found
        split at accepted
        · contradiction
        · cases grouped : alternating policy input fuel (cursor + 1) with
          | error reason => simp [grouped, bind, Except.bind] at accepted
          | ok inner =>
            simp only [grouped, bind, Except.bind] at accepted
            split at accepted
            next close =>
              simp only [pure, Except.pure, Except.ok.injEq] at accepted
              subst result
              have entered := alts (cursor + 1) inner room grouped
              have ending := peek_char_fits input close
              exact ⟨by change cursor < inner.next + 1; omega, ending⟩
            · contradiction
      next ch _ seen => exact leaf_consumes policy input cursor ch result seen accepted
    · intro cursor result room accepted
      rw [concatenating] at accepted
      split at accepted
      next boundary =>
        obtain rfl := (Except.ok.inj accepted).symm
        exact ⟨le_rfl, room, boundary⟩
      · cases one : atom policy input fuel cursor with
        | error reason => simp [one, bind, Except.bind] at accepted
        | ok first =>
          simp only [one, bind, Except.bind] at accepted
          have firstStep := atoms cursor first one
          cases adjusted : RustParserRepeat.parseRepeat policy input first.expr first.next with
          | error reason => simp [adjusted] at accepted
          | ok both =>
            obtain ⟨repeated, next⟩ := both
            simp only [adjusted] at accepted
            have bound := repeat_cursor policy input first.expr first.next next repeated firstStep.2 adjusted
            cases remaining : concatenating policy input fuel next with
            | error reason => simp [remaining] at accepted
            | ok later =>
              simp only [remaining, pure, Except.pure, Except.ok.injEq] at accepted
              subst result
              obtain ⟨more, safe, boundary⟩ := concats next later bound.2 remaining
              exact ⟨firstStep.1.le.trans (bound.1.trans more), safe, boundary⟩
    · intro cursor result room atBoundary accepted
      rw [alternatives] at accepted
      split at accepted
      next bar =>
        have enter := peek_char_fits input bar
        cases branch : concatenating policy input fuel (cursor + 1) with
        | error reason => simp [branch, bind, Except.bind] at accepted
        | ok first =>
          simp only [branch, bind, Except.bind] at accepted
          obtain ⟨starts, within, stopped⟩ := concats (cursor + 1) first enter branch
          cases finishing : alternatives policy input fuel first.next with
          | error reason => simp [finishing] at accepted
          | ok later =>
            simp only [finishing, pure, Except.pure, Except.ok.injEq] at accepted
            subst result
            obtain ⟨advance, safe, delimiter⟩ := tails first.next later within stopped finishing
            exact ⟨(Nat.le_succ _).trans (starts.trans advance), safe, delimiter⟩
      next noBar =>
        obtain rfl := (Except.ok.inj accepted).symm
        exact ⟨le_rfl, room, by
          unfold stopsConcat at atBoundary
          split at atBoundary <;> simp_all⟩
    · intro cursor result room accepted
      rw [alternating] at accepted
      cases branch : concatenating policy input fuel cursor with
      | error reason => simp [branch, bind, Except.bind] at accepted
      | ok first =>
        simp only [branch, bind, Except.bind] at accepted
        obtain ⟨starts, within, stopped⟩ := concats cursor first room branch
        cases finishing : alternatives policy input fuel first.next with
        | error reason => simp [finishing] at accepted
        | ok later =>
          simp only [finishing, pure, Except.pure, Except.ok.injEq] at accepted
          subst result
          obtain ⟨advance, safe, delimiter⟩ := tails first.next later within stopped finishing
          exact ⟨starts.trans advance, safe, delimiter⟩

theorem parse_recursive_correct (policy : Policy) (input : String) (read : Parsed)
    (parsed : wholeRun policy input = .ok read) :
    read.next = input.toList.length ∧
    read.expr.erase.denote RustAstAdapter.Atom.spec = read.expr.denote := by
  unfold wholeRun at parsed
  cases ran : alternating policy input (6 * (input.toList.length + 1)) 0 with
  | error reason => simp [ran, bind, Except.bind] at parsed
  | ok first =>
    simp only [ran, bind, Except.bind] at parsed
    split at parsed
    next ready =>
      simp only [pure, Except.pure, Except.ok.injEq] at parsed
      subst read
      have left := (peek_boundary_exact input first.next).mp ready
      have right := ((phases_progress policy input (6 * (input.toList.length + 1))).2.2.2
        0 first (Nat.zero_le _) ran).2.1
      exact ⟨Nat.le_antisymm right left, RustAstAdapter.Expr.erase_denote first.expr⟩
    · contradiction

theorem concat_node_denotes (input : String) (start stop : Nat) (pieces : List Expr) :
    (concatNode input start stop pieces).denote = PublicAst.concatLanguages (pieces.map Expr.denote) := by
  cases pieces with
  | nil => simp [concatNode, Expr.denote, PublicAst.concatLanguages]
  | cons first later =>
    cases later with
    | nil => simp [concatNode, PublicAst.concatLanguages]
    | cons second rest => simp [concatNode, Expr.denote]

theorem alt_node_denotes (input : String) (start stop : Nat) (first : Expr) (later : List Expr) :
    (altNode input start stop first later).denote =
      PublicAst.unionLanguages ((first :: later).map Expr.denote) := by
  cases later with
  | nil => simp [altNode, PublicAst.unionLanguages]
  | cons second rest => simp [altNode, Expr.denote]

theorem precedence_denotation (policy : Policy) (input : String) (fuel cursor : Nat) (result : Parsed)
    (parsed : alternating policy input (fuel + 1) cursor = .ok result) :
    ∃ first later, concatenating policy input fuel cursor = .ok first ∧
      alternatives policy input fuel first.next = .ok later ∧
      result.expr.denote =
        PublicAst.concatLanguages (first.expressions.map Expr.denote) +
          PublicAst.unionLanguages (later.expressions.map Expr.denote) := by
  rw [alternating] at parsed
  cases began : concatenating policy input fuel cursor with
  | error reason => simp [began, bind, Except.bind] at parsed
  | ok first =>
    simp only [began, bind, Except.bind] at parsed
    cases finished : alternatives policy input fuel first.next with
    | error reason => simp [finished] at parsed
    | ok later =>
      simp only [finished, pure, Except.pure, Except.ok.injEq] at parsed
      subst result
      refine ⟨first, later, rfl, finished, ?_⟩
      rw [alt_node_denotes]
      simp only [List.map_cons, PublicAst.unionLanguages, concat_node_denotes]

theorem plain_group_erasure (policy : Policy) (input : String) (fuel cursor : Nat) (inner : Parsed)
    (opens : nextChar input cursor = some '(') (plain : nextChar input (cursor + 1) ≠ some '?')
    (inside : alternating policy input fuel (cursor + 1) = .ok inner)
    (closes : nextChar input inner.next = some ')') :
    atom policy input (fuel + 1) cursor =
      .ok ⟨inner.expr.withSpan (sourceSpan input cursor (inner.next + 1)), inner.next + 1⟩ ∧
    (inner.expr.withSpan (sourceSpan input cursor (inner.next + 1))).denote = inner.expr.denote := by
  exact ⟨by simp [atom, opens, plain, inside, closes, bind, pure, Except.bind, Except.pure],
    RustAstAdapter.Expr.denote_withSpan _ _⟩

/-- Calls on the same suffix must move to a lower parser phase. Calls that
consume at least one scalar may enter any phase. Four phase indices fit in
the stride used by the whole-input runner. -/
def phaseRank (length cursor level : Nat) : Nat := 6 * (length - cursor) + level

theorem phase_progress (length start next level laterLevel : Nat)
    (bounded : next ≤ length) (levelFits : laterLevel < 6)
    (advance : start < next ∨ start = next ∧ laterLevel < level) :
    phaseRank length next laterLevel < phaseRank length start level := by
  unfold phaseRank
  omega

namespace Controls

def ascii : Policy := ⟨.ascii, false, 1000, 2 ^ 32 - 1⟩

theorem groups_and_alternation :
    (wholeRun ascii "(a|)b+").isOk = true ∧ (wholeRun ascii "|").isOk = true ∧
    (wholeRun ascii "a)").isOk = false ∧ (wholeRun ascii "(a").isOk = false ∧
    (wholeRun ascii "(?:a)").isOk = false := by decide +kernel

end Controls

end RegexRel.RustParserRecursive
