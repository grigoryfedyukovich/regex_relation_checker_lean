module

public import RegexRel.MatchRelC2BuilderTraceLayouts
public import RegexRel.MatchRelC1NfaResourceLimits

@[expose] public section

namespace RegexRel.MatchRelC2FlatPatternSlots

open RustAstAdapter (Expr)
open RustNfaCompile (plan plans stateCost edgeCost SourceAdmissible)
open MatchRelC1NfaResource (PlanLayouts state_plan_suffices ArenaLayouts)

/-- Atoms for which Thompson construction uses exactly two States. -/
inductive Atom : Expr → Prop where
  | empty (span) : Atom (.empty span)
  | literal (ch span) : Atom (.literal ch span)
  | charSet (set span) : Atom (.charSet set span)
  | anchorStart (span) : Atom (.anchorStart span)
  | anchorEnd (span) : Atom (.anchorEnd span)

inductive Piece : Expr → Prop where
  | atom : Atom expr → Piece expr
  | repeated {body : Expr} {lower : Nat} {upper : Option Nat} {span : RustAstAdapter.Span} :
      Atom body → Piece (.repeat body lower upper span)

/-- The start of each element follows the previous element's end and
each occupies at least one byte of the input. -/
inductive OrderedPieces : Nat → List Expr → Prop where
  | nil : OrderedPieces start []
  | cons {start : Nat} {first : Expr} {tail : List Expr} :
      Piece first → start ≤ first.span.start → first.span.start < first.span.stop →
      OrderedPieces first.span.stop tail → OrderedPieces start (first :: tail)

inductive Flat : Expr → Prop where
  | single : Piece expr → Flat expr
  | concat : OrderedPieces 0 parts → Flat (.concat parts span)

def slotBound (byteLength repeatLimit : Nat) : Nat :=
  max 1 byteLength * (2 + 3 * max 1 repeatLimit)

private theorem atom_states {expr : Expr} (atom : Atom expr) (word : Nat) :
    (plan word expr).states = 2 := by
  cases atom <;> simp only [plan]

private theorem piece_states {expr : Expr} (piece : Piece expr) (word repeatLimit : Nat)
    (admitted : SourceAdmissible repeatLimit expr) :
    (plan word expr).states ≤ 2 + 3 * max 1 repeatLimit := by
  cases piece with
  | atom atom => rw [atom_states atom]; omega
  | @repeated body lower upper span atom =>
    change (plan repeatLimit (.repeat body lower upper span)).admitted = true at admitted
    have atomCost := atom_states atom word
    cases upper with
    | none =>
      simp only [plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
      simp only [plan, atomCost]
      have maxBound : max 1 lower ≤ max 1 repeatLimit := max_le_max (Nat.le_refl _) admitted.2
      have pos : 1 ≤ max 1 repeatLimit := Nat.le_max_left _ _
      omega
    | some upper =>
      simp only [plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
      simp only [plan, atomCost]
      have upperBound := admitted.2.2.trans (Nat.le_max_right 1 repeatLimit)
      omega

private theorem admitted_children {parts : List Expr} {span : RustAstAdapter.Span} {cap : Nat}
    (admitted : SourceAdmissible cap (.concat parts span)) :
    (plans cap parts).admitted = true := by
  cases parts with
  | nil => rw [plans]
  | cons first tail => exact (by simpa only [SourceAdmissible, plan] using admitted :
        (plans cap (first :: tail)).admitted = true)

private theorem pieces_states {start : Nat} {parts : List Expr}
    (pieces : OrderedPieces start parts) (word cap : Nat) (admitted : (plans cap parts).admitted = true) :
    (plans word parts).states ≤ parts.length * (2 + 3 * max 1 cap) := by
  induction pieces with
  | nil => simp [plans]
  | cons piece _ _ _ ih =>
    simp only [plans, Bool.and_eq_true] at admitted
    rw [plans, List.length_cons, Nat.succ_mul]
    simpa only [Nat.add_comm] using
      Nat.add_le_add (piece_states piece word cap admitted.1) (ih admitted.2)

private theorem pieces_bounded {start byteLength : Nat} {parts : List Expr}
    (pieces : OrderedPieces start parts) (room : start ≤ byteLength)
    (within : ∀ expr ∈ parts, expr.span.stop ≤ byteLength) :
    parts.length + start ≤ byteLength := by
  induction pieces with
  | nil => simpa using room
  | cons piece aligned positive _ ih =>
    have first := within _ List.mem_cons_self
    have rest := ih first (fun expr member => within expr (List.mem_cons_of_mem _ member))
    simp only [List.length_cons]
    omega

/-- The byte bound counts a flat piece once. The possibly much larger
expansion of each quantifier is controlled by the independent repeat bound. -/
theorem flat_states {expr : Expr} {input : String} {repeatLimit word : Nat}
    (shape : Flat expr) (spans : RustParserSound.AllSpans input expr)
    (admitted : SourceAdmissible repeatLimit expr) :
    stateCost word expr ≤ slotBound input.utf8ByteSize repeatLimit := by
  cases shape with
  | single one =>
    exact (piece_states one word repeatLimit admitted).trans
      (by simp [slotBound])
  | @concat parts span ordered =>
    cases parts with
    | nil =>
      unfold slotBound stateCost
      rw [plan]
      have pos : 1 ≤ max 1 input.utf8ByteSize := Nat.le_max_left _ _
      exact (Nat.le_add_right 2 _).trans (Nat.le_mul_of_pos_left _ pos)
    | cons first tail =>
      have childAligned : ∀ part ∈ first :: tail, part.span.stop ≤ input.utf8ByteSize := by
        intro part member
        have all := spans part ((RustSourceCandidates.mem_subexprs_concat ..).mpr
          (.inr ⟨part, member, RustSourceCandidates.root_mem_subexprs part⟩))
        exact all.2.1
      have count : (first :: tail).length ≤ input.utf8ByteSize := by
        simpa using pieces_bounded ordered (Nat.zero_le _) childAligned
      rw [stateCost, plan]
      exact (pieces_states ordered word repeatLimit (admitted_children admitted)).trans
        (Nat.mul_le_mul_right _ (count.trans (Nat.le_max_right _ _)))

theorem room_of_flat {expr : Expr} {input : String} {repeatLimit : Nat} {rs : RustNfaArena.Resources}
    (shape : Flat expr) (spans : RustParserSound.AllSpans input expr)
    (admitted : SourceAdmissible repeatLimit expr)
    (states : slotBound input.utf8ByteSize repeatLimit ≤ rs.stateSlots)
    (word : slotBound input.utf8ByteSize repeatLimit ≤ rs.wordMax)
    (edges : 2 * slotBound input.utf8ByteSize repeatLimit ≤ rs.edgeSlots) :
    MatchArena.Room rs expr := by
  have bound := flat_states (word := rs.wordMax) shape spans admitted
  exact ⟨bound.trans states, bound.trans word, (RustNfaCompile.uniform_edge_bound _ _).trans
    ((Nat.mul_le_mul_left 2 bound).trans edges)⟩

theorem parsed_flat_states {j : MatchConfig.Job} {c : MatchConfig.Checked}
    {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (shape : Flat z.expr) :
    stateCost j.rs.wordMax z.expr ≤ slotBound j.pattern.utf8ByteSize c.val.maxRepeat := by
  let policy := (MatchConfig.request j c).policy
  have accepted := (ParserSites.parse_ok policy j.pattern z).mp parsed
  have spans := RustParserSound.whole_spanned policy j.pattern z accepted
  have repeatPositive : 1 ≤ c.val.maxRepeat := c.property.2.2.1
  have admitted := RustParserSound.whole_admitted policy j.pattern c.val.maxRepeat
    repeatPositive (Nat.le_refl _) z accepted
  exact flat_states shape spans admitted

theorem parsed_flat_room {j : MatchConfig.Job} {c : MatchConfig.Checked}
    {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (shape : Flat z.expr)
    (states : slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.stateSlots)
    (word : slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.wordMax)
    (edges : 2 * slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.edgeSlots) :
    MatchArena.Room j.rs z.expr := by
  have bound := parsed_flat_states parsed shape
  exact ⟨bound.trans states, bound.trans word, (RustNfaCompile.uniform_edge_bound _ _).trans
    ((Nat.mul_le_mul_left 2 bound).trans edges)⟩

theorem parsed_flat_layouts {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (shape : Flat z.expr)
    (states : slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.stateSlots)
    (word : slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.wordMax)
    (edges : 2 * slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ j.rs.edgeSlots)
    (layout : slotBound j.pattern.utf8ByteSize c.val.maxRepeat ≤ 2^56) :
    ∃ (graph : RustNfaArena.Nfa)
      (finished : MatchRelC2Compile.Trace.Fragment j.rs),
      MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
        j.rs (RustParserAnchors.eraseAnchors z.expr) = some graph ∧
      MatchRelC2Compile.Trace.buildFrom MatchRelC2Compile.pinnedBuilder j.rs (.initial j.rs)
        (RustParserAnchors.eraseAnchors z.expr) = some finished ∧
      finished.graph = graph ∧
      ∀ snapshot ∈ finished.storage.history.snapshots, ArenaLayouts snapshot := by
  have room := parsed_flat_room parsed shape states word edges
  exact MatchRelC2Compile.Trace.configured_build_layouts size parsed room
    (state_plan_suffices ((parsed_flat_states parsed shape).trans layout))

end RegexRel.MatchRelC2FlatPatternSlots
