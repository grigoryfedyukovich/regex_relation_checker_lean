module

public import RegexRel.RustDebugLexer
public import RegexRel.RustDebugAtomize
public import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Joined Debug text and canonical key recovery

The renderer produces one character stream with explicit spacing around
struct braces, field colons and commas. Adjacent word/number atoms also get
a separator, making the list codec total on arbitrary atom lists.

The decoder recovers the complete atom sequence and then uses Stage 28's
checked structural decoder. Character escape policy remains explicit.
Identifying this layout and ordering with compiled Rust formatting and
comparison is a separate source-refinement obligation.
-/

namespace RegexRel.RustDebugText

open RustDebugAtoms (Atom)
open RustDebugTokens (Punct)

def named : Atom → Bool
  | .word _ | .number _ => true
  | _ => false

def spaceAfter : Atom → Bool
  | .punct .lBrace | .punct .colon | .punct .comma => true
  | _ => false

def spaceBefore : Atom → Bool
  | .punct .lBrace | .punct .rBrace => true
  | _ => false

def needsSpace (left right : Atom) : Bool :=
  spaceAfter left || spaceBefore right || (named left && named right)

def gap (left right : Atom) : List Char :=
  if needsSpace left right then [' '] else []

def renderChars (policy : Scalar → Bool) : List Atom → List Char
  | [] => []
  | atom :: rest =>
      RustDebugAtoms.encode policy atom ++
        match rest with
        | [] => []
        | next :: _ => gap atom next ++ renderChars policy rest

theorem lexFuel_gap (fuel : Nat) (left right : Atom) (suffix : List Char) :
    RustDebugLexer.lexFuel fuel (gap left right ++ suffix) =
      RustDebugLexer.lexFuel fuel suffix := by
  unfold gap
  split
  · simpa only [List.cons_append, List.nil_append] using
      RustDebugLexer.lexFuel_space fuel suffix
  · rfl

theorem boundary_gap_renderChars (policy : Scalar → Bool) (left right : Atom)
    (rest : List Atom) :
    RustDebugLexer.Boundary left (gap left right ++ renderChars policy (right :: rest)) := by
  unfold gap
  split
  · simpa only [List.cons_append, List.nil_append] using
      RustDebugLexer.boundary_space left (renderChars policy (right :: rest))
  · rename_i h
    cases right with
    | word value =>
        cases left <;>
          simp_all [needsSpace, spaceAfter, spaceBefore, named, RustDebugLexer.Boundary]
    | number value =>
        cases left <;>
          simp_all [needsSpace, spaceAfter, spaceBefore, named, RustDebugLexer.Boundary]
    | punct value =>
        simp only [List.nil_append, renderChars]
        exact RustDebugLexer.boundary_punct left policy value _
    | character value =>
        simp only [List.nil_append, renderChars]
        exact RustDebugLexer.boundary_character left policy value _

theorem length_renderChars_ge (policy : Scalar → Bool) (atoms : List Atom) :
    atoms.length ≤ (renderChars policy atoms).length := by
  induction atoms with
  | nil => simp [renderChars]
  | cons atom rest ih =>
      have hpos : 0 < (RustDebugAtoms.encode policy atom).length :=
        RustDebugLexer.encode_length_pos policy atom
      cases rest with
      | nil =>
          simp only [renderChars, List.append_nil, List.length_cons, List.length_nil]
          omega
      | cons next tail =>
          simp only [renderChars, List.length_append, List.length_cons] at ih ⊢
          omega

theorem lexFuel_renderChars (policy : Scalar → Bool) (atoms : List Atom) :
    ∀ fuel, atoms.length ≤ fuel →
      RustDebugLexer.lexFuel fuel (renderChars policy atoms) = some atoms := by
  induction atoms with
  | nil =>
      intro fuel _
      exact RustDebugLexer.lexFuel_nil fuel
  | cons atom rest ih =>
      intro fuel h
      cases fuel with
      | zero => simp at h
      | succ fuel =>
          have hrest : rest.length ≤ fuel := by
            simp only [List.length_cons] at h
            omega
          cases rest with
          | nil =>
              change RustDebugLexer.lexFuel (fuel + 1)
                (RustDebugAtoms.encode policy atom ++ []) = some [atom]
              rw [RustDebugLexer.lexFuel_encode_append (fuel := fuel) (policy := policy)
                (atom := atom) (suffix := []) (RustDebugLexer.boundary_nil atom)]
              rw [RustDebugLexer.lexFuel_nil]
              rfl
          | cons next tail =>
              change RustDebugLexer.lexFuel (fuel + 1)
                (RustDebugAtoms.encode policy atom ++
                  (gap atom next ++ renderChars policy (next :: tail))) =
                    some (atom :: next :: tail)
              rw [RustDebugLexer.lexFuel_encode_append (fuel := fuel) (policy := policy)
                (atom := atom) (suffix := gap atom next ++ renderChars policy (next :: tail))
                (boundary_gap_renderChars policy atom next tail)]
              rw [lexFuel_gap, ih fuel hrest]
              rfl

def renderAtoms (policy : Scalar → Bool) (atoms : List Atom) : String :=
  String.ofList (renderChars policy atoms)

def lexAtoms (input : String) : Option (List Atom) :=
  RustDebugLexer.decodeCharList input.toList

@[simp] theorem lexAtoms_renderAtoms (policy : Scalar → Bool) (atoms : List Atom) :
    lexAtoms (renderAtoms policy atoms) = some atoms := by
  simpa [lexAtoms, renderAtoms, RustDebugLexer.decodeCharList] using
    lexFuel_renderChars policy atoms (renderChars policy atoms).length
      (length_renderChars_ge policy atoms)

theorem renderAtoms_eq_imp (leftPolicy rightPolicy : Scalar → Bool)
    {left right : List Atom}
    (h : renderAtoms leftPolicy left = renderAtoms rightPolicy right) : left = right := by
  have hlex := congrArg lexAtoms h
  simpa only [lexAtoms_renderAtoms, Option.some.injEq] using hlex

theorem renderAtoms_injective (policy : Scalar → Bool) :
    Function.Injective (renderAtoms policy) :=
  fun _ _ h => renderAtoms_eq_imp policy policy h

theorem renderAtoms_eq_iff (policy : Scalar → Bool) (left right : List Atom) :
    renderAtoms policy left = renderAtoms policy right ↔ left = right :=
  ⟨fun h => renderAtoms_injective policy h, congrArg (renderAtoms policy)⟩

open RustAstAdapter (Expr)
open RustSourceKey (key FaithfulOnKeys)

/-- A complete, span-cleared source key rendered as one String. -/
def render (policy : Scalar → Bool) (r : Expr) : String :=
  renderAtoms policy (RustDebugAtomize.atoms r)

/-- Lex the joined text, then check the structural grammar and adapter domains. -/
def decode (input : String) : Option Expr := do
  let atoms ← lexAtoms input
  RustDebugRestore.decode (atoms.map RustDebugAtoms.toToken)

@[simp] theorem render_key (policy : Scalar → Bool) (r : Expr) :
    render policy (key r) = render policy r := by
  simp [render]

/-- Every admitted source expression is recovered from the complete text. -/
@[simp] theorem decode_render (policy : Scalar → Bool) (r : Expr) :
    decode (render policy r) = some (key r) := by
  simp [decode, render]

/-- Even different residual Unicode policies cannot create a key collision. -/
theorem render_eq_imp (leftPolicy rightPolicy : Scalar → Bool)
    {left right : Expr}
    (h : render leftPolicy left = render rightPolicy right) : key left = key right := by
  have hdecode := congrArg decode h
  simpa only [decode_render, Option.some.injEq] using hdecode

theorem render_eq_iff_key_eq (policy : Scalar → Bool) (left right : Expr) :
    render policy left = render policy right ↔ key left = key right := by
  constructor
  · exact fun h => render_eq_imp policy policy h
  · intro h
    simpa only [render_key] using congrArg (render policy) h

/-- Discharge the canonical-key faithfulness premise for joined Lean text. -/
theorem render_faithful (policy : Scalar → Bool) : FaithfulOnKeys (render policy) := by
  intro left right h
  simpa only [RustSourceKey.key_idempotent] using
    (render_eq_iff_key_eq policy (key left) (key right)).mp h

theorem rendered_equal_erase (leftPolicy rightPolicy : Scalar → Bool)
    {left right : Expr} (h : render leftPolicy left = render rightPolicy right) :
    left.erase = right.erase :=
  RustSourceKey.key_eq_erase (render_eq_imp leftPolicy rightPolicy h)

theorem rendered_equal_denote (leftPolicy rightPolicy : Scalar → Bool)
    {left right : Expr} (h : render leftPolicy left = render rightPolicy right) :
    left.denote = right.denote :=
  RustSourceKey.key_eq_denote (render_eq_imp leftPolicy rightPolicy h)

theorem rendered_equal_score (leftPolicy rightPolicy : Scalar → Bool) (scoreCap : Nat)
    {left right : Expr} (h : render leftPolicy left = render rightPolicy right) :
    RustSourceScore.exprSize scoreCap left = RustSourceScore.exprSize scoreCap right :=
  RustSourceScore.exprSize_key_eq scoreCap (render_eq_imp leftPolicy rightPolicy h)

def sameRenderedKey (policy : Scalar → Bool) (left right : Expr) : Bool :=
  decide (render policy left = render policy right)

theorem sameRenderedKey_eq_sameKey (policy : Scalar → Bool) (left right : Expr) :
    sameRenderedKey policy left right = RustSourceKey.sameKey left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameRenderedKey, decide_eq_true_eq, render_eq_iff_key_eq,
    RustSourceKey.sameKey_iff]

/-- Enumeration independence for the concrete Lean String order. Refinement
of this order to Rust UTF-8 string comparison remains a separate obligation. -/
theorem text_rank_permutation (policy : Scalar → Bool) (scoreCap : Nat)
    (xs ys : List Expr) (hkeys : (xs.map key).Nodup) (hp : xs.Perm ys) :
    RustSourceSelection.rank scoreCap (render policy) xs =
      RustSourceSelection.rank scoreCap (render policy) ys :=
  RustSourceSelection.rank_permutation scoreCap (render policy)
    (render_faithful policy) xs ys hkeys hp

theorem text_select_eq_source_order (policy : Scalar → Bool) (scoreCap : Nat)
    (left right : Expr) (requested : Nat) :
    RustSourceSelection.select scoreCap (render policy) left right requested =
      ((RustSourceSelection.rank scoreCap (render policy)
        (RustSourceCandidates.sharedCandidates scoreCap left right)).filter
          (RustSourceCandidates.rootAllowed left right)).take
            (min requested CegarAgreement.markerCapacity) :=
  RustSourceSelection.select_eq_source_order scoreCap (render policy)
    (render_faithful policy) left right requested

end RegexRel.RustDebugText
