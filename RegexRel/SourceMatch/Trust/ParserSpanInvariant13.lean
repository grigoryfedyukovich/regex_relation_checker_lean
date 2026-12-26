module

public import RegexRel.RustParserRecursive

/-! The Rust concat/alt callers derive the ending byte from the last
expression's span, whereas the recursive model derives it from the
remaining cursor. These are not interchangeable for arbitrary supplied
expressions. This invariant proves their equivalence on successful model
runs, including the empty branch, escape, class, repeat, and group cases. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserSpanInvariant13

open RustAstAdapter (Expr Span)
open RustParserStream (currentOffset sourceSpan)
open RustParserRecursive
open RegexSourceLanguage (Policy)

theorem with_span (e : Expr) (s : Span) : (e.withSpan s).span = s := by
  cases e <;> rfl

theorem escape_extent (p : Policy) (input : String) (cursor : Nat) (out : Parsed)
    (ran : escapeNode p input cursor = .ok out) :
    out.expr.span = sourceSpan input cursor out.next := by
  unfold escapeNode at ran
  split at ran
  · contradiction
  next value span next classified =>
    obtain rfl := (Except.ok.inj ran).symm
    have h := (RustParserLeaves.leaf_parser_contracts p input (cursor+1) false
      ⟨.literal value, span, next⟩ classified).2.1
    simpa [Expr.span] using h
  next set span next classified =>
    obtain rfl := (Except.ok.inj ran).symm
    have h := (RustParserLeaves.leaf_parser_contracts p input (cursor+1) false
      ⟨.charSet set, span, next⟩ classified).2.1
    simpa [Expr.span] using h

theorem leaf_extent (p : Policy) (input : String) (cursor : Nat) (ch : Char) (out : Parsed)
    (ran : leafNode p input cursor ch = .ok out) :
    out.expr.span = sourceSpan input cursor out.next := by
  unfold leafNode at ran
  split at ran
  · unfold classNode at ran
    split at ran
    · contradiction
    · obtain rfl := (Except.ok.inj ran).symm; rfl
  · obtain rfl := (Except.ok.inj ran).symm; rfl
  · exact escape_extent p input cursor out ran
  · obtain rfl := (Except.ok.inj ran).symm; rfl
  · obtain rfl := (Except.ok.inj ran).symm; rfl
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at ran
    · obtain rfl := (Except.ok.inj ran).symm; rfl
    · contradiction

theorem repeat_extent (p : Policy) (input : String) (start cursor : Nat) (body out : Expr) (next : Nat)
    (prior : body.span = sourceSpan input start cursor)
    (ran : RustParserRepeat.parseRepeat p input body cursor = .ok (out,next)) :
    out.span = sourceSpan input start next := by
  rcases RustParserRepeat.parse_repeat_contract p input body cursor out next ran with
    ⟨_, rfl, rfl⟩ | ⟨bounds, _, _, rfl, rfl, _, _, _⟩
  · exact prior
  · change Span.mk body.span.start (currentOffset input bounds.next) = _
    rw [prior]; rfl

/-- The value returned by last/map/unwrap_or in either native caller. -/
def lastEnd (otherwise : Nat) (xs : List Expr) : Nat :=
  (xs.getLast?.map (fun x => x.span.stop)).getD otherwise

/-- Empty sequences preserve the offset; nonempty sequences obtain the
ending byte from their final child. -/
def End (input : String) (start : Nat) (out : Sequence) : Prop :=
  lastEnd (currentOffset input start) out.expressions = currentOffset input out.next

/-- Concatenation additionally establishes its first child's starting
byte, needed when the single-child node is returned unchanged. -/
def Begin (input : String) (start : Nat) (out : Sequence) : Prop :=
  ∀ e, out.expressions.head? = some e → e.span.start = currentOffset input start

theorem cons_end (input : String) (start mid next : Nat) (x : Expr) (xs : List Expr)
    (first : x.span.stop = currentOffset input mid)
    (tail : lastEnd (currentOffset input mid) xs = currentOffset input next) :
    lastEnd (currentOffset input start) (x::xs) = currentOffset input next := by
  cases xs with
  | nil => simpa [lastEnd, first] using tail
  | cons y ys =>
    simp only [lastEnd, List.getLast?_cons_cons] at *
    cases h : (y::ys).getLast? with
    | none => simp at h
    | some z => simpa [h] using tail

theorem concat_extent (input : String) (start : Nat) (xs : Sequence)
    (begins : Begin input start xs) (ends : End input start xs) :
    (concatNode input start xs.next xs.expressions).span = sourceSpan input start xs.next := by
  rcases xs with ⟨pieces,next⟩
  cases pieces with
  | nil =>
    simp [End,lastEnd] at ends
    simp [concatNode,Expr.span,sourceSpan,ends]
  | cons x xs =>
    cases xs with
    | nil =>
      have h := begins x rfl
      have e : x.span.stop = currentOffset input next := by simpa [End,lastEnd] using ends
      change x.span = sourceSpan input start next
      generalize hs : x.span = extent at h e ⊢
      cases extent
      exact Span.mk.injEq _ _ _ _ |>.mpr ⟨h,e⟩
    | cons y ys => rfl

theorem alt_extent (input : String) (start mid : Nat) (first : Expr) (tail : Sequence)
    (begins : first.span = sourceSpan input start mid) (ends : End input mid tail) :
    (altNode input start tail.next first tail.expressions).span = sourceSpan input start tail.next := by
  rcases tail with ⟨xs,next⟩
  cases xs with
  | nil => simp [End,lastEnd] at ends; simp [altNode,begins,sourceSpan,ends]
  | cons x xs => rfl

def AtomSpan (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, atom p input fuel cursor = .ok out →
    out.expr.span = sourceSpan input cursor out.next

def ConcatSpan (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, concatenating p input fuel cursor = .ok out →
    Begin input cursor out ∧ End input cursor out

def TailSpan (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, alternatives p input fuel cursor = .ok out → End input cursor out

def AltSpan (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, alternating p input fuel cursor = .ok out →
    out.expr.span = sourceSpan input cursor out.next

theorem phases_extent (p : Policy) (input : String) (fuel : Nat) :
    AtomSpan p input fuel ∧ ConcatSpan p input fuel ∧ TailSpan p input fuel ∧ AltSpan p input fuel := by
  induction fuel with
  | zero => simp [AtomSpan,ConcatSpan,TailSpan,AltSpan,atom,concatenating,alternatives,alternating]
  | succ fuel all =>
    obtain ⟨atoms,concats,tails,alts⟩ := all
    refine ⟨?_,?_,?_,?_⟩
    · intro cursor out ran
      rw [atom] at ran
      split at ran
      · contradiction
      next found =>
        split at ran
        · contradiction
        · cases grouped : alternating p input fuel (cursor+1) with
          | error reason => simp [grouped,bind,Except.bind] at ran
          | ok inner =>
            simp only [grouped,bind,Except.bind] at ran
            split at ran
            · simp only [pure,Except.pure,Except.ok.injEq] at ran
              subst out
              exact with_span _ _
            · contradiction
      next ch _ seen => exact leaf_extent p input cursor ch out ran
    · intro cursor out ran
      rw [concatenating] at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm
        constructor
        · intro e h; contradiction
        · rfl
      · cases one : atom p input fuel cursor with
        | error reason => simp [one,bind,Except.bind] at ran
        | ok first =>
          simp only [one,bind,Except.bind] at ran
          have firstSpan := atoms cursor first one
          cases adjusted : RustParserRepeat.parseRepeat p input first.expr first.next with
          | error reason => simp [adjusted] at ran
          | ok both =>
            obtain ⟨x,next⟩ := both
            simp only [adjusted] at ran
            have xSpan := repeat_extent p input cursor first.next first.expr x next firstSpan adjusted
            cases remaining : concatenating p input fuel next with
            | error reason => simp [remaining] at ran
            | ok later =>
              simp only [remaining,pure,Except.pure,Except.ok.injEq] at ran
              subst out
              refine ⟨?_,?_⟩
              · intro e h; simp at h; subst e; rw [xSpan]; rfl
              · exact cons_end input cursor next later.next x later.expressions
                  (congrArg Span.stop xSpan) (concats next later remaining).2
    · intro cursor out ran
      rw [alternatives] at ran
      split at ran
      · cases branch : concatenating p input fuel (cursor+1) with
        | error reason => simp [branch,bind,Except.bind] at ran
        | ok first =>
          simp only [branch,bind,Except.bind] at ran
          have h := concats (cursor+1) first branch
          have fs := concat_extent input (cursor+1) first h.1 h.2
          cases finishing : alternatives p input fuel first.next with
          | error reason => simp [finishing] at ran
          | ok later =>
            simp only [finishing,pure,Except.pure,Except.ok.injEq] at ran
            subst out
            exact cons_end input cursor first.next later.next _ later.expressions
              (congrArg Span.stop fs) (tails first.next later finishing)
      · obtain rfl := (Except.ok.inj ran).symm; rfl
    · intro cursor out ran
      rw [alternating] at ran
      cases branch : concatenating p input fuel cursor with
      | error reason => simp [branch,bind,Except.bind] at ran
      | ok first =>
        simp only [branch,bind,Except.bind] at ran
        have h := concats cursor first branch
        cases finishing : alternatives p input fuel first.next with
        | error reason => simp [finishing] at ran
        | ok later =>
          simp only [finishing,pure,Except.pure,Except.ok.injEq] at ran
          subst out
          exact alt_extent input cursor first.next _ later
            (concat_extent input cursor first h.1 h.2) (tails first.next later finishing)

end RegexRel.SourceMatch.Trust.ParserSpanInvariant13
