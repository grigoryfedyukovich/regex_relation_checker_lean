module

public import RegexRel.SourceMatch.Guarded

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)

namespace Nesting

structure State where
  position : ClassPosition := .outside
  escaped : Bool := false
  depth : Nat := 0
  top : Nat := 0

def initial : State := {}

def opening (position : ClassPosition) (escaped : Bool) (ch : Char) : Bool :=
  match position, escaped with
  | .outside, false => ch == '('
  | _, _ => false

/-- An escaped scalar clears the escape flag without processing delimiters. -/
def step (s : State) (ch : Char) : State :=
  if s.escaped then {s with escaped := false}
  else
    let next := {s with escaped := ch == '\\'}
    match s.position, ch with
    | .outside, '[' => {next with position := .opened}
    | .outside, '(' => {next with depth := s.depth + 1, top := max s.top (s.depth + 1)}
    | .outside, ')' => {next with depth := s.depth - 1}
    | .outside, _ => next
    | .opened, '^' => {next with position := .negated}
    | .inside, ']' => {next with position := .outside}
    | _, _ => {next with position := .inside}

def walk (s : State) (chars : List Char) : State :=
  chars.foldl step s

def limit : Nat := 128

def refusalAt (maximum offset : Nat) : FrontendError :=
  ⟨.unsupported, "group nesting exceeds the supported limit of " ++ toString maximum,
    ⟨offset, offset + 1⟩, some "reduce nested grouping"⟩

def refusal (offset : Nat) : FrontendError := refusalAt limit offset

/-- The early exit precedes both cursor creation and diagnostic production by
the recursive parser. Offsets count UTF-8 bytes, including skipped scalars. -/
def scanAt (maximum : Nat) (s : State) (offset : Nat) : List Char → Except FrontendError Unit
  | [] => .ok ()
  | ch :: rest =>
    if opening s.position s.escaped ch && s.depth == maximum then .error (refusalAt maximum offset)
    else scanAt maximum (step s ch) (offset + ch.utf8Size) rest

def scanFrom := scanAt limit

def scan (text : String) : Except FrontendError Unit :=
  scanFrom initial 0 text.toList

private theorem loop_eq (chars : List Char) (p : ClassPosition) (e : Bool) (d t : Nat) :
    (Id.run do
      let mut position := p
      let mut escaped := e
      let mut depth := d
      let mut top := t
      for ch in chars do
        if escaped then
          escaped := false
          continue
        escaped := ch == '\\'
        match position, ch with
        | .outside, '[' => position := .opened
        | .outside, '(' =>
          depth := depth + 1
          top := max top depth
        | .outside, ')' => depth := depth - 1
        | .outside, _ => pure ()
        | .opened, '^' => position := .negated
        | .inside, ']' => position := .outside
        | _, _ => position := .inside
      return top) = (walk ⟨p, e, d, t⟩ chars).top := by
  induction chars generalizing p e d t with
  | nil => rfl
  | cons ch rest ih =>
    have next :
        (if e = true then (ForInStep.yield (p, false, d, t))
         else
           match p, ch with
           | .outside, '[' => ForInStep.yield (.opened, ch == '\\', d, t)
           | .outside, '(' => ForInStep.yield (p, ch == '\\', d + 1, max t (d + 1))
           | .outside, ')' => ForInStep.yield (p, ch == '\\', d - 1, t)
           | .outside, _ => ForInStep.yield (p, ch == '\\', d, t)
           | .opened, '^' => ForInStep.yield (.negated, ch == '\\', d, t)
           | .inside, ']' => ForInStep.yield (.outside, ch == '\\', d, t)
           | _, _ => ForInStep.yield (.inside, ch == '\\', d, t)) =
        let u := step ⟨p, e, d, t⟩ ch
        ForInStep.yield (u.position, u.escaped, u.depth, u.top) := by
      cases e
      · simp only [step, Bool.false_eq_true, ↓reduceIte]
        split <;> first | rfl | (split <;> simp_all)
      · rfl
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure, walk, List.foldl_cons] at ih ⊢
    dsimp only [Id.run, bind, pure, Monad.toBind, Applicative.toPure, Id.instMonad] at ih ⊢
    erw [next]
    exact ih _ _ _ _

theorem deepest_eq (text : String) : deepest text = (walk initial text.toList).top :=
  loop_eq text.toList .outside false 0 0

theorem step_top (s : State) (ch : Char) : s.top ≤ (step s ch).top := by
  unfold step
  split
  · exact Nat.le_refl _
  · dsimp only
    split <;> first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

theorem step_depth_le_top (s : State) (ch : Char) (h : s.depth ≤ s.top) :
    (step s ch).depth ≤ (step s ch).top := by
  unfold step
  split
  · exact h
  · dsimp only
    split <;> first | exact h | exact Nat.le_max_right _ _ | exact Nat.le_trans (Nat.sub_le _ _) h

theorem walk_top (s : State) (chars : List Char) : s.top ≤ (walk s chars).top := by
  induction chars generalizing s with
  | nil => exact Nat.le_refl _
  | cons ch rest ih => exact Nat.le_trans (step_top s ch) (ih (step s ch))

theorem walk_depth_le_top (s : State) (chars : List Char) (h : s.depth ≤ s.top) :
    (walk s chars).depth ≤ (walk s chars).top := by
  induction chars generalizing s with
  | nil => exact h
  | cons ch rest ih => exact ih (step s ch) (step_depth_le_top s ch h)

theorem walk_append (s : State) (a b : List Char) :
    walk s (a ++ b) = walk (walk s a) b :=
  List.foldl_append

private theorem step_over (s : State) (ch : Char)
    (h : s.depth ≤ s.top) (ht : s.top ≤ limit) :
    (opening s.position s.escaped ch && s.depth == limit) = true ↔ limit < (step s ch).top := by
  unfold step
  split
  · rename_i escaped
    cases s.position <;> simp [escaped, opening, Nat.not_lt_of_ge ht]
  · rename_i escaped
    have clear := Bool.eq_false_iff.mpr escaped
    dsimp only
    split <;> simp_all [opening] <;> omega

theorem scanFrom_iff (s : State) (offset : Nat) (chars : List Char)
    (h : s.depth ≤ s.top) :
    (s.top ≤ limit ∧ scanFrom s offset chars = .ok ()) ↔ (walk s chars).top ≤ limit := by
  induction chars generalizing s offset with
  | nil => simp [scanFrom, scanAt, walk]
  | cons ch rest ih =>
    have monotone := walk_top s (ch :: rest)
    change (_ ∧ scanFrom s offset (ch :: rest) = _) ↔ (walk (step s ch) rest).top ≤ _
    by_cases ht : s.top ≤ limit
    · rw [scanFrom, scanAt]
      split
      · rename_i failed
        have over := (step_over s ch h ht).mp failed
        have after := walk_top (step s ch) rest
        simp
        omega
      · rename_i passed
        have fits : (step s ch).top ≤ limit := by
          exact Nat.le_of_not_gt (fun over => passed ((step_over s ch h ht).mpr over))
        simpa only [scanFrom, ht, fits, true_and] using
          ih (step s ch) (offset + ch.utf8Size) (step_depth_le_top s ch h)
    · simp only [ht, false_and, false_iff]
      exact fun fits => ht (Nat.le_trans monotone fits)

theorem scan_iff (text : String) : scan text = .ok () ↔ deepest text ≤ 128 := by
  rw [deepest_eq]
  have init : initial.top ≤ limit := by decide
  change scanFrom initial 0 text.toList = .ok () ↔ _
  have h := scanFrom_iff initial 0 text.toList (by decide)
  exact ⟨fun scanned => h.mp ⟨init, scanned⟩, fun fits => (h.mpr fits).2⟩

end Nesting

namespace Guarded

def parse (cfg : NativeConfig) (text : String) : Except FrontendError Parsed := do
  Nesting.scan text
  Parse.run cfg text

theorem parse_guarded (cfg : NativeConfig) (text : String) :
    parse cfg text =
      match Nesting.scan text with
      | .error refusal => .error refusal
      | .ok () => Parse.run cfg text := by
  unfold parse
  cases h : Nesting.scan text with
  | ok u => cases u; rfl
  | error _ => rfl

theorem nesting_refusal_first (cfg : NativeConfig) (text : String) {refusal : FrontendError}
    (h : Nesting.scan text = .error refusal) : parse cfg text = .error refusal := by
  rw [parse_guarded, h]

end Guarded
end RegexRel.SourceMatch
