module

public import RegexRel.RustParserRecursive

@[expose] public section

namespace RegexRel.RustParserAnchors

open RustAstAdapter (Expr Span)
open RustSourceCandidates (subexprs)
open RustParserRecursive (Parsed wholeRun)
open RegexSourceLanguage (Policy)

inductive AnchorErrorKind where
  | start | finish | nested
  deriving DecidableEq

structure AnchorError where
  kind : AnchorErrorKind
  span : Span
  deriving DecidableEq

def isAnchor : Expr → Bool
  | .anchorStart _ | .anchorEnd _ => true
  | _ => false

def AnchorFree (expr : Expr) : Prop :=
  ∀ node ∈ subexprs expr, isAnchor node = false

def nested (expr : Expr) : Option AnchorError :=
  ((subexprs expr).find? isAnchor).map (fun found => ⟨.nested, found.span⟩)

theorem nested_none (expr : Expr) : nested expr = none ↔ AnchorFree expr := by
  rw [nested, Option.map_eq_none_iff, List.find?_eq_none]
  simp [AnchorFree, Bool.not_eq_true]

def checkPart (length : Nat) (item : Expr × Nat) : Option AnchorError :=
  match item.1 with
  | .anchorStart span => if item.2 = 0 then none else some ⟨.start, span⟩
  | .anchorEnd span => if item.2 + 1 = length then none else some ⟨.finish, span⟩
  | expr => nested expr

def PartAdmitted (length : Nat) (item : Expr × Nat) : Prop :=
  match item.1 with
  | .anchorStart _ => item.2 = 0
  | .anchorEnd _ => item.2 + 1 = length
  | expr => AnchorFree expr

theorem part_exact (length : Nat) (item : Expr × Nat) :
    checkPart length item = none ↔ PartAdmitted length item := by
  obtain ⟨expr, index⟩ := item
  cases expr with
  | anchorStart span => by_cases first : index = 0 <;> simp [checkPart, PartAdmitted, first]
  | anchorEnd span => by_cases last : index + 1 = length <;> simp [checkPart, PartAdmitted, last]
  | _ => exact nested_none _

/-- The raw parser has already erased plain groups. Validation follows its
outer AST constructor and checks every inner node in source preorder. -/
def validateAnchors : Expr → Option AnchorError
  | .anchorStart _ | .anchorEnd _ => none
  | .concat pieces _ => pieces.zipIdx.findSome? (checkPart pieces.length)
  | expr => nested expr

def Admitted : Expr → Prop
  | .anchorStart _ | .anchorEnd _ => True
  | .concat pieces _ => ∀ item ∈ pieces.zipIdx, PartAdmitted pieces.length item
  | expr => AnchorFree expr

theorem validate_exact (expr : Expr) : validateAnchors expr = none ↔ Admitted expr := by
  cases expr with
  | anchorStart _ | anchorEnd _ => simp [validateAnchors, Admitted]
  | concat parts _ =>
    simp only [validateAnchors, Admitted, List.findSome?_eq_none_iff, part_exact]
  | _ => exact nested_none _

def eraseAnchors : Expr → Expr
  | .anchorStart span | .anchorEnd span => .empty span
  | .concat parts span => .concat (parts.map eraseAnchors) span
  | .alt branches span => .alt (branches.map eraseAnchors) span
  | .repeat body lo hi span => .repeat (eraseAnchors body) lo hi span
  | expr => expr

theorem erasure_denotes (expr : Expr) : (eraseAnchors expr).denote = expr.denote := by
  induction expr using Expr.rec
    (motive_2 := fun expressions => (expressions.map eraseAnchors).map Expr.denote = expressions.map Expr.denote) with
  | empty _ | literal _ _ | charSet _ _ => simp only [eraseAnchors]
  | anchorStart _ | anchorEnd _ => simp [eraseAnchors, Expr.denote]
  | concat parts span ih => simpa only [eraseAnchors, Expr.denote] using congrArg PublicAst.concatLanguages ih
  | alt branches span ih => simpa only [eraseAnchors, Expr.denote] using congrArg PublicAst.unionLanguages ih
  | «repeat» body lo hi span ih => cases hi <;> simp only [eraseAnchors, Expr.denote, ih]
  | nil => rfl
  | cons first later ihFirst ihLater => simp only [List.map_cons, ihFirst, ihLater]

theorem admitted_anchor_erasure (expr : Expr) (accepted : validateAnchors expr = none) :
    Admitted expr ∧ (eraseAnchors expr).denote = expr.denote :=
  ⟨(validate_exact expr).mp accepted, erasure_denotes expr⟩

def checkedWhole (policy : Policy) (input : String) : Except RustParserLeaves.Failure Parsed := do
  let parsed ← wholeRun policy input
  match validateAnchors parsed.expr with
  | none => pure parsed
  | some err => throw ⟨.anchorPosition, err.span⟩

theorem checked_whole_contract (policy : Policy) (input : String) (result : Parsed)
    (ran : checkedWhole policy input = .ok result) :
    result.next = input.toList.length ∧ Admitted result.expr ∧
    (eraseAnchors result.expr).denote = result.expr.denote := by
  unfold checkedWhole at ran
  cases parsed : wholeRun policy input with
  | error failure => simp [parsed, bind, Except.bind] at ran
  | ok tree =>
    simp only [parsed, bind, Except.bind] at ran
    cases anchors : validateAnchors tree.expr with
    | some diagnostic => simp [anchors, throw] at ran
    | none =>
      simp [anchors, pure, Except.pure] at ran
      subst result
      exact ⟨(RustParserRecursive.parse_recursive_correct policy input tree parsed).1,
        admitted_anchor_erasure tree.expr anchors⟩

namespace Controls

def ascii : Policy := ⟨.ascii, false, 1000, 2 ^ 32 - 1⟩

def s : Span := ⟨0, 1⟩
def a : Expr := .literal ⟨0x61, by decide⟩ s

theorem source_shape_controls :
    validateAnchors (.anchorStart s) = none ∧
    validateAnchors (.concat [.anchorStart s, a, .anchorEnd s] s) = none ∧
    validateAnchors (.concat [a, .anchorStart s, a] s) = some ⟨.start, s⟩ ∧
    validateAnchors (.concat [.concat [.anchorStart s, a] s, a] s) = some ⟨.nested, s⟩ ∧
    validateAnchors (.alt [.anchorStart s, a] s) = some ⟨.nested, s⟩ ∧
    validateAnchors (.repeat (.anchorStart s) 0 none s) = some ⟨.nested, s⟩ := by
  simp [validateAnchors, checkPart, nested, subexprs, isAnchor, Expr.span, a]

end Controls

end RegexRel.RustParserAnchors
