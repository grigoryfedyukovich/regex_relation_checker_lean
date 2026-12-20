module

public import RegexRel.RelationModel.Semantics
public import RegexRel.RustParserComplete

@[expose] public section

/-!
A total forward relation endpoint. Both sides are read before compilation.
The zero-cap policy applies at this model boundary, before the raw Rust loop.
A parser diagnosis retains its side, category and byte span. Failure of the
checked graph admission has its own outcome, distinct from search refusal.
-/
namespace RegexRel.RelationModel

open RegexSourceLanguage (Policy PatternLanguage TextAdmission)
open RegexScalarCodec (Operand QueryInput)
open RustParserAnchors (checkedWhole)
open RustNfaArena (Resources)
open RegexAbsenceCertificate (Prepared prepare counterexampleLanguage)
open RustNfaBackend (BackendReport)
open RustSearchExpand (ObservationSupply)
open RustSearchMachine (ProductQuery)

inductive Request where
  | empty (text : String)
  | pair (kind : ProductQuery) (left right : String)
  deriving DecidableEq

def Request.target (p : Policy) : Request → Set (List Scalar)
  | .empty t => PatternLanguage p t.toList
  | .pair k l r => RustNfaBackend.relationLanguage k (PatternLanguage p l.toList)
      (PatternLanguage p r.toList)

def Request.holds (p : Policy) : Request → Prop
  | .empty t => PatternLanguage p t.toList = (∅ : Set (List Scalar))
  | .pair .inclusion l r => Set.Subset (α := List Scalar) (PatternLanguage p l.toList) (PatternLanguage p r.toList)
  | .pair .overlap l r => ∃ w, w ∈ PatternLanguage p l.toList ∧ w ∈ PatternLanguage p r.toList
  | .pair .equivalence l r => PatternLanguage p l.toList = PatternLanguage p r.toList

def Request.admitted (p : Policy) : Request → Prop
  | .empty t => TextAdmission p t.toList
  | .pair _ l r => TextAdmission p l.toList ∧ TextAdmission p r.toList

inductive Error where
  | leftParse (error : RustParserLeaves.Failure)
  | rightParse (error : RustParserLeaves.Failure)
  | build
  deriving DecidableEq

def parse (p : Policy) : Request → Except Error QueryInput
  | .empty t =>
    match checkedWhole p t with
    | .error e => .error (.leftParse e)
    | .ok a => .ok (.single (.source t a.expr))
  | .pair k l r =>
    match checkedWhole p l with
    | .error e => .error (.leftParse e)
    | .ok a =>
      match checkedWhole p r with
      | .error e => .error (.rightParse e)
      | .ok b => .ok (.paired k (.source l a.expr) (.source r b.expr))

theorem parse_iff (p : Policy) (x : Request) :
    (∃ q, parse p x = .ok q) ↔ Request.admitted p x := by
  cases x with
  | empty t =>
    simp only [parse, Request.admitted, RustParserComplete.admitted_iff_success]
    cases checkedWhole p t <;> simp
  | pair k l r =>
    simp only [parse, Request.admitted, RustParserComplete.admitted_iff_success]
    cases checkedWhole p l <;> cases checkedWhole p r <;> simp

theorem parse_meaning {p : Policy} {x : Request} {q : QueryInput}
    (wide : 1 ≤ p.wordMax) (repeatFits : p.maxRepeat ≤ p.wordMax)
    (read : parse p x = .ok q) :
    RegexScalarCodec.checkBindings p q = true ∧
    counterexampleLanguage q = Request.target p x ∧
    (Positive q ↔ Request.holds p x) := by
  have meaning := fun t a h =>
    (RustParserSound.parse_sound_and_admissible p t a wide repeatFits h).2.2.2
  cases x with
  | empty t =>
    cases a : checkedWhole p t with
    | error e => simp [parse, a] at read
    | ok first =>
      simp [parse, a] at read
      subst q
      simp [RegexScalarCodec.checkBindings, RegexScalarCodec.bindingCheck, a, Operand.ast,
        counterexampleLanguage, Request.target, Positive, Request.holds, meaning _ _ a]
      rfl
  | pair k l r =>
    cases a : checkedWhole p l with
    | error e => simp [parse, a] at read
    | ok first =>
      cases b : checkedWhole p r with
      | error e => simp [parse, a, b] at read
      | ok second =>
        simp [parse, a, b] at read
        subst q
        cases k <;> simp [RegexScalarCodec.checkBindings, RegexScalarCodec.bindingCheck, a, b,
          Operand.ast, counterexampleLanguage, Request.target, Positive, Request.holds,
          meaning _ _ a, meaning _ _ b]

def refused : BackendReport := ⟨.stateLimit, none, none, none, 0, 0⟩

/-- The only failed driver initialization on a prepared graph is a zero cap. -/
def evaluate (built : Prepared) (cap deadline : Nat) (clock : ObservationSupply) : BackendReport :=
  match RustSearchDriver.run built.profile cap deadline clock with
  | none => refused
  | some report => RustNfaBackend.project built.profile report

def release (p : Policy) (res : Resources) (x : Request)
    (cap deadline : Nat) (clock : ObservationSupply) : Except Error BackendReport :=
  match parse p x with
  | .error e => .error e
  | .ok q =>
    match prepare res q with
    | none => .error .build
    | some built => .ok (evaluate built cap deadline clock)

theorem release_ok_iff {p : Policy} {res : Resources} {x : Request}
    {cap deadline : Nat} {clock : ObservationSupply} {out : BackendReport} :
    release p res x cap deadline clock = .ok out ↔
      ∃ q built, parse p x = .ok q ∧ prepare res q = some built ∧
        evaluate built cap deadline clock = out := by
  unfold release
  cases read : parse p x with
  | error e => simp
  | ok q => cases compiled : prepare res q <;> simp [compiled]

theorem release_build_iff (p : Policy) (res : Resources) (x : Request)
    (cap deadline : Nat) (clock : ObservationSupply) :
    release p res x cap deadline clock = .error .build ↔
      ∃ q, parse p x = .ok q ∧ prepare res q = none := by
  unfold release
  cases read : parse p x with
  | error e =>
    have ne : e ≠ .build := by
      cases x with
      | empty t => cases a : checkedWhole p t <;> simp [parse, a] at read <;> subst e <;> simp
      | pair k l r =>
        cases a : checkedWhole p l <;> cases b : checkedWhole p r <;>
          simp [parse, a, b] at read <;> subst e <;> simp
    simp [ne]
  | ok q => cases compiled : prepare res q <;> simp [compiled]

theorem left_diagnostic (p : Policy) (res : Resources) (k : ProductQuery) (l r : String)
    (cap deadline : Nat) (clock : ObservationSupply) (e : RustParserLeaves.Failure)
    (failure : checkedWhole p l = .error e) :
    release p res (.pair k l r) cap deadline clock = .error (.leftParse e) := by
  simp [release, parse, failure]

theorem right_diagnostic (p : Policy) (res : Resources) (k : ProductQuery) (l r : String)
    (cap deadline : Nat) (clock : ObservationSupply) (a : RustParserRecursive.Parsed)
    (e : RustParserLeaves.Failure) (left : checkedWhole p l = .ok a)
    (failure : checkedWhole p r = .error e) :
    release p res (.pair k l r) cap deadline clock = .error (.rightParse e) := by
  simp [release, parse, left, failure]

theorem zero_capacity (b : Prepared) (deadline : Nat) (clock : ObservationSupply) :
    evaluate b 0 deadline clock = refused := by
  simp [evaluate, RustSearchDriver.run, RustSearchInit.initSearch]

end RegexRel.RelationModel
