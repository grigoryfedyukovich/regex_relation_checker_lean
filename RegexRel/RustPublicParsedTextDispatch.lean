module

public import RegexRel.RustPublicDirectAstDispatch

@[expose] public section

namespace RegexRel.RustPublicParsedTextDispatch

open RustAstAdapter (Expr)
open RustNfaArena (Resources)
open RustPublicCoherentBinary (Backend Receipt)
open RustSearchMachine (ProductQuery)
open RustMinimizedBackend (OriginalTarget)
open RustOrientation (Budget Orientation)
open RustParserAnchors (checkedWhole checked_whole_contract eraseAnchors)
open RustParserRecursive (Parsed)

inductive Error where
  | leftParse (error : RustParserLeaves.Failure)
  | rightParse (error : RustParserLeaves.Failure)
  | compilerAdmission
  deriving DecidableEq

structure Answer (policy : RegexSourceLanguage.Policy) (kind : ProductQuery) (left right : String) where
  leftTree : Parsed
  rightTree : Parsed
  leftRead : checkedWhole policy left = .ok leftTree
  rightRead : checkedWhole policy right = .ok rightTree
  receipt : Receipt (OriginalTarget kind leftTree.expr.denote rightTree.expr.denote)

def run (resources : Resources) (policy : RegexSourceLanguage.Policy) (backend : Backend) (kind : ProductQuery)
    (left right : String) (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Except Error (Answer policy kind left right) :=
  match leftRead : checkedWhole policy left with
  | .error error => .error (.leftParse error)
  | .ok leftTree =>
    match rightRead : checkedWhole policy right with
    | .error error => .error (.rightParse error)
    | .ok rightTree =>
      match RustPublicDirectAstDispatch.run resources backend kind (eraseAnchors leftTree.expr)
          (eraseAnchors rightTree.expr) orientation budget elapsed with
      | none => .error .compilerAdmission
      | some receipt =>
        have original :
            OriginalTarget kind (eraseAnchors leftTree.expr).denote (eraseAnchors rightTree.expr).denote =
              OriginalTarget kind leftTree.expr.denote rightTree.expr.denote := by
          rw [(checked_whole_contract policy left leftTree leftRead).2.2,
            (checked_whole_contract policy right rightTree rightRead).2.2]
        .ok ⟨leftTree,rightTree,leftRead,rightRead,original ▸ receipt⟩

theorem left_parser_error_exact (resources : Resources) (policy : RegexSourceLanguage.Policy) (backend : Backend)
    (kind : ProductQuery) (left right : String) (orientation : Orientation) (budget : Budget) (elapsed : Nat)
    (error : RustParserLeaves.Failure) (diagnosed : checkedWhole policy left = .error error) :
    run resources policy backend kind left right orientation budget elapsed = .error (.leftParse error) := by
  unfold run
  split
  next found choice =>
    have same := Except.error.inj (choice.symm.trans diagnosed)
    subst found
    rfl
  next parsed choice => cases choice.symm.trans diagnosed

theorem right_parser_error_exact (resources : Resources) (policy : RegexSourceLanguage.Policy) (backend : Backend)
    (kind : ProductQuery) (left right : String) (orientation : Orientation) (budget : Budget) (elapsed : Nat)
    (leftTree : Parsed) (error : RustParserLeaves.Failure) (accepted : checkedWhole policy left = .ok leftTree)
    (diagnosed : checkedWhole policy right = .error error) :
    run resources policy backend kind left right orientation budget elapsed = .error (.rightParse error) := by
  unfold run
  split
  next failure choice => cases choice.symm.trans accepted
  next parsed choice =>
    split
    next found result =>
      have same := Except.error.inj (result.symm.trans diagnosed)
      subst found
      rfl
    next parsedRight result => cases result.symm.trans diagnosed

theorem parsed_program_verdict_sound {policy : RegexSourceLanguage.Policy} {kind : ProductQuery}
    {left right : String} (result : Answer policy kind left right) :
    let positive := decide (kind = .overlap)
    Policies.Sound (RustPublicRoutes.WitnessProperty
      (OriginalTarget kind result.leftTree.expr.denote result.rightTree.expr.denote) positive)
      (RustPublicRoutes.witnessVerdict positive result.receipt.outcome) :=
  RustPublicCoherentBinary.receipt_verdict_sound result.receipt _

theorem same_text_certifies_same_parsed_languages {policy : RegexSourceLanguage.Policy} {kind : ProductQuery}
    {left right : String} (first second : Answer policy kind left right) :
    first.leftTree.expr.denote = second.leftTree.expr.denote ∧
      first.rightTree.expr.denote = second.rightTree.expr.denote := by
  have leftEqual := Except.ok.inj (first.leftRead.symm.trans second.leftRead)
  have rightEqual := Except.ok.inj (first.rightRead.symm.trans second.rightRead)
  exact ⟨congrArg (fun parsed : Parsed => parsed.expr.denote) leftEqual,
    congrArg (fun parsed : Parsed => parsed.expr.denote) rightEqual⟩

theorem parsed_text_definitive_routes_agree {policy : RegexSourceLanguage.Policy} {kind : ProductQuery}
    {left right : String} (first second : Answer policy kind left right) :
    let positive := decide (kind = .overlap)
    let a := RustPublicRoutes.witnessVerdict positive first.receipt.outcome
    let b := RustPublicRoutes.witnessVerdict positive second.receipt.outcome
    a ≠ .unknown → b ≠ .unknown → a = b := by
  have same := same_text_certifies_same_parsed_languages first second
  have target : OriginalTarget kind first.leftTree.expr.denote first.rightTree.expr.denote =
      OriginalTarget kind second.leftTree.expr.denote second.rightTree.expr.denote :=
    congrArg₂ (OriginalTarget kind) same.1 same.2
  let positive := decide (kind = .overlap)
  have sound : Policies.Sound (RustPublicRoutes.WitnessProperty
      (OriginalTarget kind second.leftTree.expr.denote second.rightTree.expr.denote) positive)
      (RustPublicRoutes.witnessVerdict positive first.receipt.outcome) :=
    congrArg (fun language => RustPublicRoutes.WitnessProperty language positive) target ▸
      parsed_program_verdict_sound first
  exact Policies.definitive_agreement sound (parsed_program_verdict_sound second)

end RegexRel.RustPublicParsedTextDispatch
