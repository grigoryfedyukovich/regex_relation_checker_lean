module

public import RegexRel.RustOrientation
public import RegexRel.Policies

@[expose] public section

namespace RegexRel.RustPublicRoutes

open RustOrientation (Direction Orientation QueryPath OrderClaim)

inductive Query where
  | includes | equivalent | overlap | empty | membership
  deriving DecidableEq, Repr

def Query.path : Query → QueryPath
  | .includes | .equivalent | .overlap => .binary
  | .empty => .empty
  | .membership => .membership

inductive InputRoutes where
  | parsedText | directAst | rawNfa | coherentAstNfa | certifiedSerialized
  deriving DecidableEq, Repr

/-- Serialized certificate inputs go through their own checked interface.
Raw NFA membership has no AST-aware public Match entry point. -/
inductive Entry where
  | binaryHelper | emptyHelper | matchHelper | nfaOnlyBinary | nfaOnlyEmpty
  | directBinaryExpr | directEmptyExpr | directMatch | certificate
  deriving DecidableEq, Repr

def Entry.accepts (entry : Entry) (input : InputRoutes) (query : Query) : Bool :=
  match entry,input,query.path with
  | .binaryHelper,.parsedText,.binary
  | .emptyHelper,.parsedText,.empty
  | .matchHelper,.parsedText,.membership
  | .nfaOnlyBinary,.rawNfa,.binary
  | .nfaOnlyEmpty,.rawNfa,.empty
  | .directBinaryExpr,.directAst,.binary
  | .directBinaryExpr,.coherentAstNfa,.binary
  | .directEmptyExpr,.directAst,.empty
  | .directEmptyExpr,.coherentAstNfa,.empty
  | .directMatch,.directAst,.membership
  | .directMatch,.coherentAstNfa,.membership
  | .certificate,.certifiedSerialized,.binary
  | .certificate,.certifiedSerialized,.empty => true
  | _,_,_ => false

inductive Engine where
  | automata | minimized | derivative | antimirov | antichain | hkc | portfolio | reversal
  deriving DecidableEq, Repr

inductive Backend where
  | native (engine : Engine)
  | abstraction (inner : Engine)
  deriving DecidableEq, Repr

structure Invocation where
  entry : Entry
  input : InputRoutes
  query : Query
  backend : Backend
  orientation : Orientation

inductive Call where
  | native (engine : Engine)
  | defaultNfaMatch
  | residualMatch (engine : Engine)
  | cegar (inner : Engine)
  | canonicalOverlap
  | exactReversedAutomata
  | astSeparatorPortfolio
  | unsupported
  | invalidEntry
  | certificateReplay
  deriving DecidableEq, Repr

def Entry.hasAst : Entry → Bool
  | .binaryHelper | .emptyHelper | .matchHelper | .directBinaryExpr | .directEmptyExpr | .directMatch => true
  | _ => false

def nativeCall (engine : Engine) (query : Query) (ast : Bool) : Call :=
  match engine, query, ast with
  | .derivative,.membership,true => .residualMatch .derivative
  | .antimirov,.membership,true => .residualMatch .antimirov
  | .derivative,_,false | .antimirov,_,false => .unsupported
  | _,.membership,_ => .defaultNfaMatch
  | .portfolio,.empty,_ => .native .automata
  | .portfolio,.includes,true | .portfolio,.equivalent,true => .astSeparatorPortfolio
  | _,_,_ => .native engine

def chooseCall (attempt : Direction) (invocation : Invocation) : Call :=
  if !invocation.entry.accepts invocation.input invocation.query then .invalidEntry
  else if invocation.entry = .certificate then .certificateReplay
  else
    let query := invocation.query
    let ast := invocation.entry.hasAst
    match invocation.backend, query, ast, attempt with
    | .native .automata, .includes, _, .reversed
    | .native .automata, .equivalent, _, .reversed
    | .native .automata, .overlap, _, .reversed =>
      .exactReversedAutomata
    | .native engine, _, _, _ => nativeCall engine query ast
    | .abstraction _, .membership, _, _ => .defaultNfaMatch
    | .abstraction _, .overlap, true, _ => .canonicalOverlap
    | .abstraction inner, .includes, true, _
    | .abstraction inner, .equivalent, true, _ => .cegar inner
    | .abstraction inner, _, _, _ => nativeCall inner query ast

theorem binary_helper_rejects_unary (invocation : Invocation)
    (entry : invocation.entry = .binaryHelper) (unary : invocation.query.path ≠ .binary)
    (direction : Direction) : chooseCall direction invocation = .invalidEntry := by
  cases invocation with
  | mk method input query backend orientation =>
    change method = .binaryHelper at entry
    subst method
    cases query <;> cases input <;> simp_all [chooseCall,Entry.accepts,Query.path]

theorem abstraction_ast_calls (inner : Engine) (orientation : Orientation) (direction : Direction) :
    chooseCall direction ⟨.directBinaryExpr,.coherentAstNfa,.includes,.abstraction inner,orientation⟩ = .cegar inner ∧
    chooseCall direction ⟨.directBinaryExpr,.coherentAstNfa,.equivalent,.abstraction inner,orientation⟩ = .cegar inner ∧
    chooseCall direction ⟨.directBinaryExpr,.coherentAstNfa,.overlap,.abstraction inner,orientation⟩ = .canonicalOverlap ∧
    chooseCall direction ⟨.directMatch,.coherentAstNfa,.membership,.abstraction inner,orientation⟩ = .defaultNfaMatch :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem abstraction_delegates_astless_binary_and_empty (inner : Engine) (orientation : Orientation)
    (direction : Direction) (query : Query) (binary : query.path = .binary) :
    chooseCall direction ⟨.nfaOnlyBinary,.rawNfa,query,.abstraction inner,orientation⟩ =
      nativeCall inner query false ∧
    chooseCall direction ⟨.nfaOnlyEmpty,.rawNfa,.empty,.abstraction inner,orientation⟩ =
      nativeCall inner .empty false ∧
    chooseCall direction ⟨.directEmptyExpr,.coherentAstNfa,.empty,.abstraction inner,orientation⟩ =
      nativeCall inner .empty true := by
  cases query <;> simp_all [chooseCall,Entry.accepts,Query.path,Entry.hasAst]

theorem residual_astless_unsupported (engine : Engine) (residual : engine = .derivative ∨ engine = .antimirov)
    (query : Query) (binary : query.path = .binary) (orientation : Orientation) (direction : Direction) :
    chooseCall direction ⟨.nfaOnlyBinary,.rawNfa,query,.native engine,orientation⟩ = .unsupported ∧
    chooseCall direction ⟨.nfaOnlyEmpty,.rawNfa,.empty,.native engine,orientation⟩ = .unsupported := by
  rcases residual with rfl | rfl <;>
    cases query <;> simp_all [chooseCall,Entry.accepts,Query.path,Entry.hasAst,nativeCall]

/-- A wrapper that delegates through an abstraction layer does not inherit
the inner engine's optional exact reverse-binary hook. -/
theorem abstraction_does_not_forward_reverse_hook (orientation : Orientation) :
    chooseCall .reversed ⟨.binaryHelper,.parsedText,.overlap,.native .automata,orientation⟩ = .exactReversedAutomata ∧
    chooseCall .reversed ⟨.binaryHelper,.parsedText,.overlap,.abstraction .automata,orientation⟩ = .canonicalOverlap ∧
    chooseCall .reversed ⟨.nfaOnlyBinary,.rawNfa,.overlap,.abstraction .automata,orientation⟩ = .native .automata :=
  ⟨rfl,rfl,rfl⟩

def witnessVerdict (positiveOnWitness : Bool) : RustOrientation.Outcome → Policies.Verdict
  | .found _ => if positiveOnWitness then .yes else .no
  | .exhausted => if positiveOnWitness then .no else .yes
  | .timeout | .stateLimit | .unsupported => .unknown

def WitnessProperty (language : Language Scalar) (positiveOnWitness : Bool) : Prop :=
  if positiveOnWitness then ∃ word, word ∈ language else ∀ word, word ∉ language

theorem oriented_receipt_semantics {request : RustOrientation.Request} {forwardOrder reverseOrder}
    (engine : RustOrientation.Engine request forwardOrder reverseOrder)
    (orientation : Orientation) (budget : RustOrientation.Budget)
    (elapsed : Nat) (positiveOnWitness : Bool) :
    Policies.Sound (WitnessProperty request.witnesses positiveOnWitness)
      (witnessVerdict positiveOnWitness (RustOrientation.dispatch engine orientation budget elapsed).1.outcome) := by
  have correct := RustOrientation.dispatch_and_metadata_contract engine orientation budget elapsed
  cases outcome : (RustOrientation.dispatch engine orientation budget elapsed).1.outcome with
  | found word =>
    rw [outcome] at correct
    have witness : word ∈ request.witnesses := correct.1.1
    cases positiveOnWitness
    · exact fun absent => absent word witness
    · exact ⟨word,witness⟩
  | exhausted =>
    rw [outcome] at correct
    cases positiveOnWitness
    · exact correct
    · exact fun ⟨word,member⟩ => correct word member
  | timeout | stateLimit | unsupported => trivial

theorem definitive_public_receipts_agree {request : RustOrientation.Request} {f₁ r₁ f₂ r₂}
    (left : RustOrientation.Engine request f₁ r₁) (right : RustOrientation.Engine request f₂ r₂)
    (first second : Orientation) (cap₁ cap₂ : RustOrientation.Budget) (time₁ time₂ : Nat)
    (positiveOnWitness : Bool)
    (leftFinal : witnessVerdict positiveOnWitness (RustOrientation.dispatch left first cap₁ time₁).1.outcome ≠ .unknown)
    (rightFinal : witnessVerdict positiveOnWitness (RustOrientation.dispatch right second cap₂ time₂).1.outcome ≠ .unknown) :
    witnessVerdict positiveOnWitness (RustOrientation.dispatch left first cap₁ time₁).1.outcome =
      witnessVerdict positiveOnWitness (RustOrientation.dispatch right second cap₂ time₂).1.outcome :=
  Policies.definitive_agreement
    (oriented_receipt_semantics left first cap₁ time₁ positiveOnWitness)
    (oriented_receipt_semantics right second cap₂ time₂ positiveOnWitness) leftFinal rightFinal

end RegexRel.RustPublicRoutes
