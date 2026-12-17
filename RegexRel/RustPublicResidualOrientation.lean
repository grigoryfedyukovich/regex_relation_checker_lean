module

public import RegexRel.RustPublicBinaryOrientation
public import RegexRel.RustAntimirovSearch

@[expose] public section

namespace RegexRel.RustPublicResidualOrientation

open RustAstAdapter (Expr)
open RustDerivativeSearch (Query Stop Limits sourceStart SourceTarget)
open RustDerivativeSearch.Fifo (Report reconstruct)
open RustOrientation (Attempt Budget Direction Engine Orientation Outcome Request Sound)
open RustOrientation.SourceReversal (reverseExpr denotes_reverse)
open RustSearchOrder (Shortlex)

inductive Backend where
  | derivative
  | antimirov

def request (query : Query) (left right : Expr) : Request :=
  match query with
  | .single => .empty left.denote
  | .product kind => .binary (RustNfaBackend.relationLanguage kind left.denote right.denote)

theorem reverse_request (query : Query) (left right : Expr) :
    (request query (reverseExpr left) (reverseExpr right)).witnesses =
      (request query left right).witnesses.reverse := by
  cases query with
  | single => exact denotes_reverse left
  | product kind =>
    change RustNfaBackend.relationLanguage kind (reverseExpr left).denote (reverseExpr right).denote =
      Language.reverse (RustNfaBackend.relationLanguage kind left.denote right.denote)
    rw [denotes_reverse,denotes_reverse]
    cases kind <;> rfl

def reportOutcome {key : Type} (report : Report key) : Outcome :=
  match report.stop with
  | .found id _ =>
      match reconstruct report.arena report.arena.nodes.length id with
      | some word => .found word
      | none => .unsupported
  | .exhausted => .exhausted
  | .headTimeout | .edgeTimeout => .timeout
  | .stateLimit => .stateLimit
  | .fuelLimit => .unsupported

theorem report_sound {key : Type} (query : Query) (left right : Expr) (report : Report key)
    (found : ∀ id relation, report.stop = .found id relation → ∃ word,
      reconstruct report.arena report.arena.nodes.length id = some word ∧
        SourceTarget query left right word ∧ (∀ other, SourceTarget query left right other → Shortlex word other))
    (exhausted : report.stop = .exhausted → ∀ word, ¬ SourceTarget query left right word) :
    Sound (request query left right).witnesses .originalShortlex (reportOutcome report) := by
  have semantic word : SourceTarget query left right word ↔ word ∈ (request query left right).witnesses := by
    cases query <;> rfl
  unfold reportOutcome
  cases stop : report.stop with
  | found id relation =>
    obtain ⟨word,trace,accepted,least⟩ := found id relation stop
    simp only [trace]
    have member := (semantic word).mp accepted
    have minimal other (otherMember : other ∈ (request query left right).witnesses) :=
      least other ((semantic other).mpr otherMember)
    exact ⟨⟨member,fun other admitted => RustSearchOrder.shortlex_length (minimal other admitted)⟩,
      fun _ => RustOrientation.forward_scalar_minimum member minimal⟩
  | exhausted => exact fun word member => exhausted stop word ((semantic word).mpr member)
  | headTimeout | edgeTimeout | stateLimit | fuelLimit => trivial

def observedAttempt {key : Type} (report : Report key) (elapsed cost : Nat) : Attempt :=
  ⟨reportOutcome report,report.arena.nodes.length,report.arena.transitions,elapsed,cost⟩

def run (backend : Backend) (query : Query) (left right : Expr)
    (limits : Limits) (elapsed cost : Nat) : Attempt :=
  match backend with
  | .derivative => observedAttempt (RustDerivativeSearch.run query (sourceStart query left right) limits) elapsed cost
  | .antimirov => observedAttempt (RustAntimirovSearch.run query left right limits) elapsed cost

theorem run_sound (backend : Backend) (query : Query) (left right : Expr)
    (limits : Limits) (elapsed cost : Nat) :
    Sound (request query left right).witnesses .originalShortlex (run backend query left right limits elapsed cost).outcome := by
  cases backend with
  | derivative =>
    have contract := RustDerivativeSearch.backend_contract query left right limits
    exact report_sound query left right _ contract.1 contract.2.1
  | antimirov =>
    have contract := RustAntimirovSearch.backend_contract query left right limits
    exact report_sound query left right _ contract.1 contract.2.1

def withBudget (budget : Budget) (clock : Nat → Nat) : Limits :=
  ⟨budget.states,budget.ms,clock⟩

def engine (backend : Backend) (query : Query) (left right : Expr)
    (clock : Direction → Budget → Nat → Nat) (elapsed cost : Direction → Budget → Nat) :
    Engine (request query left right) .originalShortlex .orientationSpecific where
  forward budget := run backend query left right (withBudget budget (clock .forward budget))
      (elapsed .forward budget) (cost .forward budget)
  reversed budget :=
    let attempt := run backend query (reverseExpr left) (reverseExpr right)
      (withBudget budget (clock .reversed budget)) (elapsed .reversed budget) (cost .reversed budget)
    match query with
    | .single => attempt
    | .product _ => {attempt with outcome := RustOrientation.mapReversed attempt.outcome}
  forwardSound budget := run_sound backend query left right (withBudget budget (clock .forward budget)) _ _
  reversedSound budget := by
    have valid := run_sound backend query (reverseExpr left) (reverseExpr right)
      (withBudget budget (clock .reversed budget)) (elapsed .reversed budget) (cost .reversed budget)
    rw [reverse_request] at valid
    have weaker := RustOrientation.weaken_order valid
      (weak := .orientationSpecific) (by intro impossible; cases impossible)
    cases query with
    | single => exact weaker
    | product _ => exact RustOrientation.reverse_preserves_shortest _ _ weaker

theorem dispatch_contract (backend : Backend) (query : Query) (left right : Expr)
    (clock : Direction → Budget → Nat → Nat) (elapsed cost : Direction → Budget → Nat)
    (orientation : Orientation) (cap : Budget) (completeElapsed : Nat) :
    Sound (request query left right).witnesses
      (RustOrientation.claimFor (request query left right).path orientation .originalShortlex .orientationSpecific)
      (RustOrientation.dispatch (engine backend query left right clock elapsed cost) orientation cap completeElapsed).1.outcome :=
  RustOrientation.dispatch_and_metadata_contract _ _ _ _

end RegexRel.RustPublicResidualOrientation
