module

public import RegexRel.SourceRelation.Checked.Relation42
public import RegexRel.SourceRelation.Checked.RelationIntervals
public import RegexRel.SourceRelation.Checked.FrontendStorage

/-! Sizes in the heap formula are G2 counts. The two counts can be
computed before calling the builder and agree with its stored state rows. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open RustSearchMachine (stateCount)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {cfg : NativeConfig} {q : QueryInput} {x : Request} {ms cap : Nat}
  {b : Prepared} {pin : Canonical.Capture}

def inputBytes : Request → Nat
  | .empty t => t.utf8ByteSize
  | .pair _ l r => l.utf8ByteSize + r.utf8ByteSize

def leftStates : QueryInput → Nat
  | .single a | .paired _ a _ => stateCost wordMax a.ast

def rightStates : QueryInput → Nat
  | .single _ => 0
  | .paired _ _ a => stateCost wordMax a.ast

theorem input_width (scope : Scope.Canonical cfg (Guarded.texts x)) :
    inputBytes x ≤ 2 * 2^20 := by
  cases x with
  | empty s => exact (scope.bytes s (by simp [Guarded.texts])).trans (by decide)
  | pair k a b =>
    rw [inputBytes, two_mul]
    exact Nat.add_le_add (scope.bytes a (by simp [Guarded.texts])) (scope.bytes b (by simp [Guarded.texts]))

theorem input_contains (x : Request) (s : String) (member : s ∈ Guarded.texts x) :
    s.utf8ByteSize ≤ inputBytes x := by
  cases x with
  | empty t => simp [Guarded.texts] at member; subst s; exact Nat.le_refl _
  | pair k a b =>
    simp [Guarded.texts] at member
    rcases member with rfl | rfl <;> simp [inputBytes]

theorem state_widths (adm : Guarded.Admitted cfg q ms) :
    leftStates q ≤ cfg.cap.toNat ∧ rightStates q ≤ cfg.cap.toNat := by
  cases q with
  | single a => exact ⟨adm.1 a (by simp [QueryInput.operands]),Nat.zero_le _⟩
  | paired k a d =>
    exact ⟨adm.1 a (by simp [QueryInput.operands]),adm.1 d (by simp [QueryInput.operands])⟩

theorem compiled_counts {e : RustAstAdapter.Expr} {c : RustNfaBackend.Compiled}
    (built : compileOperand (Size.arena cap) e = some c) :
    c.nfa.states.length = stateCost wordMax e ∧
      RustNfaArena.edgeCount c.nfa.states = edgeCost wordMax e := by
  unfold compileOperand at built
  split at built
  · rename_i h
    obtain ⟨g,ran,wf,count,links,_⟩ := RustNfaCompile.from_expr_contract (Size.arena cap) e
      ((RustPublicInput.check_direct_ast_exact _ _).mp h.1) h.2
    have check := (RustNfaArena.checkNfa_iff _ _).mpr wf
    simp [RustNfaBackend.compile,ran,check] at built
    exact built ▸ ⟨count,links⟩
  · contradiction

theorem state_count (built : prepare (Size.arena cap) q = some b) :
    stateCount b.query = leftStates q + rightStates q := by
  cases q with
  | single a =>
    unfold prepare at built
    obtain ⟨c,ran,eq⟩ := Option.bind_eq_some_iff.mp built
    obtain rfl := Option.some.inj eq.symm
    exact (compiled_counts ran).1
  | paired k a d =>
    unfold prepare at built
    obtain ⟨c,left,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨e,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    exact congrArg₂ Nat.add (compiled_counts left).1 (compiled_counts right).1

theorem parser_guard {s : String} (width : s.utf8ByteSize ≤ 2^20) :
    SourceMatch.Resource.parserGuard s = true := by
  apply decide_eq_true
  exact ⟨width.trans (by decide),
    ((MatchRelB2MirSafety.scalar_count_input s).trans width).trans (by decide)⟩

theorem frontend_static (scope : Scope.Canonical cfg (Guarded.texts x))
    (adm : Guarded.Admitted cfg q ms) :
    FrontendStorage.static (Size.arena cfg.cap.toNat) x q = true := by
  have w : FrontendStorage.widths x = true := by
    cases x with
    | empty s => exact parser_guard (scope.bytes s (by simp [Guarded.texts]))
    | pair k a d =>
      exact Bool.and_eq_true_iff.mpr ⟨parser_guard (scope.bytes a (by simp [Guarded.texts])),
        parser_guard (scope.bytes d (by simp [Guarded.texts]))⟩
  have space (a : Operand) (ha : a ∈ q.operands) :
      ArenaPlan.space (Size.arena cfg.cap.toNat) (FrontendStorage.tree a) = true :=
    (ArenaPlan.space_iff ..).mpr ⟨rfl, Size.space_of_state_le (adm.1 _ ha) scope.cap.2⟩
  refine Bool.and_eq_true_iff.mpr ⟨w,?_⟩
  cases q with
  | single a => exact space a (by simp [QueryInput.operands])
  | paired k a d =>
    exact Bool.and_eq_true_iff.mpr ⟨space a (by simp [QueryInput.operands]),space d (by simp [QueryInput.operands])⟩

theorem counter_widths (scope : Scope.Canonical cfg (Guarded.texts x))
    (built : prepare (Size.arena cfg.cap.toNat) q = some b) :
    Resource.prepareCheck cfg.cap.toNat b = true ∧
    cfg.cap.toNat * (RustSearchResources.fanout b.query + 1) < 2^63 ∧
    (BitVec.ofNat 64 cfg.cap.toNat * BitVec.ofNat 64 (RustSearchResources.fanout b.query + 1)).toNat =
      cfg.cap.toNat * (RustSearchResources.fanout b.query + 1) := by
  have h := Relation42.counter_product_lt scope.cap.2 built
  refine ⟨Relation42.prepare_check_of_cap scope.cap.1 scope.cap.2 built,h,?_⟩
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans_le (by decide))]

end RegexRel.SourceRelation.Checked.Peak
