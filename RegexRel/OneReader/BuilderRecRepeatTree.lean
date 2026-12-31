import RegexRel.OneReader.BuilderRecRepeatBounded
import RegexRel.OneReader.BuilderRecRepeatUnbounded
import RegexRel.OneReader.BuilderRecRepeatDispatch

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves RustNfaArena RustNfaCompile RustAstAdapter
open RustNfaBuilderAtoms (needsEdge)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

mutual
  /-- Every child enters a fresh expression-owner frame. Box tokens are
  interpreted relative to that frame only when its top-level Repeat is read. -/
  def encodeFull : Expr → Val
    | .empty s => expr (.node "Empty" []) (spanVal s)
    | .anchorStart s => expr (.node "AnchorStart" []) (spanVal s)
    | .anchorEnd s => expr (.node "AnchorEnd" []) (spanVal s)
    | .literal x s => expr (literalKind (RustDebugChar.toChar x)) (spanVal s)
    | .charSet x s => expr (charsetKind x) (spanVal s)
    | .concat xs s => listKind "Concat" (encodeFullList xs) (spanVal s)
    | .alt xs s => listKind "Alt" (encodeFullList xs) (spanVal s)
    | .repeat body lo hi s => repeatTree (encodeFull body) lo hi (spanVal s)
    termination_by e => sizeOf e
    decreasing_by all_goals simp_wf; all_goals omega
  def encodeFullList : List Expr → List Val
    | [] => []
    | x::xs => encodeFull x :: encodeFullList xs
    termination_by xs => sizeOf xs
    decreasing_by all_goals simp_wf; all_goals omega
end

theorem encodeFullList_map (xs : List Expr) : encodeFullList xs = xs.map encodeFull := by
  induction xs with
  | nil => simp [encodeFullList]
  | cons x xs ih => simp [encodeFullList,ih]

/-- Enable the Box/repeat services only for the kind that can reach them.
Both routes execute the unchanged complete lowered 52317 body and its own
kind switch. No scheduled outcome or fragment is selected by this gate. -/
def runFullBody (img : Array String) (child : Child) (B R : Nat) (owner tree : Val) : Option (Val × Val) :=
  match tree with
  | .node "Expr" [.node "Repeat" _,_] => runDispatch img child R B owner tree
  | _ => runBody img child B owner tree

def runFullTree (img : Array String) (B R : Nat) : Nat → Child
  | 0 => fun _ _ => none
  | n+1 => runFullBody img (runFullTree img B R n) B R

/-- Exact per-body block fuel for all syntax kinds. No restrictions on the
language shape or depth, other than the model's own accepted preflight. -/
inductive FullTree (B R : Nat) : Expr → Prop
  | empty (s) (fuel : 9 ≤ B) : FullTree B R (.empty s)
  | anchorStart (s) (fuel : 9 ≤ B) : FullTree B R (.anchorStart s)
  | anchorEnd (s) (fuel : 9 ≤ B) : FullTree B R (.anchorEnd s)
  | literal (x s) (fuel : 9 ≤ B) : FullTree B R (.literal x s)
  | charSet (x s) (fuel : 9 ≤ B) : FullTree B R (.charSet x s)
  | concat (xs s) (fuel : 5*xs.length+7 ≤ B)
      (children : ∀ e ∈ xs, FullTree B R e) : FullTree B R (.concat xs s)
  | alt (xs s) (fuel : 5*xs.length+9 ≤ B)
      (children : ∀ e ∈ xs, FullTree B R e) : FullTree B R (.alt xs s)
  | bounded (body lo hi s) (fuel : 5 ≤ B) (repeatFuel : 5*lo+8*(hi-lo)+12 ≤ R)
      (child : FullTree B R body) : FullTree B R (.repeat body lo (some hi) s)
  | unbounded (body lo s) (fuel : 5 ≤ B) (repeatFuel : 5*lo+15 ≤ R)
      (child : FullTree B R body) : FullTree B R (.repeat body lo none s)

/-- Discharge every actual child call simultaneously by induction on the old
model's own recursion fuel, including both repeat forms and list branches. -/
theorem runFullTree_link {img r B R} (cap : repeatGate img = true) (fit : WordFit r) : ∀ depth,
    ChildLink r (runFullTree img B R depth) (build depth) encodeFull (FullTree B R) := by
  intro depth
  have ok := (Bool.and_eq_true_iff.mp cap).1
  induction depth with
  | zero => intro arena e out eligible h; simp [build] at h
  | succ depth ih =>
    intro arena e out eligible h
    have outWord := build_success_word h
    obtain ⟨admitted,deep,wf,envelope⟩ := build_requirements h
    have preflight : (plan r.wordMax e).admitted = true ∧
        (plan r.wordMax e).depth ≤ depth+1 ∧ checkArena r arena = true ∧ BuildEnvelope r arena e :=
      ⟨admitted,deep,(checkArena_iff r arena).2 wf,envelope⟩
    refine ⟨?_,outWord⟩
    rw [runFullTree]
    simp only [build,if_pos preflight] at h
    cases eligible with
    | empty s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encodeFull]
      exact leafEpsilon_model ok fit budget (Or.inl rfl) wf envelope.1 envelope.2.1 (by omega) h
    | anchorStart s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encodeFull]
      exact leafEpsilon_model ok fit budget (Or.inr (Or.inl rfl)) wf envelope.1 envelope.2.1 (by omega) h
    | anchorEnd s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encodeFull]
      exact leafEpsilon_model ok fit budget (Or.inr (Or.inr rfl)) wf envelope.1 envelope.2.1 (by omega) h
    | literal x s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encodeFull]
      exact leafLiteral_model ok fit budget wf envelope.1 envelope.2.1 (by omega) h
    | charSet x s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [SourceAdmissible,plan] at admitted
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encodeFull]
      apply leafCharset_model ok fit budget wf envelope.1 envelope.2.1 _ admitted h
      intro edge
      simp [needsEdge] at edge
      have eq := envelope.2.2
      simp [edge] at eq; omega
    | concat xs s budget children =>
      rw [encodeFull,encodeFullList_map]
      exact concat_model ok fit ih children h B budget
    | alt xs s budget children =>
      rw [encodeFull,encodeFullList_map]
      exact alt_model ok fit ih children h B budget
    | bounded body lo hi s budget repeatBudget child =>
      simp [SourceAdmissible,plan] at admitted
      have loFit : lo < bound := by have w := fit.word; omega
      have hiFit : hi < bound := by have w := fit.word; omega
      obtain ⟨out',ran,eq⟩ := Option.map_eq_some_iff.mp h
      subst out
      have compiled := bounded_model cap fit loFit hiFit ih child ran repeatBudget
      have branch := dispatch_checked (sp:=spanVal s) cap compiled (B-5)
      rw [show 5+(B-5)=B by omega] at branch
      rw [encodeFull]
      exact branch
    | unbounded body lo s budget repeatBudget child =>
      simp [SourceAdmissible,plan] at admitted
      have loFit : lo < bound := by have w := fit.word; omega
      have compiled := unbounded_model cap fit loFit ih child h repeatBudget
      have branch := dispatch_checked (sp:=spanVal s) cap compiled (B-5)
      rw [show 5+(B-5)=B by omega] at branch
      rw [encodeFull]
      exact branch

/-- Actual full recursive builder equals the existing model on any accepted
input and adequate per-body fuel; both recursive MIR bodies are executed. -/
theorem runFullTree_model {img r B R depth arena e out}
    (cap : repeatGate img = true) (fit : WordFit r) (eligible : FullTree B R e)
    (h : build depth r arena e = some out) :
    runFullTree img B R depth (builderVal arena) (encodeFull e) = some (nfaVal out) :=
  (runFullTree_link cap fit depth arena e out eligible h).1

theorem runFullTree_accepted {img r B R depth arena e}
    (cap : repeatGate img = true) (fit : WordFit r) (eligible : FullTree B R e)
    (admitted : SourceAdmissible r.wordMax e) (deep : (plan r.wordMax e).depth ≤ depth)
    (wf : ArenaWF r arena) (envelope : BuildEnvelope r arena e) :
    runFullTree img B R depth (builderVal arena) (encodeFull e) = (build depth r arena e).map nfaVal := by
  obtain ⟨out,model,_,_,_⟩ := build_exact depth r arena e admitted deep wf envelope
  rw [model,runFullTree_model cap fit eligible model]; rfl

end RegexRel.OneReader.BuilderRecRepeat
