import RegexRel.OneReader.BuilderRecEncode
import RegexRel.OneReader.BuilderRecLeaf
import RegexRel.RustNfaCompile

namespace RegexRel.OneReader.BuilderRec
open BuilderBuildLeaf BuilderLeaves RustNfaArena RustNfaCompile RustAstAdapter
open RustNfaBuilderAtoms (Kind entryState needsEdge checkLabel literalLabel)
open RustNfaBuilderPrimitives (blank)
open Decimal (bound)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- Resource facts come from the model already checked by the previous
release, not from a promised return value of the compiled child. -/
theorem build_success_word {r arena e depth out}
    (h : build depth r arena e = some out) : out.states.length ≤ r.wordMax := by
  obtain ⟨admitted,deep,wf,envelope⟩ := build_requirements h
  obtain ⟨nfa,ran,post,_,_⟩ := build_exact depth r arena e admitted deep wf envelope
  have same : nfa = out := Option.some.inj (ran.symm.trans h)
  simpa [← same] using post.wf.wordBound

theorem atomBody_model {img child r arena kind B v out}
    (fit : WordFit r) (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax)
    (room : needsEdge kind = true → edgeCount arena < r.edgeSlots)
    (label : checkLabel kind = true)
    (h : RustNfaBuilderAtoms.build r arena kind = some out)
    (body : arena.length+2 < bound → runBody img child B (builderVal arena) v =
      some (fragVal arena.length (arena.length+1),builderVal (arena++[entryState kind (arena.length+1),blank]))) :
    runBody img child B (builderVal arena) v = some (nfaVal out) := by
  have built := (RustNfaBuilderAtoms.build_contract r arena kind wf slots word room label).1
  have eq := Option.some.inj (h.symm.trans built)
  rw [eq,body (word.trans_lt fit.word)]
  rfl

theorem leafEpsilon_model {img child r arena out B sp kind}
    (cap : gate img = true) (fit : WordFit r) (budget : 9 ≤ B)
    (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd")
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax) (room : edgeCount arena < r.edgeSlots)
    (h : RustNfaBuilderAtoms.build r arena .epsilon = some out) :
    runBody img child B (builderVal arena) (expr (.node kind []) sp) = some (nfaVal out) := by
  apply atomBody_model fit wf slots word (fun _ => room) rfl h
  intro width
  have ran := epsilonBranch_exact child (B-9) cap arena sp kind tag width
  rw [show 9+(B-9)=B by omega] at ran
  exact ran

theorem leafLiteral_model {img child r arena out B sp x}
    (cap : gate img = true) (fit : WordFit r) (budget : 9 ≤ B)
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax) (room : edgeCount arena < r.edgeSlots)
    (h : RustNfaBuilderAtoms.build r arena (.label (literalLabel x)) = some out) :
    runBody img child B (builderVal arena) (expr (literalKind (RustDebugChar.toChar x)) sp) = some (nfaVal out) := by
  have label : checkLabel (.label (literalLabel x)) = true := by
    have scalar := x.property
    unfold IsScalar at scalar
    simp [checkLabel,labelAdmitted,literalLabel]; omega
  apply atomBody_model fit wf slots word (fun _ => room) label h
  intro width
  have ran := literalBranch_exact child (B-9) cap arena sp (RustDebugChar.toChar x) width
  rw [show 9+(B-9)=B by omega,RustDebugChar.ofChar_toChar] at ran
  exact ran

theorem leafCharset_model {img child r arena out B sp x}
    (cap : gate img = true) (fit : WordFit r) (budget : 9 ≤ B)
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax)
    (room : needsEdge (.label x) = true → edgeCount arena < r.edgeSlots)
    (label : labelAdmitted x = true)
    (h : RustNfaBuilderAtoms.build r arena (.label x) = some out) :
    runBody img child B (builderVal arena) (expr (charsetKind x) sp) = some (nfaVal out) := by
  apply atomBody_model fit wf slots word room label h
  intro width
  have ran := charsetBranch_exact child (B-9) cap arena sp x width
  rw [show 9+(B-9)=B by omega] at ran
  exact ran

/-- The child obligation is discharged for arbitrary repeat-free syntax and
arbitrary nesting, by induction on the model's own syntax-recursion fuel.
Every list element call re-enters the actual captured body. -/
theorem runTree_link {img r B} (cap : gate img = true) (fit : WordFit r) : ∀ depth,
    ChildLink r (runTree img B depth) (build depth) encode (ListTree B) := by
  intro depth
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
    rw [runTree]
    simp only [build,if_pos preflight] at h
    cases eligible with
    | empty s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encode]
      exact leafEpsilon_model cap fit budget (Or.inl rfl) wf envelope.1 envelope.2.1 (by omega) h
    | anchorStart s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encode]
      exact leafEpsilon_model cap fit budget (Or.inr (Or.inl rfl)) wf envelope.1 envelope.2.1 (by omega) h
    | anchorEnd s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encode]
      exact leafEpsilon_model cap fit budget (Or.inr (Or.inr rfl)) wf envelope.1 envelope.2.1 (by omega) h
    | literal x s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encode]
      exact leafLiteral_model cap fit budget wf envelope.1 envelope.2.1 (by omega) h
    | charSet x s budget =>
      simp [BuildEnvelope,stateCost,edgeCost,plan] at envelope
      simp [SourceAdmissible,plan] at admitted
      simp [RustNfaBuilderAtoms.buildAtom,RustNfaBuilderAtoms.kindOf] at h
      rw [encode]
      apply leafCharset_model cap fit budget wf envelope.1 envelope.2.1 _ admitted h
      intro edge
      simp [needsEdge] at edge
      have eq := envelope.2.2
      simp [edge] at eq; omega
    | concat xs s budget children =>
      rw [encode,encodeList_map]
      exact concat_model cap fit ih children h B budget
    | alt xs s budget children =>
      rw [encode,encodeList_map]
      exact alt_model cap fit ih children h B budget

/-- Actual recursively executing build code agrees with the existing model
on every accepted repeat-free expression, regardless of syntax depth. -/
theorem runTree_model {img r B depth arena e out}
    (cap : gate img = true) (fit : WordFit r) (eligible : ListTree B e)
    (h : build depth r arena e = some out) :
    runTree img B depth (builderVal arena) (encode e) = some (nfaVal out) :=
  (runTree_link cap fit depth arena e out eligible h).1

/-- The accepted-route corollary needs only the previous model's preflight
conditions and the executable body's fuel bounds, not an assumed output. -/
theorem runTree_accepted {img r B depth arena e}
    (cap : gate img = true) (fit : WordFit r) (eligible : ListTree B e)
    (admitted : SourceAdmissible r.wordMax e) (deep : (plan r.wordMax e).depth ≤ depth)
    (wf : ArenaWF r arena) (envelope : BuildEnvelope r arena e) :
    runTree img B depth (builderVal arena) (encode e) = (build depth r arena e).map nfaVal := by
  obtain ⟨out,model,_,_,_⟩ := build_exact depth r arena e admitted deep wf envelope
  rw [model,runTree_model cap fit eligible model]; rfl

end RegexRel.OneReader.BuilderRec
