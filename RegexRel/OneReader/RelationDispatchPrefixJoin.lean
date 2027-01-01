import RegexRel.OneReader.RelationDispatchFullSuffix
import RegexRel.OneReader.RelationFrontendBinary

/-! Relate funded prefix execution to the now-joined caller world. No
later-stage worker/report/validator choice can alter these actual
prefix instructions on the successful funded path. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchSizeBuilderCalls (follow run_resume)
open RelationFrontend (binaryPCs emptyPCs)
open RelationValidatorCaller (binaryCode emptyCode)
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery)
open MatchJSON (Phases)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem follow_agrees {w z : World} {code : List Code} (pcs : List Nat) (s : Store)
    (eqs : ∀ p ∈ pcs.dropLast, ∀ c, code[p]? = some c → ∀ t, advance w c t = advance z c t) :
    follow w code pcs s = follow z code pcs s := by
  induction pcs generalizing s with
  | nil => simp [follow]
  | cons p rest ih =>
    cases rest with
    | nil => simp [follow]
    | cons q tail =>
      rw [follow,follow]
      have front : p ∈ (p::q::tail).dropLast := by simp [List.dropLast]
      have endEq : ∀ i ∈ (q::tail).dropLast, ∀ c, code[i]? = some c →
          ∀ t, advance w c t = advance z c t := by
        intro i mem c codeAt t
        exact eqs i (by simp [List.dropLast,mem]) c codeAt t
      cases found : code[p]? with
      | none => rfl
      | some c =>
        simp only [bind,Option.bind_some]
        rw [eqs p front c found s]
        cases h : advance z c s with
        | none => rfl
        | some step =>
          obtain ⟨next,t⟩ := step
          simp only [bind,Option.bind_some]
          rw [ih t endEq]

private theorem frontend_call_same (base other : World) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (plan : RelationFrontend.FrontendPlan) (parse build : Nat)
    (name : String) (args : List Val) (s : Store)
    (allowed : name ∈ ["parse","required_states","Nfa::from_expr","remaining_budget","Instant::now","Instant::elapsed"]) :
    (RelationFrontend.world base img cfg form plan parse build).call name args s =
      (RelationFrontend.world other img cfg form plan parse build).call name args s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with h|h|h|h|h|h <;> subst name <;> dsimp [RelationFrontend.world] <;>
    first | rfl | split <;> (first | rfl | contradiction)

theorem binary_funded_prefix_world (base other : World) (img : Array String)
    (cfg : NativeConfig) (form : ConfigForm) (plan : RelationFrontend.FrontendPlan)
    (parse build : Nat) (s : Store) :
    follow (RelationFrontend.world base img cfg form plan parse build) binaryCode binaryPCs s =
      follow (RelationFrontend.world other img cfg form plan parse build) binaryCode binaryPCs s := by
  apply follow_agrees
  intro p mem c found t
  simp [binaryPCs,List.dropLast] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst p <;> cases found <;>
    first | rfl | simp [advance,assignAll,Rhs.eval,Arg.eval,End.next,load,store,locate,walk,sub,put] <;> simp (disch := decide) only [frontend_call_same base other img cfg form plan parse build]

theorem empty_funded_prefix_world (base other : World) (img : Array String)
    (cfg : NativeConfig) (form : ConfigForm) (plan : RelationFrontend.FrontendPlan)
    (parse build : Nat) (s : Store) :
    follow (RelationFrontend.world base img cfg form plan parse build) emptyCode emptyPCs s =
      follow (RelationFrontend.world other img cfg form plan parse build) emptyCode emptyPCs s := by
  apply follow_agrees
  intro p mem c found t
  simp [emptyPCs,List.dropLast] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h <;>
    subst p <;> cases found <;>
    first | rfl | simp [advance,assignAll,Rhs.eval,Arg.eval,End.next,load,store,locate,walk,sub,put] <;> simp (disch := decide) only [frontend_call_same base other img cfg form plan parse build]

/-- Restore the actual public entry, funded frontend and whole checked
suffix in one run, with the exact public promotion and all return logs.
This can apply to each from-worker theorem without adding a frontend
execution premise beyond the existing reached prefix. -/
theorem binary_public_from_funded_prefix {img base other cfg form plan parse build s q l r t}
    (gate : binaryPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) binaryCode binaryPCs
      (RelationFrontend.initialBinary (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg))
        cfg form q l r backendReceiver) = some t)
    (fuel : Nat) (final : Store)
    (suffix : ∀ k, run (RelationFrontend.world other img cfg form plan parse build) binaryCode (fuel+k) 45 t = some final) :
    ∀ k, runBinaryPublic img (RelationFrontend.world other img cfg form plan parse build) s
      (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg) (19+fuel+k) =
      some (observe final) := by
  intro k
  rw [runBinaryPublic_exact gate,binaryCoreInitial_frontend]
  rw [binary_funded_prefix_world base other img cfg form plan parse build] at reached
  have ran := run_resume [2,3,9,10,11,14,21,23,30,31,33,35,37,39,40,41,42,44] 0 45 (fuel+k) reached
  change run _ _ (19+(fuel+k)) 0 _ = _ at ran
  rw [show 19+fuel+k = 19+(fuel+k) by omega,ran,suffix k]
  rfl

theorem empty_public_from_funded_prefix {img base other cfg form plan parse build s pattern t}
    (gate : emptyPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) emptyCode emptyPCs
      (RelationFrontend.initialEmpty (emptyEntered s (.str pattern) (form.packet cfg))
        cfg form pattern backendReceiver) = some t)
    (fuel : Nat) (final : Store)
    (suffix : ∀ k, run (RelationFrontend.world other img cfg form plan parse build) emptyCode (fuel+k) 22 t = some final) :
    ∀ k, runEmptyPublic img (RelationFrontend.world other img cfg form plan parse build) s
      (.str pattern) (form.packet cfg) (11+fuel+k) = some (observe final) := by
  intro k
  rw [runEmptyPublic_exact gate,emptyCoreInitial_frontend]
  rw [empty_funded_prefix_world base other img cfg form plan parse build] at reached
  have ran := run_resume [1,2,5,12,13,15,17,18,19,21] 0 22 (fuel+k) reached
  change run _ _ (11+(fuel+k)) 0 _ = _ at ran
  rw [show 11+fuel+k = 11+(fuel+k) by omega,ran,suffix k]
  rfl

end RegexRel.OneReader.RelationDispatch
