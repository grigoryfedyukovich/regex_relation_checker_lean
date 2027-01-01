import RegexRel.OneReader.LiveRelationAbsent
import RegexRel.OneReader.RelationValidatorCallerWorld

/-! Relate the no-witness route of each installed validator frame to
the independently checked historical call on the same live report. -/
namespace RegexRel.OneReader.LiveRelation
open LiveRelationJournal

set_option maxRecDepth 18000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false

theorem historical_absent_borrow (img : Array String) (elapsed : Nat) :
    AsMutNone (RelationValidator.world img elapsed) := by
  intro s root absent
  change (match sub (s root) [5] with
    | some (.node "Some" _) => some (Val.node "Some" [Val.ref root [5,0]],s)
    | some (.node "None" _) => some (Val.node "None" [],s)
    | _ => none) = some (Val.node "None" [],s)
  rw [absent]
  rfl

theorem historical_empty_no_witness (img : Array String) (elapsed gas : Nat)
    (report nfa : Val) (gate : RelationValidator.emptyCheck img = true)
    (absent : sub report [5] = some (.node "None" [])) :
    RelationValidator.invokeEmpty img elapsed report nfa (gas+4) =
      some (okValidation,report,.released) := by
  let frame := RelationValidator.emptyStart report nfa
  have ran := empty_no_witness_body (RelationValidator.world img elapsed) frame 800 gas
    rfl absent (by decide) rfl (historical_absent_borrow img elapsed)
  have lowered := ReportHelpers.CheckedBody.compiled (RelationValidator.emptyCheck_parts gate).1
  change compile RelationValidator.emptyCapture.text = some RelationValidator.emptyCode at lowered
  unfold RelationValidator.invokeEmpty
  simp only [gate,guard,ite_true,Option.bind_some,lowered]
  change (run (RelationValidator.world img elapsed) RelationValidator.emptyCode (gas+4) 0 frame).bind
    (fun t => some (RelationValidator.returnTriple t)) = _
  rw [ran]
  rfl

theorem historical_binary_no_witness (img : Array String) (elapsed gas : Nat)
    (report left right : Val) (q : RustSearchMachine.ProductQuery)
    (gate : RelationValidator.binaryCheck img = true)
    (absent : sub report [5] = some (.node "None" [])) :
    RelationValidator.invokeBinary img elapsed report left right q (gas+4) =
      some (okValidation,report,.released) := by
  let frame := RelationValidator.binaryStart report left right q
  have ran := binary_no_witness_body (RelationValidator.world img elapsed) frame 800 gas
    rfl absent (by decide) rfl (historical_absent_borrow img elapsed)
  have lowered := ReportHelpers.CheckedBody.compiled (RelationValidator.binaryCheck_parts gate).1
  change compile RelationValidator.binaryCapture.text = some RelationValidator.binaryCode at lowered
  unfold RelationValidator.invokeBinary
  simp only [gate,guard,ite_true,Option.bind_some,lowered]
  change (run (RelationValidator.world img elapsed) RelationValidator.binaryCode (gas+4) 0 frame).bind
    (fun t => some (RelationValidator.returnTriple t)) = _
  rw [ran]
  rfl

private theorem store_same (s : Store) (slot : Nat) : s.set slot (s slot) = s := by
  funext i
  by_cases h : i = slot <;> simp [Store.set,h]

theorem empty_absent_agrees (img : Array String) (elapsed gas otherFuel : Nat)
    (base : World) (s : Store) (body : ClosedImage.Body) (installed : Nat → World)
    (gate : RelationValidator.emptyCheck img = true)
    (tag : (installed 0).tagNumber "None" = 0) (borrow : AsMutNone (installed 0))
    (absent : sub (s 54) [5] = some (.node "None" [])) :
    (observeFrame "validate_empty_witness" s
      (ClosedStack.makeFrame body RelationValidator.emptyCode (gas+4) [.ref 54 [],.ref 36 []] s)).invoke installed =
      (RelationValidatorCaller.install base img elapsed otherFuel (gas+4)).call
        "validate_empty_witness" [.ref 54 [],.ref 36 []] s := by
  rw [empty_no_witness_frame s 54 (.ref 36 []) gas body installed tag borrow absent]
  rw [RelationValidatorCaller.reached_empty (historical_empty_no_witness img elapsed gas _ _ gate absent)]
  simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,store_same]

theorem binary_absent_agrees (img : Array String) (elapsed gas otherFuel : Nat)
    (base : World) (s : Store) (q : RustSearchMachine.ProductQuery)
    (body : ClosedImage.Body) (installed : Nat → World)
    (gate : RelationValidator.binaryCheck img = true)
    (tag : (installed 0).tagNumber "None" = 0) (borrow : AsMutNone (installed 0))
    (absent : sub (s 95) [5] = some (.node "None" [])) :
    (observeFrame "validate_binary_witness" s
      (ClosedStack.makeFrame body RelationValidator.binaryCode (gas+4)
        [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s)).invoke installed =
      (RelationValidatorCaller.install base img elapsed (gas+4) otherFuel).call
        "validate_binary_witness" [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s := by
  rw [binary_no_witness_frame s 95 (RelationValidator.queryValue q) (.ref 74 []) (.ref 76 [])
    gas body installed tag borrow absent]
  rw [RelationValidatorCaller.reached_binary (historical_binary_no_witness img elapsed gas _ _ _ q gate absent)]
  simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,store_same]

theorem installed_empty_absent_agrees (cfg : ClosedRegistry.Setup) (s : Store)
    (body : ClosedImage.Body) (base : World) (elapsed gas depth otherFuel : Nat)
    (ordinary : cfg.machine.pick .emptyCore "validate_empty_witness" [.ref 54 [],.ref 36 []] s =
      some (ClosedStack.makeFrame body RelationValidator.emptyCode (gas+4) [.ref 54 [],.ref 36 []] s,
        .direct "validate_empty_witness"))
    (privateSlots : LiveRelationSelect.available cfg.pin cfg.img "validate_empty_witness" = true)
    (gate : RelationValidator.emptyCheck cfg.img = true)
    (tag : ((machine cfg).eval depth (.direct "validate_empty_witness")).tagNumber "None" = 0)
    (borrow : AsMutNone ((machine cfg).eval depth (.direct "validate_empty_witness")))
    (absent : sub (s 54) [5] = some (.node "None" [])) :
    ((machine cfg).eval (depth+1) .emptyCore).call "validate_empty_witness" [.ref 54 [],.ref 36 []] s =
      (RelationValidatorCaller.install base cfg.img elapsed otherFuel (gas+4)).call
        "validate_empty_witness" [.ref 54 [],.ref 36 []] s := by
  rw [empty_no_witness_call cfg s body gas depth ordinary privateSlots tag borrow absent]
  rw [RelationValidatorCaller.reached_empty (historical_empty_no_witness cfg.img elapsed gas _ _ gate absent)]
  simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,store_same]

theorem installed_binary_absent_agrees (cfg : ClosedRegistry.Setup) (s : Store)
    (body : ClosedImage.Body) (base : World) (q : RustSearchMachine.ProductQuery)
    (elapsed gas depth otherFuel : Nat)
    (ordinary : cfg.machine.pick .binaryCore "validate_binary_witness"
      [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s =
      some (ClosedStack.makeFrame body RelationValidator.binaryCode (gas+4)
        [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s,
         .direct "validate_binary_witness"))
    (privateSlots : LiveRelationSelect.available cfg.pin cfg.img "validate_binary_witness" = true)
    (gate : RelationValidator.binaryCheck cfg.img = true)
    (tag : ((machine cfg).eval depth (.direct "validate_binary_witness")).tagNumber "None" = 0)
    (borrow : AsMutNone ((machine cfg).eval depth (.direct "validate_binary_witness")))
    (absent : sub (s 95) [5] = some (.node "None" [])) :
    ((machine cfg).eval (depth+1) .binaryCore).call "validate_binary_witness"
      [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s =
      (RelationValidatorCaller.install base cfg.img elapsed (gas+4) otherFuel).call
        "validate_binary_witness" [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s := by
  rw [binary_no_witness_call cfg s body (RelationValidator.queryValue q) gas depth
    ordinary privateSlots tag borrow absent]
  rw [RelationValidatorCaller.reached_binary (historical_binary_no_witness cfg.img elapsed gas _ _ _ q gate absent)]
  simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,store_same]

end RegexRel.OneReader.LiveRelation
