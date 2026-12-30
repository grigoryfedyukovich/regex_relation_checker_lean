import RegexRel.OneReader.ClassParserModelBase

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (Trace token startsNegated)
open RegexSourceLanguage (Policy ClassToken Escape)
open RustCharsetPrimitives (u32Max)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem sourceTrace_compiled {img : Array String} (g : ClassModelReady img) (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (classStart : Nat) (negated : Bool)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    {seen pos entries stop} (trace : Trace p input seen pos entries stop)
    (rawAcc modelAcc : List Interval) (rawOK : AccOK rawAcc) (modelOK : AccOK modelAcc)
    (same : ∀ c, RustIntervals.test rawAcc c = RustIntervals.test modelAcc c) :
    ∃ clipFuel, ClassTrace img input (currentOffset input classStart) p.alphabet fields negated clipFuel seen pos rawAcc
      (ok (expr (.node "CharSet" [CharSets.charset (finishAcc p.alphabet negated (modelFold p.alphabet entries modelAcc))])
        (currentOffset input classStart) (currentOffset input stop))) (ownerValue input stop) := by
  induction trace generalizing rawAcc modelAcc with
  | @close pos entry read right =>
    have step := bump_success input pos entry read
    have shape : entry = ⟨entry.offset,']'⟩ := by cases entry; simp_all
    have width : entry.character.utf8Size = 1 := by simp [right]; rfl
    have endByte : currentOffset input (pos+1) = entry.offset+1 := by rw [step.2.2.2.1,width]
    have offsetFits : entry.offset+1 < 2^64 := by
      rw [←endByte]; exact (offset_bounded input _).trans_lt bytes
    obtain ⟨fuel,view⟩ := finalView g p.alphabet negated rawAcc rawOK
    have eq := finishAcc_eq p.alphabet negated rawAcc modelAcc rawOK modelOK same
    rw [eq] at view
    refine ⟨fuel,?_⟩
    rw [endByte]
    exact .close (by rw [←shape]; exact read) (by unfold readBound; omega) offsetFits view
  | @add seen pos next stop item value entry rest read openClass parsed denoted tail ih =>
    have canOpen : entry.character ≠ ']' ∨ seen = false := by
      by_cases isClose : entry.character = ']'
      · right; cases seen <;> simp_all
      · exact Or.inl isClose
    have step := RustParserClass.item_progress input pos next item parsed
    have position : readBound input pos := by unfold readBound; omega
    cases itemPlan parsed denoted with
    | @unit part shape after picked meaning select =>
      have afterFits : readBound input next := by unfold readBound; omega
      have atom := tokenAudited g.atom bridge p fields input pos classStart next seen part shape picked meaning len position bytes
      obtain ⟨itemOK,encodedOK,matching⟩ := unitModel p seen part shape meaning
      have nextSame := unionMatching rawAcc (leafSet p shape) modelAcc _
        rawOK itemOK modelOK encodedOK same matching
      obtain ⟨fuel,later⟩ := ih _ _ (unionAcc _ _ rawOK itemOK) (unionAcc _ _ modelOK encodedOK) nextSame
      refine ⟨fuel,?_⟩
      exact .unit read canOpen position afterFits atom select rawOK itemOK later
    | @range first last after finish off l r picked pickedLast meaningFirst meaningLast select dash order =>
      have progress := RustParserClass.token_progress input pos after first picked
      have afterFits : readBound input after := by unfold readBound; omega
      have secondFits : after+1+1 < 2^64 := by omega
      have atom := tokenAudited g.atom bridge p fields input pos classStart after seen first (.literal l) picked meaningFirst len position bytes
      have atom2 := tokenAudited g.atom bridge p fields input (after+1) classStart next true last (.literal r) pickedLast meaningLast len secondFits bytes
      have itemOK := rangeAcc l r order
      have encodedRoom := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar r)
      have enc := RustCharsetAlphabet.encode_class_correct p.alphabet (.interval ⟨l.toNat,r.toNat⟩) encodedRoom
      have encodedOK : AccOK (RustCharsetAlphabet.encodeClass p.alphabet (.interval ⟨l.toNat,r.toNat⟩)) := ⟨enc.1,enc.2.1⟩
      have matching := rawRangeMeaning p l r (tokenLiteralAdmitted meaningFirst) (tokenLiteralAdmitted meaningLast) order
      have nextSame := unionMatching rawAcc _ modelAcc _ rawOK itemOK modelOK encodedOK same matching
      obtain ⟨fuel,later⟩ := ih _ _ (unionAcc _ _ rawOK itemOK) (unionAcc _ _ modelOK encodedOK) nextSame
      have made := EscapeLiteral.ConstructorWorld.orderedInterval_exact g.interval g.intervalNew g.normal l r order
      refine ⟨fuel,?_⟩
      exact .range read canOpen position afterFits atom select dash atom2 order made rawOK itemOK later

theorem classSuccess_linked {img : Array String} (g : ClassModelReady img) (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (classStart : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (ranges : List Interval) (stop : Nat)
    (parsed : RustParserClass.parseClass p input classStart = .ok (ranges,stop)) :
    ∃ clipFuel fuel, ∀ extra, checkedClass img clipFuel (fuel+extra) (ownerValue input (classStart+1))
      (cfgValue p.alphabet fields) (currentOffset input classStart) =
      some (ok (expr (.node "CharSet" [CharSets.charset ranges]) (currentOffset input classStart)
        (currentOffset input stop)),ownerValue input stop) := by
  unfold RustParserClass.parseClass at parsed
  let neg := startsNegated input classStart
  let body := classStart+(if neg then 2 else 1)
  have caret : neg = hasCaret input (classStart+1) := rfl
  have cursorEq : body = if hasCaret input (classStart+1) then classStart+1+1 else classStart+1 := by
    unfold body; rw [caret]; split <;> omega
  cases read : RustParserClass.walk p input classStart (input.toList.length+1) false body with
  | error reason => simp [neg,body,read,bind,Except.bind] at parsed
  | ok result =>
    change (do let v ← RustParserClass.walk p input classStart (input.toList.length+1) false body
               pure (RustParserClass.finish p neg v.entries,v.stop)) = .ok (ranges,stop) at parsed
    simp [read,bind,pure,Except.bind,Except.pure] at parsed
    obtain ⟨rfl,rfl⟩ := parsed
    have trace := RustParserClass.walk_trace p input classStart _ false body result read
    have progress := RustParserClass.trace_progress trace
    obtain ⟨clipFuel,compiled⟩ := sourceTrace_compiled g bridge p fields input classStart neg len scalarFits bytes trace
      [] [] emptyAcc emptyAcc (fun _ => rfl)
    rw [cursorEq] at compiled
    rw [caret] at compiled
    have outEq : finishAcc p.alphabet (hasCaret input (classStart+1)) (modelFold p.alphabet result.entries []) =
        RustParserClass.finish p neg result.entries := by rw [←caret]; rfl
    rw [outEq] at compiled
    have fits : classStart+1 < 2^64 := by rw [cursorEq] at progress; split at progress <;> omega
    obtain ⟨fuel,ran⟩ := classTrace_run g.cls input (classStart+1) (currentOffset input classStart) p.alphabet fields clipFuel
      len fits _ _ compiled
    exact ⟨clipFuel,fuel,ran⟩

end RegexRel.OneReader.ClassParser
