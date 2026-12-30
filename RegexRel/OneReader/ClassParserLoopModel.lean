import RegexRel.OneReader.ClassParserTrace
import RegexRel.OneReader.ClassParserAtomAudit
import RegexRel.OneReader.ClassParserItemModel
import RegexRel.OneReader.ClassParserModelBase

import RegexRel.OneReader.ClassParserLoopSpec

/-! Independent finite executable class-result model, covering both
success and precise diagnostics. It consumes syntax through pure atomSpec,
not through a compiled execution oracle. Its totality on finite input is
proved by strict scalar-cursor progress. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (canExtendRange)
open RustCharsetPrimitives (u32Max)
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

theorem range_second_exists (input : String) (pos : Nat) (select : canExtendRange input pos = true) :
    ∃ e, peek input (pos+1) = some e := by
  unfold canExtendRange at select
  cases h : peek input pos with
  | none => simp [h] at select
  | some entry =>
    cases h' : peekN input pos 1 with
    | none => simp [h,h'] at select
    | some e => exact ⟨e,h'⟩

theorem atomAudit_shape {img : Array String} (g : AtomReadyGate img) (bridge : EscapeTotalBridge img)
    (closureOk : EscapeLiteralCode.classEofCheck img = true) (errorsOk : Decimal.errorsCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    atomAudit img (cfgValue mode fields) input pos start seen (atomSpec mode input pos start seen).1
      (ownerValue input (atomNext input pos seen)) := by
  obtain ⟨log,ran⟩ := atomAuditExact g bridge closureOk errorsOk mode fields input pos start seen len fits bytes
  exact ⟨log,by simpa [atomSpec_next] using ran⟩

theorem classLoopSpec_trace {img : Array String} (g : ClassModelReady img) (bridge : EscapeTotalBridge img)
    (closureOk : EscapeLiteralCode.classEofCheck img = true) (errorsOk : Decimal.errorsCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (start : Nat) (negated : Bool)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    (fuel : Nat) (seen : Bool) (pos : Nat) (acc : List Interval)
    (bounded : pos ≤ input.toList.length) (room : input.toList.length-pos+1 ≤ fuel) (accOK : AccOK acc) :
    ∃ out stop clipFuel, classLoopSpec mode input start negated fuel seen pos acc = some (out,stop) ∧
      ClassTrace img input start mode fields negated clipFuel seen pos acc out (ownerValue input stop) := by
  induction fuel generalizing seen pos acc with
  | zero => omega
  | succ fuel ih =>
    have fits : readBound input pos := by unfold readBound; omega
    cases read : peek input pos with
    | none =>
      exact ⟨_,pos,0,by simp [classLoopSpec,read],.eof read fits⟩
    | some entry =>
      by_cases closing : (seen && entry.character == ']') = true
      · have both : seen = true ∧ entry.character = ']' := by simpa using closing
        obtain ⟨seenEq,right⟩ := both
        subst seen
        have shape : entry = ⟨entry.offset,']'⟩ := by cases entry; simp_all
        have step := bump_success input pos entry read
        have width : entry.character.utf8Size = 1 := by simp [right]; rfl
        have endByte : currentOffset input (pos+1) = entry.offset+1 := by rw [step.2.2.2.1,width]
        have offsetFits : entry.offset+1 < 2^64 := by
          rw [←endByte]; exact (offset_bounded input _).trans_lt bytes
        obtain ⟨clip,view⟩ := finalView g mode negated acc accOK
        exact ⟨_,pos+1,clip,by simp [classLoopSpec,read,right],
          .close (by rw [←shape]; exact read) fits offsetFits view⟩
      · have canOpen : entry.character ≠ ']' ∨ seen = false := by
          by_cases close : entry.character = ']'
          · right; cases seen <;> simp_all
          · exact Or.inl close
        let after := atomNext input pos seen
        have progress := atomNext_progress input pos seen entry read
        have afterFits : readBound input after := by unfold readBound; dsimp [after]; omega
        have audited := atomAudit_shape g.atom bridge closureOk errorsOk mode fields input pos start seen len fits bytes
        have shape := atomSpec_shape mode input pos start seen
        generalize specEq : (atomSpec mode input pos start seen).1 = v at shape audited
        cases shape with
        | error reason =>
          exact ⟨err reason,after,0,by simp [classLoopSpec,read,closing,specEq,err,after],
            .firstError read canOpen fits audited⟩
        | value xs literal a b itemOK =>
          by_cases select : canExtendRange input after = true
          · obtain ⟨h,dash⟩ := range_has_hyphen input after select
            obtain ⟨secondEntry,secondRead⟩ := range_second_exists input after select
            let last := atomNext input (after+1) true
            have progress2 := atomNext_progress input (after+1) true secondEntry secondRead
            have lastFits : after+1+1 < 2^64 := by dsimp [after]; omega
            have audited2 := atomAudit_shape g.atom bridge closureOk errorsOk mode fields input (after+1) start true len lastFits bytes
            have shape2 := atomSpec_shape mode input (after+1) start true
            generalize specEq2 : (atomSpec mode input (after+1) start true).1 = w at shape2 audited2
            cases shape2 with
            | error reason =>
              exact ⟨err reason,last,0,by simp [classLoopSpec,read,closing,specEq,specEq2,ok,atomValue,span,err,after,select,dash,last],
                .secondError read canOpen fits afterFits audited select dash audited2⟩
            | value ys right c e lastOK =>
              cases literal with
              | none =>
                exact ⟨_,last,0,by simp [classLoopSpec,read,closing,specEq,specEq2,ok,atomValue,opt,span,after,select,dash,last,literalEndpointsMessage],
                  .nonLiteral read canOpen fits afterFits audited select dash audited2 (.inl rfl)⟩
              | some l =>
                cases right with
                | none =>
                  exact ⟨_,last,0,by simp [classLoopSpec,read,closing,specEq,specEq2,ok,atomValue,opt,span,after,select,dash,last,literalEndpointsMessage],
                    .nonLiteral read canOpen fits afterFits audited select dash audited2 (.inr rfl)⟩
                | some r =>
                  by_cases reverse : r.toNat < l.toNat
                  · exact ⟨_,last,0,by simp [classLoopSpec,read,closing,specEq,specEq2,ok,atomValue,opt,span,after,select,dash,last,reverse],
                      .reversed read canOpen fits afterFits audited select dash audited2 reverse⟩
                  · have order : l.toNat ≤ r.toNat := by omega
                    have rangeOK := rangeAcc l r order
                    have built := EscapeLiteral.ConstructorWorld.orderedInterval_exact g.interval g.intervalNew g.normal l r order
                    obtain ⟨out,stop,clip,ran,tail⟩ := ih true last (RustCharsetUnion.union u32Max acc [⟨l.toNat,r.toNat⟩])
                      progress2.2 (by dsimp [last,after] at *; omega) (unionAcc _ _ accOK rangeOK)
                    exact ⟨out,stop,clip,by simp [classLoopSpec,read,closing,specEq,specEq2,ok,atomValue,opt,span,after,select,dash,last,reverse,ran],
                      .range read canOpen fits afterFits audited select dash audited2 order built accOK rangeOK tail⟩
          · have no : canExtendRange input after = false := Bool.eq_false_iff.mpr select
            obtain ⟨out,stop,clip,ran,tail⟩ := ih true after (RustCharsetUnion.union u32Max acc xs)
              progress.2 (by dsimp [after] at *; omega) (unionAcc _ _ accOK itemOK)
            exact ⟨out,stop,clip,by simp [classLoopSpec,read,closing,specEq,ok,atomValue,opt,span,after,no,decodeCharset_exact,ran],
              .unit read canOpen fits afterFits audited no accOK itemOK tail⟩

/-- All-class-result theorem, including diagnostic output and owner cursor.
Only finite input, machine-word bounds, and actual body gates are needed. -/
theorem classSpec_exact {img : Array String} (g : ClassModelReady img) (bridge : EscapeTotalBridge img)
    (closureOk : EscapeLiteralCode.classEofCheck img = true) (errorsOk : Decimal.errorsCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (start pos : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (bounded : pos ≤ input.toList.length) :
    ∃ out stop clip fuel, classSpec mode input pos start = some (out,stop) ∧
      ∀ extra, checkedClass img clip (fuel+extra) (ownerValue input pos) (cfgValue mode fields) start =
        some (out,ownerValue input stop) := by
  let body := if hasCaret input pos then pos+1 else pos
  have within : body ≤ input.toList.length := by
    unfold body
    by_cases caret : hasCaret input pos = true
    · rw [caret]; simp
      unfold hasCaret at caret
      cases read : peek input pos with
      | none => simp [read] at caret
      | some e =>
        have step := bump_success input pos e read
        omega
    · simp [caret,bounded]
  obtain ⟨out,stop,clip,ran,trace⟩ := classLoopSpec_trace g bridge closureOk errorsOk mode fields input start
    (hasCaret input pos) len scalarFits bytes (input.toList.length+1) false body [] within (by omega) emptyAcc
  obtain ⟨fuel,actual⟩ := classTrace_run g.cls input pos start mode fields clip len (by omega) _ _ trace
  exact ⟨out,stop,clip,fuel,ran,actual⟩

end RegexRel.OneReader.ClassParser
