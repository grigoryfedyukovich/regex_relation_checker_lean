import RegexRel.OneReader.ParserAtomNextClassItemSite

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (token canExtendRange readItem)
open RustParserRecursive (nextChar)
open RegexSourceLanguage (Policy ClassToken Diagnostic Escape acceptsChar ClassItem)
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/- The old walk and the actual independent class loop have the same first
diagnostic, with full span and hint. The accumulated set is arbitrary
because it is not inspected by any of the diagnostic paths. -/
theorem classLoopFailureSite (p : Policy) (input : String) (start : Nat) (negated : Bool)
    (fuel : Nat) (seen : Bool) (pos : Nat) (acc : List Interval)
    (bounded : pos ≤ input.toList.length) (room : input.toList.length < pos + fuel)
    (fault : ParserSites.Fault)
    (failed : ParserSites.walkAt p input start fuel seen pos = .error fault) :
    ∃ stop, stop ≤ input.toList.length ∧ classLoopSpec p.alphabet input (currentOffset input start) negated fuel seen pos acc =
      some (err (Brace.rawError fault.report),stop) := by
  induction fuel generalizing seen pos acc fault with
  | zero => omega
  | succ fuel ih =>
    rw [ParserSites.walkAt] at failed
    cases read : peek input pos with
    | none =>
      have endByte := (bump_refuses_end input pos ((end_of_input input pos).mp read)).2
      simp [read] at failed
      subst fault
      exact ⟨pos,bounded,by simp [classLoopSpec,read,ParserSites.bad,Brace.rawError,MatchCLI.place,sourceSpan,endByte,
        Decimal.syntaxValue,unterminated,FrontendErrors.error]⟩
    | some entry =>
      by_cases close : (seen && entry.character == ']') = true
      · simp [read,close] at failed
      have closing := Bool.eq_false_iff.mpr close
      simp only [read,closing,ite_false,Bool.false_eq_true] at failed
      cases first : token input pos with
      | none =>
        obtain ⟨atomFirst,nextFirst⟩ := atomSpecMissingSite p input pos (currentOffset input start) seen entry read first
        simp [readItem,first,ParserSites.incomplete] at failed
        subst fault
        have finalBound := (bump_success input pos entry read).2.1
        exact ⟨pos+1,by omega,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,err]⟩
      | some pair =>
        obtain ⟨part,after⟩ := pair
        have progress := RustParserClass.token_progress input pos after part first
        have afterEq := ParserSites.token_end input pos after part first
        obtain ⟨atomFirst,nextFirst⟩ := atomSpecTokenSite p input pos (currentOffset input start)
          seen part after entry read closing first
        cases firstInspection : ParserSites.inspectToken p (!seen) part (sourceSpan input pos after) with
        | error hit =>
          have report : fault.report = hit.output := by
            cases select : canExtendRange input after with
            | false =>
              simp [readItem,first,select,ParserSites.itemAt,firstInspection,bind,Except.bind] at failed
              subst fault; rfl
            | true =>
              cases second : token input (after+1) with
              | none =>
                simp [readItem,first,select,second,ParserSites.incomplete,firstInspection] at failed
                subst fault; rfl
              | some pair =>
                obtain ⟨right,last⟩ := pair
                simp [readItem,first,select,second,ParserSites.itemAt,ParserSites.rangeAt,
                  ← afterEq,firstInspection,bind,Except.bind] at failed
                subst fault; rfl
          exact ⟨after,progress.2,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,tokenSiteValue,firstInspection,err,report]⟩
        | ok left =>
          cases select : canExtendRange input after with
          | false =>
            simp [readItem,first,select,ParserSites.itemAt,firstInspection,bind,Except.bind] at failed
            cases left with
            | literal c =>
              simp [pure,Except.pure] at failed
              cases tail : ParserSites.walkAt p input start fuel true after with
              | ok x => simp [tail,Except.map] at failed
              | error f =>
                simp [tail,Except.map] at failed
                subst f
                obtain ⟨stop,stopBound,ran⟩ := ih true after (RustCharsetUnion.union u32Max acc (leafSet p (.literal c)))
                  progress.2 (by omega) fault tail
                exact ⟨stop,stopBound,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,tokenSiteValue,firstInspection,
                  ok,atomValue,span,opt,leafLiteral,select,decodeCharset_exact,ran]⟩
            | charSet set =>
              simp [pure,Except.pure] at failed
              cases tail : ParserSites.walkAt p input start fuel true after with
              | ok x => simp [tail,Except.map] at failed
              | error f =>
                simp [tail,Except.map] at failed
                subst f
                obtain ⟨stop,stopBound,ran⟩ := ih true after (RustCharsetUnion.union u32Max acc (leafSet p (.charSet set)))
                  progress.2 (by omega) fault tail
                exact ⟨stop,stopBound,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,tokenSiteValue,firstInspection,
                  ok,atomValue,span,opt,leafLiteral,select,decodeCharset_exact,ran]⟩
          | true =>
            obtain ⟨dash,secondEntry,dashRead,dashChr,secondRead,notClosing⟩ := rangeSiteLook input after select
            have dashOffset := (bump_success input after dash dashRead).2.2.1
            cases second : token input (after+1) with
            | none =>
              obtain ⟨atomLast,nextLast⟩ := atomSpecMissingSite p input (after+1)
                (currentOffset input start) true secondEntry secondRead second
              simp [readItem,first,select,second,ParserSites.incomplete,firstInspection] at failed
              subst fault
              have finalBound := (bump_success input (after+1) secondEntry secondRead).2.1
              refine ⟨after+1+1,by omega,?_⟩
              cases left <;> simp [classLoopSpec,read,closing,atomFirst,nextFirst,atomLast,nextLast,
                tokenSiteValue,firstInspection,ok,err,atomValue,span,opt,leafLiteral,select,dashRead]
            | some pair =>
              obtain ⟨right,last⟩ := pair
              have progress2 := RustParserClass.token_progress input (after+1) last right second
              obtain ⟨atomLast,nextLast⟩ := atomSpecTokenSite p input (after+1) (currentOffset input start)
                true right last secondEntry secondRead notClosing second
              cases secondInspection : ParserSites.inspectToken p false right (sourceSpan input (after+1) last) with
              | error hit =>
                simp [readItem,first,select,second,ParserSites.itemAt,ParserSites.rangeAt,
                  ← afterEq,firstInspection,secondInspection,bind,Except.bind] at failed
                subst fault
                refine ⟨last,progress2.2,?_⟩
                cases left <;> simp [classLoopSpec,read,closing,atomFirst,nextFirst,atomLast,nextLast,
                  tokenSiteValue,firstInspection,secondInspection,ok,err,atomValue,span,opt,leafLiteral,select,dashRead]
              | ok rightShape =>
                simp [readItem,first,select,second,ParserSites.itemAt,ParserSites.rangeAt,
                  ← afterEq,firstInspection,secondInspection,bind,Except.bind] at failed
                cases left <;> cases rightShape
                next l r =>
                  by_cases reverse : r.toNat < l.toNat
                  · have notLE : ¬ l ≤ r := by
                      intro h
                      have : l.toNat ≤ r.toNat := h
                      omega
                    simp [ParserSites.combine,notLE] at failed
                    subst fault
                    simp only [sourceSpan] at firstInspection secondInspection
                    have less1 := byteOffsetMono input (show pos ≤ after+1 by omega)
                    have less2 := byteOffsetMono input (show after ≤ last by omega)
                    exact ⟨last,progress2.2,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,atomLast,nextLast,
                      tokenSiteValue,firstInspection,secondInspection,ok,err,atomValue,span,opt,leafLiteral,
                      select,dashRead,reverse,Nat.min_eq_left less1,Nat.max_eq_right less2,
                      Brace.rawError,MatchCLI.place,sourceSpan,Decimal.syntaxValue,FrontendErrors.error]⟩
                  · have le : l ≤ r := by change l.toNat ≤ r.toNat; omega
                    simp [ParserSites.combine,le] at failed
                    cases tail : ParserSites.walkAt p input start fuel true last with
                    | ok x => simp [tail,Except.map] at failed
                    | error f =>
                      simp [tail,Except.map] at failed
                      subst f
                      obtain ⟨stop,stopBound,ran⟩ := ih true last (RustCharsetUnion.union u32Max acc [⟨l.toNat,r.toNat⟩])
                        progress2.2 (by omega) fault tail
                      exact ⟨stop,stopBound,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,atomLast,nextLast,
                        tokenSiteValue,firstInspection,secondInspection,ok,err,atomValue,span,opt,leafLiteral,
                        select,dashRead,reverse,ran]⟩
                all_goals
                  simp [ParserSites.combine] at failed
                  subst fault
                  simp only [sourceSpan] at firstInspection secondInspection
                  exact ⟨last,progress2.2,by simp [classLoopSpec,read,closing,atomFirst,nextFirst,atomLast,nextLast,
                    tokenSiteValue,firstInspection,secondInspection,ok,err,atomValue,span,opt,leafLiteral,
                    select,dashRead,dashOffset,Brace.rawError,MatchCLI.place,sourceSpan]⟩

end RegexRel.OneReader.ClassParser
