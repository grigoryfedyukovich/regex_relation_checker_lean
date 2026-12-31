import RegexRel.OneReader.ParserAtomNextClassFailure
import RegexRel.OneReader.ParserAtomNextGroupSource

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem classSpec_failureSite (p : Policy) (input : String) (pos : Nat) (entry : Entry)
    (read : peek input pos = some entry) (fault : ParserSites.Fault)
    (failed : ParserSites.classAt p input pos = .error fault) :
    ∃ stop, stop ≤ input.toList.length ∧
      classSpec p.alphabet input (pos+1) entry.offset =
        some (err (Brace.rawError fault.report),stop) := by
  have step := bump_success input pos entry read
  unfold ParserSites.classAt at failed
  split at failed
  next bad br =>
    have eq := Except.error.inj failed
    subst bad
    let neg := hasCaret input (pos+1)
    let body := if neg then pos+1+1 else pos+1
    have bodyBound : body ≤ input.toList.length := by
      by_cases choose : neg = true
      · simp [body,choose]
        have look : hasCaret input (pos+1) = true := choose
        unfold hasCaret at look
        cases next : peek input (pos+1) with
        | none => simp [next] at look
        | some x =>
          have := (bump_success input (pos+1) x next).2.1
          omega
      · simp [body,choose]; omega
    have negEq : RustParserClass.startsNegated input pos = neg := rfl
    have bodyEq : pos + (if RustParserClass.startsNegated input pos then 2 else 1) = body := by
      rw [negEq]; unfold body; cases neg <;> simp <;> omega
    unfold ParserSites.bracketAt at br
    dsimp only at br
    rw [bodyEq] at br
    cases walk : ParserSites.walkAt p input pos (input.toList.length+1) false body with
    | ok x => simp [walk,bind,Except.bind,pure,Except.pure] at br
    | error f =>
      have eq : f = fault := by simpa [walk,bind,Except.bind] using br
      subst f
      obtain ⟨stop,stopBound,ran⟩ := classLoopFailureSite p input pos neg (input.toList.length+1) false body []
        bodyBound (by omega) fault walk
      exact ⟨stop,stopBound,by simpa [classSpec,step.2.2.1,neg,body] using ran⟩
  next => contradiction

end RegexRel.OneReader.ClassParser

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-- Exact raw diagnostic and bounded owner for any failing old source
character class, executed by the entire actual atom body. -/
theorem runAtomClassFailureModel {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (isClass : e.character = '[')
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (fault : ParserSites.Fault) (failed : ParserSites.classAt p input pos = .error fault)
    (alt : AltCall) :
    ∃ stop clip classFuel fuel, stop ≤ input.toList.length ∧
      ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
          some (err (Brace.rawError fault.report),ownerValue input stop) := by
  have g : readyCheck img = true := by simp only [groupCheck,Bool.and_eq_true] at gate; exact gate.1.1
  have ng : ∀ x, peek input pos = some x → leafTarget x.character ≠ 17 := by
    intro x same
    rw [read] at same
    cases Option.some.inj same
    rw [isClass]; decide
  obtain ⟨stop,bnd,spec⟩ := classSpec_failureSite p input pos e read fault failed
  have leaf : leafSpec p.alphabet p.dotMatchesNewline input pos =
    some (err (Brace.rawError fault.report),stop) := by
    simpa [leafSpec,read,isClass,leafTarget] using spec
  obtain ⟨out,next,clip,classFuel,fuel,actual,ran⟩ := runLeafNonGroupExact g input pos
    p.alphabet a b c p.dotMatchesNewline rest len scalarFits fits bytes ng
  rw [leaf] at actual
  have eq := Option.some.inj actual
  have pair := Prod.mk.inj eq
  obtain ⟨eqOut,eqNext⟩ := pair
  subst out next
  exact ⟨stop,clip,classFuel,fuel,bnd,leafIntoGroup gate clip classFuel fuel alt _ _ _ _ (by simpa using ran 0)⟩

end RegexRel.OneReader.ParserAtomLeaves
