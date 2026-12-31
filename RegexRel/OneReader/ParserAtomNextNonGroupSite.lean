import RegexRel.OneReader.ParserAtomNextClassFailureSite
import RegexRel.OneReader.ParserAtomNextClassSuccessSite
import RegexRel.OneReader.ParserAtomNextEofSource
import RegexRel.OneReader.ParserAtomNextEscapeSite
import RegexRel.OneReader.ParserAtomNextSimpleSite

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (modelKind modelValue)
open RustParserStream
open RustParserRecursive (Parsed nextChar)
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

private theorem runAtomLeafSpec {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (input : String) (pos : Nat) (a b c : Val) (rest : List Val) (alt : AltCall)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (nongroup : ∀ e, peek input pos = some e → leafTarget e.character ≠ 17)
    (out : Val) (stop : Nat) (spec : leafSpec p.alphabet p.dotMatchesNewline input pos = some (out,stop)) :
    ∃ clip classFuel fuel, ∀ extra,
      runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) = some (out,ownerValue input stop) := by
  have base : readyCheck img = true := by simp only [groupCheck,Bool.and_eq_true] at gate; exact gate.1.1
  obtain ⟨o,s,clip,classFuel,fuel,spec',ran⟩ := runLeafNonGroupExact base input pos p.alphabet a b c
    p.dotMatchesNewline rest len scalarFits fits bytes nongroup
  rw [spec] at spec'
  obtain ⟨eqOut,eqStop⟩ := Prod.mk.inj (Option.some.inj spec')
  subst o s
  exact ⟨clip,classFuel,fuel,leafIntoGroup gate clip classFuel fuel alt _ _ _ _ (by simpa using ran 0)⟩

private theorem nongroupTarget (ch : Char) (nongroup : ch ≠ '(') : leafTarget ch ≠ 17 := by
  unfold leafTarget
  have first : ch.toNat ≠ 40 := by
    intro h
    exact nongroup (Char.toNat_inj.mp (show ch.toNat = '('.toNat from h))
  simp only [first,ite_false]
  repeat' first | split | omega

/-- Every nongroup parse_atom path now runs its actual captured instructions
and all checked first-party callees, with complete old-model AST or raw
diagnostic and bounded canonical parser cursor on both success and error. -/
theorem runAtomNonGroupModelBounded {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (input : String) (pos : Nat) (a b c : Val) (rest : List Val)
    (alt : AltCall) (inner : Nat → ParserSites.Result Parsed)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bounded : pos ≤ input.toList.length) (bytes : input.utf8ByteSize < 2^64)
    (nongroup : ∀ e, peek input pos = some e → e.character ≠ '(') :
    ∃ out stop clip classFuel fuel, stop ≤ input.toList.length ∧
      atomModelResult (ParserSites.atomStep p input inner pos) out stop ∧
      ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) = some (out,ownerValue input stop) := by
  have fits : pos < 2^64 := by omega
  cases read : peek input pos with
  | none =>
    obtain ⟨out,fuel,model,ran⟩ := runAtomEofModel gate p input pos a b c rest alt inner read len fits
    exact ⟨out,pos,0,0,fuel,bounded,model,ran⟩
  | some e =>
    have ng := nongroup e read
    have dispatch : ∀ x, peek input pos = some x → leafTarget x.character ≠ 17 :=
      fun x hx => nongroupTarget x.character (nongroup x hx)
    have step := bump_success input pos e read
    have inside : pos+1 ≤ input.toList.length := by omega
    have siteEq : ParserSites.atomStep p input inner pos = ParserSites.leafAt p input pos e.character := by
      simp [ParserSites.atomStep,nextChar,read,ng]
    by_cases isClass : e.character = '['
    · have oldEq : ParserSites.atomStep p input inner pos = ParserSites.classAt p input pos := by
        simp [siteEq,ParserSites.leafAt,isClass]
      cases parsed : ParserSites.classAt p input pos with
      | error fault =>
        obtain ⟨stop,clip,classFuel,fuel,stopBound,ran⟩ := runAtomClassFailureModel gate p a b c rest input pos e read isClass
          len scalarFits fits bytes fault parsed alt
        exact ⟨_,stop,clip,classFuel,fuel,stopBound,by simp [oldEq,parsed,atomModelResult],ran⟩
      | ok x =>
        obtain ⟨clip,classFuel,fuel,ran⟩ := runAtomClassSuccessModel gate p a b c rest input pos e read isClass
          len scalarFits fits bytes x parsed alt
        have old := ParserSites.class_eq p input pos
        rw [parsed] at old
        have leaf : RustParserRecursive.leafNode p input pos '[' = .ok x := old.symm
        have stopBound := (RustParserRecursive.leaf_consumes p input pos '[' x (by simp [nextChar,read,isClass]) leaf).2
        exact ⟨_,x.next,clip,classFuel,fuel,stopBound,by simp [oldEq,parsed,atomModelResult],ran⟩
    · by_cases esc : e.character = '\\'
      · let out := EscapeLiteral.escapeSpec p.alphabet false input (pos+1)
        let stop := (bump input (pos+1)).2
        obtain ⟨model,stopBound⟩ := escapeLeafSite p input pos inside
        have leaf : leafSpec p.alphabet p.dotMatchesNewline input pos = some (out,stop) := by
          have target : leafTarget e.character = 14 := by rw [esc]; rfl
          simp [leafSpec,read,target,out,stop]
        obtain ⟨clip,classFuel,fuel,ran⟩ := runAtomLeafSpec gate p input pos a b c rest alt len scalarFits fits bytes
          dispatch out stop leaf
        exact ⟨out,stop,clip,classFuel,fuel,stopBound,by simpa [siteEq,ParserSites.leafAt,esc,out,stop] using model,ran⟩
      · obtain ⟨out,leaf,model⟩ := simpleLeafSite p input pos e read ng isClass esc
        obtain ⟨clip,classFuel,fuel,ran⟩ := runAtomLeafSpec gate p input pos a b c rest alt len scalarFits fits bytes
          dispatch out (pos+1) leaf
        exact ⟨out,pos+1,clip,classFuel,fuel,inside,by simpa [siteEq] using model,ran⟩

end RegexRel.OneReader.ParserAtomLeaves
