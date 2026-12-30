import RegexRel.OneReader.ClassParserClassRange

/-! The range-endpoint tests and both diagnostic paths. An unsupported
class-valued endpoint and a reversed literal interval use distinct spans
and diagnostics in the actual MIR. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def literalEndpointsMessage := "character-class ranges require literal endpoints"

theorem nonLiteralTail {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (newOk : FrontendErrors.newCheck img = true) (unsupportedOk : FrontendErrors.unsupportedCheck img = true)
    (s : Store) (input : String) (pos start hyphen lo hi : Nat) (cfg : Val) (negated : Bool)
    (acc : List Interval) (log : List Val) (lSet rSet lLit rLit lSpan : Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (first : s 34 = atomValue lSet lLit lSpan) (second : s 53 = atomValue rSet rLit (span lo hi))
    (dash : s 49 = .nat hyphen) :
    Returns (classWorld img d clipFuel) classCode 51 s
      (classPost (err (FrontendErrors.error (.node "Unsupported" []) literalEndpointsMessage hyphen hi FrontendErrors.absent))
        (ownerValue input pos)) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 180 = _ at owner
  change s 190 = _ at drops
  have sp := span_exact spanOk hyphen hi
  have reason : FrontendErrors.unsupported img "character-class ranges require literal endpoints" (span hyphen hi) =
    some (FrontendErrors.error (.node "Unsupported" []) literalEndpointsMessage hyphen hi FrontendErrors.absent) :=
    FrontendErrors.unsupported_exact newOk unsupportedOk _ _ _
  class_step 51 [second,atomValue,span,dash,sp]
  change FrontendErrors.unsupported img "character-class ranges require literal endpoints" (.node "Span" [.nat hyphen,.nat hi]) = _ at reason
  class_step 54 [reason]
  class_step 55 []
  class_step 73 [second,atomValue,drops]
  class_step 74 [first,atomValue]
  class_step 75 [set,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,owner,err,literalEndpointsMessage]

@[simp] theorem rangeArgumentsCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) :
    (classWorld img d fuel).call "Arguments::<'_>::new::<31, 2>" [.str reversedTemplate,r] s =
      (do
        let .node "[]" [.node "debug" [.char a],.node "debug" [.char b]] ← readRef s r | none
        return (.node "FmtArgs" [.str (MatchCLI.reversed a b)],s)) := rfl

theorem reversedTail {img : Array String} (d : AtomDeps) (clipFuel : Nat)
    (joinOk : spanJoinCheck img = true) (newOk : FrontendErrors.newCheck img = true)
    (syntaxOk : FrontendErrors.syntaxCheck img = true)
    (s : Store) (input : String) (pos start a b c e : Nat) (cfg : Val) (negated : Bool)
    (acc : List Interval) (log : List Val) (left right : Char) (lSet rSet : Val)
    (held : LoopState s input pos start cfg negated true acc log)
    (first : s 34 = atomValue lSet (opt (some (.char left))) (span a b))
    (second : s 53 = atomValue rSet (opt (some (.char right))) (span c e))
    (lower : s 59 = .char left) (upper : s 60 = .char right) :
    Returns (classWorld img d clipFuel) classCode 56 s
      (classPost (err (FrontendErrors.error (.node "Syntax" []) (MatchCLI.reversed left right) (min a c) (max b e) FrontendErrors.absent))
        (ownerValue input pos)) := by
  obtain ⟨self,opening,neg,saw,owner,config,set,drops⟩ := held
  change s 180 = _ at owner
  change s 190 = _ at drops
  have join := spanJoin_exact joinOk a b c e
  have reason : FrontendErrors.syntaxError img (MatchCLI.reversed left right) (span (min a c) (max b e)) =
    some (FrontendErrors.error (.node "Syntax" []) (MatchCLI.reversed left right) (min a c) (max b e) FrontendErrors.absent) :=
    FrontendErrors.syntax_exact newOk syntaxOk _ _ _
  class_step 56 [lower,upper]
  class_step 58 [lower,upper]
  class_step 59 [reversedTemplate]
  class_step 60 []
  class_step 61 []
  class_step 62 [first,second,atomValue,join]
  class_step 63 [reason]
  class_step 64 []
  class_step 73 [second,atomValue,drops]
  class_step 74 [first,atomValue]
  class_step 75 [set,CharSets.charset]
  refine Returns.done classAt76 rfl rfl ?_
  simp [classPost,ownerSlot,owner,err]

end RegexRel.OneReader.ClassParser
