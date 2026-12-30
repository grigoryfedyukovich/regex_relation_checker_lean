import RegexRel.OneReader.EscapeLiteralEscapeDispatchSets
import RegexRel.OneReader.EscapeLiteralEscapeDispatchOther
import RegexRel.OneReader.EscapeLiteralEscapeSemantic

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RustParserStream
open RustParserLeaves
open RegexSourceLanguage
open Decimal (bound errVal)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,
      ConstructorWorld.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem fullDispatch (img : Array String) : FullDispatch img := by
  intro ok s mode input entries position cfgTail inside c lo hi self owner cfg hc hs inClass free
  by_cases h0 : c = 'd'
  · subst c
    exact Within.widen (by decide) (lowerD ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  by_cases h1 : c = 'D'
  · subst c
    exact Within.widen (by decide) (upperD ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  by_cases h2 : c = 'w'
  · subst c
    exact Within.widen (by decide) (lowerW ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  by_cases h3 : c = 'W'
  · subst c
    exact Within.widen (by decide) (upperW ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  by_cases h4 : c = 's'
  · subst c
    exact Within.widen (by decide) (lowerS ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  by_cases h5 : c = 'S'
  · subst c
    exact Within.widen (by decide) (upperS ok s mode input entries position cfgTail inside lo hi self owner cfg hc hs free)
  have n0 : 100 ≠ c.toNat := neNumeral h0
  have n1 : 68 ≠ c.toNat := neNumeral h1
  have n2 : 119 ≠ c.toNat := neNumeral h2
  have n3 : 87 ≠ c.toNat := neNumeral h3
  have n4 : 115 ≠ c.toNat := neNumeral h4
  have n5 : 83 ≠ c.toNat := neNumeral h5
  go [hc,n0,n1,n2,n3,n4,n5]
  go []
  go []
  apply otherDispatch ok _ mode input entries position cfgTail inside c lo hi
  · simpa [Store.set] using self
  · simpa [Store.set,parserOwner] using owner
  · simpa [Store.set,configOwner] using cfg
  · simpa [Store.set] using hc
  · simpa [Store.set] using hs
  · simpa [Store.set] using inClass
  · rcases free with ⟨f25,f30,f35⟩
    simp [retired,Store.set,f25,f30,f35]
  all_goals assumption

/-- The source-pinned compiler code itself computes all outputs and cursor
movement, including the three distinct drop paths. No result cell or branch
is assumed. Only standard-library calls and the narrow value-memory layout
are interpreted as E3/E4-V services. -/
theorem executeEscape_exact {img} (gate : escapeGate img = true)
    (mode : Alphabet) (input : String) (pos : Nat) (origCfg : Val) (cfgTail : List Val)
    (inside : Bool) (prev : Entry) (prior : peek input (pos-1) = some prev)
    (len : (charIndices input).length < bound) (fit : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    executeEscape img (Cursor.parser input pos origCfg).encoded
      (.node "Config" (ScalarIntervals.tag mode :: cfgTail)) inside =
      some (escapeSpec mode inside input pos,(Cursor.parser input (bump input pos).2 origCfg).encoded,
        [.released,.released,.released]) :=
  executeEscape_with_dispatch gate (fullDispatch img) mode input pos origCfg cfgTail inside prev prior len fit bytes

theorem invokeEscape_exact {img} (gate : escapeGate img = true)
    (mode : Alphabet) (input : String) (pos : Nat) (origCfg : Val) (cfgTail : List Val)
    (inside : Bool) (prev : Entry) (prior : peek input (pos-1) = some prev)
    (len : (charIndices input).length < bound) (fit : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    invokeEscape img (Cursor.parser input pos origCfg).encoded
      (.node "Config" (ScalarIntervals.tag mode :: cfgTail)) inside =
      some (escapeSpec mode inside input pos,(Cursor.parser input (bump input pos).2 origCfg).encoded) := by
  simp [invokeEscape,executeEscape_exact gate mode input pos origCfg cfgTail inside prev prior len fit bytes]

/-- A whole-body connection to the pre-existing RustParserLeaves model. -/
theorem invokeEscape_model {img} (gate : escapeGate img = true)
    (p : Policy) (input : String) (pos : Nat) (origCfg : Val) (cfgTail : List Val)
    (inside : Bool) (prev : Entry) (prior : peek input (pos-1) = some prev)
    (len : (charIndices input).length < bound) (fit : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    invokeEscape img (Cursor.parser input pos origCfg).encoded
      (.node "Config" (ScalarIntervals.tag p.alphabet :: cfgTail)) inside =
      some (encodeEscapeResult p inside ((peek input pos).map Entry.character)
        (RustParserLeaves.parseEscape p inside input pos),
        (Cursor.parser input (bump input pos).2 origCfg).encoded) := by
  rw [invokeEscape_exact gate p.alphabet input pos origCfg cfgTail inside prev prior len fit bytes,
    escapeSpec_model]

end RegexRel.OneReader.EscapeLiteral
