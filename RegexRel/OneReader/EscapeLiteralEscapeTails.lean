import RegexRel.OneReader.EscapeLiteralEscapeCalls

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open Decimal (blank bound errVal okVal readRef syntaxValue)
open RustParserStream
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,
      formatEscape,mustUseEscape,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem literalTail {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (c : Char) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 41 = .char c) (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 2 62 s
      (resultAt (literalOutput mode c lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  let u := (s.set 58 (.ref 180 [])).set 59 (.char c)
  have litCall := literalEscape ok u (.ref 180 []) (.ref 181 []) mode input entries position cfgTail
    (by simp [u,readRef,sub,Store.set,owner]) (by simp [u,readRef,sub,Store.set,cfg]) c lo hi
  go [litCall,u,readRef,hc,hs,self,owner,cfg]
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,configRef,configOwner,owner,f25,f30,f35]

theorem unknownTail {img} (ok : EscapeReady img) (s : Store) (owner : Val) (c : Char) (lo hi : Nat)
    (held : s parserOwner = owner) (hc : s 14 = .char c)
    (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 8 35 s (resultAt (refusedEscape .unknownEscape c lo hi) owner) := by
  simp only [parserOwner,configRef] at held
  go [displayEscape,readRef,hc]
  go [argsEscape,readRef,escapeFmt]
  go []
  go []
  go [unsupportedStringEscape ok,hs]
  go [hintEscape ok,escapeHint]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,held,refusedEscape,unsupportedValue,
    errVal,escapeHint,f25,f30,f35]

theorem backrefTail {img} (ok : EscapeReady img) (s : Store) (owner : Val) (c : Char) (lo hi : Nat)
    (held : s parserOwner = owner)
    (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 3 37 s (resultAt (refusedEscape .backreference c lo hi) owner) := by
  simp only [parserOwner,configRef] at held
  go [unsupportedEscape ok,hs]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,held,refusedEscape,unsupportedValue,
    errVal,f25,f30,f35]

theorem boundaryTail {img} (ok : EscapeReady img) (s : Store) (owner : Val) (lo hi : Nat)
    (held : s parserOwner = owner)
    (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 3 52 s (resultAt (refusedEscape .assertion 'b' lo hi) owner) := by
  simp only [parserOwner,configRef] at held
  go [unsupportedEscape ok,hs]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,held,refusedEscape,unsupportedValue,
    errVal,f25,f30,f35]

theorem assertionTail {img} (ok : EscapeReady img) (s : Store) (owner : Val) (c : Char) (lo hi : Nat)
    (held : s parserOwner = owner) (notB : c ≠ 'b')
    (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 3 54 s (resultAt (refusedEscape .assertion c lo hi) owner) := by
  simp only [parserOwner,configRef] at held
  go [unsupportedEscape ok,hs]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,held,refusedEscape,unsupportedValue,
    errVal,notB,f25,f30,f35]

theorem setTail {img} (ok : EscapeReady img) (s : Store) (owner : Val) (xs : List Interval) (lo hi : Nat)
    (held : s parserOwner = owner) (h21 : s 21 = .node "Some" [CharSets.charset xs])
    (hs : s 17 = FrontendErrors.span lo hi) (free : retired s) :
    Within (escapeWorld img) escapeCode 4 31 s (resultAt (setValue xs lo hi) owner) := by
  simp only [parserOwner,configRef] at held
  go [h21]
  go [h21,hs,exprEscape ok]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,held,setValue,okVal,f25,f30,f35]

theorem trailingTail {img} (ok : EscapeReady img) (s : Store) (input : String) (entries position : Val)
    (lo : Nat) (self : s 1 = parserRef) (h3 : s 3 = .nat lo)
    (held : s parserOwner = .node "Parser" [.str input,entries,position,configRef]) (free : retired s) :
    Within (escapeWorld img) escapeCode 5 11 s
      (resultAt (errVal (syntaxValue "trailing backslash" lo input.utf8ByteSize))
        (.node "Parser" [.str input,entries,position,configRef])) := by
  simp only [parserOwner,parserRef,configRef] at self held
  go [strLenEscape,self,held]
  go [h3,spanEscape ok]
  go [syntaxEscape ok]
  go []
  refine Within.done rfl rfl rfl ?_
  rcases free with ⟨f25,f30,f35⟩
  simp [resultAt,retired,Store.set,parserOwner,configOwner,configRef,held,errVal,f25,f30,f35]

end RegexRel.OneReader.EscapeLiteral
