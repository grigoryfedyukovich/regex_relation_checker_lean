import RegexRel.OneReader.EscapeLiteralSteps
import RegexRel.RustParserLeaves
import RegexRel.ParserSites

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RustParserStream RustParserLeaves RegexSourceLanguage
open RustAstAdapter (Span)
open Decimal (blank bound okVal errVal syntaxValue readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,promotedOwner,
      parserRef,configRef,promotedRef,formatCall,mustUseCall,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem atomEof_exact {img} (cap : atomEofCheck img = true)
    (err : Decimal.errorsCheck img = true) (input : String) :
    runAtomEof img input = some (syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize) := by
  have er := err
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  obtain ⟨⟨⟨newOk,synOk⟩,_⟩,spanOk⟩ := er
  have ran : Within (commonWorld img) atomEofCode 5 0 (atomEofFrame input)
      (fun t => t 0 = syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize) := by
    go [atomEofFrame,strLenCall]
    go [atomEofFrame,strLenCall]
    go [spanService_exact spanOk]
    go [syntaxCall_exact newOk synOk]
    exact Within.done rfl rfl rfl rfl
  obtain ⟨t,out,done⟩ := ran
  unfold runAtomEof
  rw [cap,err,atomEofLowered cap]
  simp [guard,done,out]

theorem classEof_exact {img} (cap : classEofCheck img = true)
    (err : Decimal.errorsCheck img = true) (input : String) (start : Nat) :
    runClassEof img input start = some (syntaxValue "unterminated character class" start input.utf8ByteSize) := by
  have er := err
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  obtain ⟨⟨⟨newOk,synOk⟩,_⟩,spanOk⟩ := er
  have ran : Within (commonWorld img) classEofCode 4 0 (classEofFrame input start)
      (fun t => t 0 = syntaxValue "unterminated character class" start input.utf8ByteSize) := by
    go [classEofFrame,privateStart,strLenCall]
    go [spanService_exact spanOk]
    go [syntaxCall_exact newOk synOk]
    exact Within.done rfl rfl rfl rfl
  obtain ⟨t,out,done⟩ := ran
  unfold runClassEof
  rw [cap,err,classEofLowered cap]
  simp [guard,done,out]

def literalOutput (mode : Alphabet) (c : Char) (lo hi : Nat) : Val :=
  if mode == .ascii && decide (127 < c.toNat) then rejectedLiteral c lo hi else literalValue c lo hi

theorem literal_success {img} (exprOk : Leaves.Id.exprNew.capture.check img = true)
    (s : Store) (c : Char) (lo hi : Nat) (hc : s 2 = .char c)
    (hs : s 3 = FrontendErrors.span lo hi) :
    Within (commonWorld img) literalCode 3 10 s (fun t => t 0 = literalValue c lo hi) := by
  go [hc,hs,exprCall_exact exprOk]
  go []
  refine Within.done rfl rfl rfl ?_
  simp [literalValue,okVal,Store.set]

theorem literal_declined {img} (newOk : FrontendErrors.newCheck img = true)
    (unsupOk : FrontendErrors.unsupportedCheck img = true)
    (hintOk : FrontendErrors.hintCheck img = true)
    (s : Store) (c : Char) (lo hi : Nat) (hc : s 2 = .char c)
    (hs : s 3 = FrontendErrors.span lo hi) :
    Within (commonWorld img) literalCode 8 3 s (fun t => t 0 = rejectedLiteral c lo hi) := by
  go [debugCall,readRef,hc]
  go [literalArgsCall,readRef]
  go []
  go []
  go [unsupportedStringCall_exact newOk unsupOk,hs]
  go [hintCall_exact hintOk,unicodeHint]
  go []
  refine Within.done rfl rfl rfl ?_
  simp [rejectedLiteral,unsupportedValue,errVal,unicodeHint,Store.set]

theorem promotedConst (img : Array String) :
    (commonWorld img).const "parser::Parser::<'_>::literal_expr::promoted[0]" = some promotedRef := rfl

theorem literal_exact {img} (ready : literalGate img = true)
    (mode : Alphabet) (input entries position oldCfg : Val) (cfgTail : List Val)
    (c : Char) (lo hi : Nat) :
    invokeLiteral img (.node "Parser" [input,entries,position,oldCfg])
      (.node "Config" (ScalarIntervals.tag mode :: cfgTail)) c (FrontendErrors.span lo hi) =
      some (literalOutput mode c lo hi) := by
  have all := ready
  simp only [literalGate,errorCheck,Decimal.errorsCheck,Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨litCap,promCap⟩,⟨⟨⟨⟨newOk,_⟩,hintOk⟩,_⟩,unsupOk⟩⟩,exprOk⟩,eqOk⟩ := all
  let owner := Val.node "Parser" [input,entries,position,configRef]
  let cfg := Val.node "Config" (ScalarIntervals.tag mode :: cfgTail)
  let f := literalFrame owner cfg (.node "Ascii" []) c (FrontendErrors.span lo hi)
  have ran : Within (commonWorld img) literalCode 13 0 f (fun t => t 0 = literalOutput mode c lo hi) := by
    go [promotedConst,eqCall_exact eqOk (mode := mode), readRef,
      f,literalFrame,parserFrame,owner,cfg]
    cases mode with
    | ascii =>
      go [ScalarIntervals.tag]
      by_cases h : 127 < c.toNat
      · go [ConstructorWorld.charCast,binaryValue,binary,h,f,literalFrame]
        apply Within.widen (by decide : 8 ≤ 10)
        simp only [literalOutput, h, decide_true, Bool.and_true]
        exact literal_declined newOk unsupOk hintOk _ c lo hi rfl rfl
      · go [ConstructorWorld.charCast,binaryValue,binary,h,f,literalFrame]
        apply Within.widen (by decide : 3 ≤ 10)
        simp only [literalOutput,h,decide_false,Bool.and_false]
        exact literal_success exprOk _ c lo hi rfl rfl
    | unicode =>
      go [ScalarIntervals.tag]
      apply Within.widen (by decide : 3 ≤ 11)
      change Within (commonWorld img) literalCode 3 10 _ (fun t => t 0 = literalValue c lo hi)
      exact literal_success exprOk _ c lo hi rfl rfl
  obtain ⟨t,out,done⟩ := ran
  unfold invokeLiteral
  rw [ready,promoted_exact promCap,literalLowered litCap]
  simp [guard,rebaseOwner,owner,cfg,f,done,out]

theorem runLiteral_exact {img} (ready : literalGate img = true) (mode : Alphabet)
    (input : String) (pos : Nat) (c : Char) (lo hi : Nat) :
    runLiteral img mode input pos c lo hi = some (literalOutput mode c lo hi) := by
  simp only [runLiteral, Cursor.parser, LinkedBodies.ParserState.encoded, config]
  exact literal_exact ready mode _ _ _ _ _ c lo hi

theorem literalMessage_model (c : Char) : literalMessage c = MatchCLI.outside c := rfl

theorem admitted_iff (p : Policy) (c : Char) :
    acceptsChar p c = !(p.alphabet == .ascii && decide (127 < c.toNat)) := by
  cases e : p.alphabet with
  | ascii =>
    by_cases h : c.toNat ≤ 127
    · have ng : ¬ 127 < c.toNat := by omega
      simp [acceptsChar,e,Alphabet.admits,RustDebugChar.ofChar,h,ng]
    · have gt : 127 < c.toNat := by omega
      simp [acceptsChar,e,Alphabet.admits,RustDebugChar.ofChar,h,gt]
  | unicode =>
    simp [acceptsChar,e,Alphabet.admits,RustDebugChar.ofChar]

def encodeLiteralLeaf (p : Policy) (c : Char) (sp : Span) (next : Nat) : Val :=
  match RustParserLeaves.literal p c sp next with
  | .ok v => literalValue c v.span.start v.span.stop
  | .error f => rejectedLiteral c f.span.start f.span.stop

theorem literal_model {img} (ready : literalGate img = true) (p : Policy)
    (input : String) (pos next : Nat) (c : Char) (sp : Span) :
    runLiteral img p.alphabet input pos c sp.start sp.stop =
      some (encodeLiteralLeaf p c sp next) := by
  rw [runLiteral_exact ready]
  unfold encodeLiteralLeaf RustParserLeaves.literal literalOutput
  rw [admitted_iff]
  generalize (p.alphabet == .ascii && decide (127 < c.toNat)) = b
  cases b <;> rfl

end RegexRel.OneReader.EscapeLiteral
