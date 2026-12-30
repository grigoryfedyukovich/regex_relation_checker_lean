import RegexRel.OneReader.BraceBoundsCases

namespace RegexRel.OneReader.Brace
open Decimal (blank bound optionVal okVal errVal syntaxValue)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

theorem charWidth_call (img : Array String) (fuel : Nat) (s : Store) (c : Char) :
    (syntaxWorld img fuel).call "char::methods::<impl char>::len_utf8" [.char c] s = some (.nat c.utf8Size,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem strLen_call (img : Array String) (fuel : Nat) (s : Store) (input : String) :
    (syntaxWorld img fuel).call "core::str::<impl str>::len" [.str input] s = some (.nat input.utf8ByteSize,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem syntaxString_call {img : Array String} (newOk : FrontendErrors.newCheck img = true)
    (synOk : FrontendErrors.syntaxCheck img = true) (fuel : Nat) (s : Store)
    (msg : String) (start stop : Nat) :
    (syntaxWorld img fuel).call "FrontendError::syntax::<std::string::String>" [.str msg,.node "Span" [.nat start,.nat stop]] s =
      some (syntaxValue msg start stop,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (FrontendErrors.syntaxError img msg (FrontendErrors.span start stop)).map (·,s) = _
  rw [FrontendErrors.syntax_exact newOk synOk]
  rfl

theorem debug_eq (img : Array String) (fuel : Nat) (s : Store) (r : Val) :
    (syntaxWorld img fuel).call "core::fmt::rt::Argument::<'_>::new_debug::<char>" [r] s =
      (do let .char c ← Decimal.readRef s r | none
          return (Val.node "debug" [.char c], s)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem args30_eq (img : Array String) (fuel : Nat) (s : Store) (bytes : String) (r : Val) :
    (syntaxWorld img fuel).call "Arguments::<'_>::new::<30, 1>" [.str bytes,r] s =
      (do let .node "[]" vs ← Decimal.readRef s r | none
          let v ← fmtArguments "Arguments::<'_>::new::<30, 1>" bytes vs
          return (v,s)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem args23_eq (img : Array String) (fuel : Nat) (s : Store) (bytes : String) (r : Val) :
    (syntaxWorld img fuel).call "Arguments::<'_>::new::<23, 1>" [.str bytes,r] s =
      (do let .node "[]" vs ← Decimal.readRef s r | none
          let v ← fmtArguments "Arguments::<'_>::new::<23, 1>" bytes vs
          return (v,s)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem comma_fmt (c : Char) :
    fmtArguments "Arguments::<'_>::new::<30, 1>" "b\"\\x1bexpected \\',\\' or \\'}\\', found \\xc0\\x00"
      [.node "debug" [.char c]] = some (.node "FmtArgs" [.str (MatchCLI.wrongClose false c)]) := by rfl
theorem close_fmt (c : Char) :
    fmtArguments "Arguments::<'_>::new::<23, 1>" "b\"\\x14expected \\'}\\', found \\xc0\\x00"
      [.node "debug" [.char c]] = some (.node "FmtArgs" [.str (MatchCLI.wrongClose true c)]) := by rfl

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,tags_exact,Store.set,parserOwner,configOwner,configRef,configValue,
      format_call,mustuse_call,charWidth_call,strLen_call,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem wrong_separator {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (syn : FrontendErrors.syntaxCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (offset : Nat) (c : Char) (owner : Val)
    (h21 : s 21 = .node "Some" [.node "" [.nat offset,.char c]])
    (held : s 180 = owner) (fits : offset+c.utf8Size < bound) :
    Returns (syntaxWorld img fuel) braceCode 15 s
      (resultAt (errVal (syntaxValue (MatchCLI.wrongClose false c) offset (offset+c.utf8Size))) owner) := by
  have added := fixedAdd offset c.utf8Size fits
  go [h21,debug_eq,Decimal.readRef]
  go [args30_eq,Decimal.readRef,comma_fmt]
  go []
  go []
  go [h21]
  go [added]
  go [span_call sp]
  go [syntaxString_call ok syn]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held]

theorem wrong_closing {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (syn : FrontendErrors.syntaxCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (offset : Nat) (c : Char) (owner : Val)
    (h49 : s 49 = .nat offset) (h50 : s 50 = .char c)
    (held : s 180 = owner) (fits : offset+c.utf8Size < bound) :
    Returns (syntaxWorld img fuel) braceCode 40 s
      (resultAt (errVal (syntaxValue (MatchCLI.wrongClose true c) offset (offset+c.utf8Size))) owner) := by
  have added := fixedAdd offset c.utf8Size fits
  go [h50,debug_eq,Decimal.readRef]
  go [args23_eq,Decimal.readRef,close_fmt]
  go []
  go []
  go [h50]
  go [h49,added]
  go [h49,span_call sp]
  go [syntaxString_call ok syn]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held]

theorem no_separator {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (syn : FrontendErrors.syntaxCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start : Nat) (input : String) (chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start)
    (held : s 180 = .node "Parser" [.str input,chars,.nat pos,configRef]) :
    Returns (syntaxWorld img fuel) braceCode 14 s
      (resultAt (errVal (syntaxValue unterminatedMessage start input.utf8ByteSize))
        (.node "Parser" [.str input,chars,.nat pos,configRef])) := by
  go [self,held]
  go [h2,span_call sp]
  go [syntax_call ok syn]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held,unterminatedMessage]

end RegexRel.OneReader.Brace
