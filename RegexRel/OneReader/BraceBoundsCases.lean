import RegexRel.OneReader.BraceBounds

namespace RegexRel.OneReader.Brace
open Decimal (blank bound optionVal okVal errVal syntaxValue)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,tags_exact,Store.set,parserOwner,configOwner,configRef,configValue,
      format_call,mustuse_call,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem reversed_suffix {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (syn : FrontendErrors.syntaxCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start close : Nat) (owner : Val) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (held : s parserOwner = owner) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 52 s
      (resultAt (errVal (syntaxValue "repetition upper bound is smaller than lower bound" start (close+1))) owner) := by
  have held' : s 180 = owner := held
  have added := fixedAdd close 1 fits
  go [h49,added]
  go [h2,span_call sp]
  go [syntax_call ok syn]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held']

-- Reduction-only equations for the formatting library contracts. The
-- symbolic argument comes from the live referenced place, not a supplied result.
theorem display_eq (img : Array String) (fuel : Nat) (s : Store) (r : Val) :
    (syntaxWorld img fuel).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] s =
      (do let .nat d ← Decimal.readRef s r | none
          return (Val.node "display" [.nat d], s)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem args_eq (img : Array String) (fuel : Nat) (s : Store) (bytes : String) (r : Val) :
    (syntaxWorld img fuel).call "Arguments::<'_>::new::<59, 2>" [.str bytes,r] s =
      (do let .node "[]" vs ← Decimal.readRef s r | none
          let v ← fmtArguments "Arguments::<'_>::new::<59, 2>" bytes vs
          return (v,s)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem upper_fmt (u m : Nat) :
    fmtArguments "Arguments::<'_>::new::<59, 2>" "b\"\\x17repetition upper bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00"
      [.node "display" [.nat u],.node "display" [.nat m]] = some (.node "FmtArgs" [.str (MatchCLI.limitText m 0 (some u))]) := by
  rfl

theorem lower_fmt (l m : Nat) :
    fmtArguments "Arguments::<'_>::new::<59, 2>" "b\"\\x17repetition lower bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00"
      [.node "display" [.nat l],.node "display" [.nat m]] = some (.node "FmtArgs" [.str (MatchCLI.limitText m l none)]) := by
  rfl

theorem upper_limit_suffix_on {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (unsupported : FrontendErrors.unsupportedCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start close upper maximum : Nat) (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h75 : s 75 = .nat upper)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : sub (s 181) [3] = some (.nat maximum)) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 57 s
      (resultAt (errVal (unsupportedValue (MatchCLI.limitText maximum 0 (some upper)) start (close+1)))
        (.node "Parser" [input,chars,.nat pos,configRef])) := by
  have added := fixedAdd close 1 fits
  go [self,held,cfg,h75,display_eq,Decimal.readRef]
  go [cfg,display_eq,Decimal.readRef]
  go [args_eq,Decimal.readRef,upper_fmt]
  go []
  go []
  go [h49,added]
  go [h2,span_call sp]
  go [unsupported_call ok unsupported]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held]

theorem upper_limit_suffix {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (unsupported : FrontendErrors.unsupportedCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start close upper maximum : Nat) (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h75 : s 75 = .nat upper)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : s 181 = configValue maximum) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 57 s
      (resultAt (errVal (unsupportedValue (MatchCLI.limitText maximum 0 (some upper)) start (close+1)))
        (.node "Parser" [input,chars,.nat pos,configRef])) :=
  upper_limit_suffix_on fuel s ok unsupported sp start close upper maximum input chars pos self h2 h49 h75 held
    (by simpa [cfg] using (show sub (configValue maximum) [3] = some (.nat maximum) from rfl)) fits

theorem lower_limit_suffix_on {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (unsupported : FrontendErrors.unsupportedCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start close lo maximum : Nat) (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h6 : s 6 = .nat lo)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : sub (s 181) [3] = some (.nat maximum)) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 66 s
      (resultAt (errVal (unsupportedValue (MatchCLI.limitText maximum lo none) start (close+1)))
        (.node "Parser" [input,chars,.nat pos,configRef])) := by
  have added := fixedAdd close 1 fits
  go [self,held,cfg,h6,display_eq,Decimal.readRef]
  go [cfg,display_eq,Decimal.readRef]
  go [args_eq,Decimal.readRef,lower_fmt]
  go []
  go []
  go [h49,added]
  go [h2,span_call sp]
  go [unsupported_call ok unsupported]
  go []
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,errVal,Store.set,parserOwner,held]

theorem lower_limit_suffix {img : Array String} (fuel : Nat) (s : Store)
    (ok : FrontendErrors.newCheck img = true) (unsupported : FrontendErrors.unsupportedCheck img = true)
    (sp : Leaves.Id.spanNew.capture.check img = true)
    (start close lo maximum : Nat) (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h6 : s 6 = .nat lo)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : s 181 = configValue maximum) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 66 s
      (resultAt (errVal (unsupportedValue (MatchCLI.limitText maximum lo none) start (close+1)))
        (.node "Parser" [input,chars,.nat pos,configRef])) :=
  lower_limit_suffix_on fuel s ok unsupported sp start close lo maximum input chars pos self h2 h49 h6 held
    (by simpa [cfg] using (show sub (configValue maximum) [3] = some (.nat maximum) from rfl)) fits

theorem bounds_suffix_on {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (start close lo maximum : Nat) (hi : Option Nat)
    (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h6 : s 6 = .nat lo) (h20 : s 20 = optionVal hi)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : sub (s 181) [3] = some (.nat maximum)) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 49 s
      (resultAt (boundsValue start (close+1) lo hi maximum)
        (.node "Parser" [input,chars,.nat pos,configRef])) := by
  simp only [syntaxCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,numberOk⟩,_⟩,_⟩,unsupportedOk⟩ := ok
  have er := (Decimal.available numberOk).2.2.2.2.2
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  obtain ⟨⟨⟨newOk,synOk⟩,hintOk⟩,spanOk⟩ := er
  cases hi with
  | none =>
    go [h20,optionVal]
    by_cases limit : maximum < lo
    · go [self,held,cfg,h6,binaryValue,binary,limit]
      simp only [boundsValue,limit,if_pos]
      apply lower_limit_suffix_on _ _ newOk unsupportedOk spanOk <;> simp [Store.set,self,h2,h49,h6,held,cfg,fits]
    · go [self,held,cfg,h6,binaryValue,binary,limit]
      simp only [boundsValue,limit,if_false]
      apply accepted_suffix <;> simp [Store.set,h49,h6,h20,parserOwner,held,fits]
  | some n =>
    go [h20,optionVal]
    by_cases reversed : n < lo
    · go [h20,h6,optionVal,binaryValue,binary,reversed]
      simp only [boundsValue,reversed,if_pos]
      apply reversed_suffix _ _ newOk synOk spanOk <;> simp [Store.set,h2,h49,parserOwner,held,fits]
    · go [h20,h6,optionVal,binaryValue,binary,reversed]
      by_cases limit : maximum < n
      · go [self,held,cfg,binaryValue,binary,limit]
        simp only [boundsValue,reversed,limit,if_false,if_pos]
        apply upper_limit_suffix_on _ _ newOk unsupportedOk spanOk <;> simp [Store.set,self,h2,h49,held,cfg,fits]
      · go [self,held,cfg,binaryValue,binary,limit]
        simp only [boundsValue,reversed,limit,if_false]
        apply accepted_suffix <;> simp [Store.set,h49,h6,h20,parserOwner,held,fits]

theorem bounds_suffix {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (start close lo maximum : Nat) (hi : Option Nat)
    (input chars : Val) (pos : Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start) (h49 : s 49 = .nat close)
    (h6 : s 6 = .nat lo) (h20 : s 20 = optionVal hi)
    (held : s 180 = .node "Parser" [input,chars,.nat pos,configRef])
    (cfg : s 181 = configValue maximum) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 49 s
      (resultAt (boundsValue start (close+1) lo hi maximum)
        (.node "Parser" [input,chars,.nat pos,configRef])) :=
  bounds_suffix_on ok fuel s start close lo maximum hi input chars pos self h2 h49 h6 h20 held
    (by simpa [cfg] using (show sub (configValue maximum) [3] = some (.nat maximum) from rfl)) fits

end RegexRel.OneReader.Brace
