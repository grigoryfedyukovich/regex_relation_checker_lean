import RegexRel.OneReader.BraceSyntaxWorld

namespace RegexRel.OneReader.Brace

open Decimal (bound blank optionVal okVal errVal syntaxValue)
open RustParserStream
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def unsupportedValue (msg : String) (start stop : Nat) : Val :=
  FrontendErrors.error (.node "Unsupported" []) msg start stop FrontendErrors.absent

def acceptedValue (lo : Nat) (hi : Option Nat) (stop : Nat) : Val :=
  okVal (.node "" [.nat lo, optionVal hi, .nat stop])

def boundsValue (start stop lo : Nat) (hi : Option Nat) (maximum : Nat) : Val :=
  match hi with
  | none => if maximum < lo then errVal (unsupportedValue (MatchCLI.limitText maximum lo none) start stop)
    else acceptedValue lo none stop
  | some n => if n < lo then errVal (syntaxValue "repetition upper bound is smaller than lower bound" start stop)
    else if maximum < n then errVal (unsupportedValue (MatchCLI.limitText maximum lo (some n)) start stop)
    else acceptedValue lo (some n) stop

theorem fixedAdd (x y : Nat) (fit : x+y < bound) :
    wordBinary "AddWithOverflow" 64 x y = some (.node "" [.nat (x+y),.bool false]) := by
  have fit' : x+y < 18446744073709551616 := fit
  have xfit : x < 18446744073709551616 := by omega
  have yfit : y < 18446744073709551616 := by omega
  have sumfit : x+y < 18446744073709551616 := fit
  simp [wordBinary,xfit,yfit,sumfit,Nat.mod_eq_of_lt sumfit,not_le.mpr sumfit]

def resultAt (v owner : Val) (t : Store) : Prop :=
  t 0 = v ∧ t parserOwner = owner

@[local simp] theorem tags_exact (img : Array String) (fuel : Nat) (n : String) :
    (syntaxWorld img fuel).tagNumber n = Decimal.tags n := rfl

theorem span_call {img : Array String} (ok : Leaves.Id.spanNew.capture.check img = true)
    (fuel : Nat) (s : Store) (start stop : Nat) :
    (syntaxWorld img fuel).call "Span::new" [.nat start,.nat stop] s =
      some (.node "Span" [.nat start,.nat stop],s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
    ((blank.set 1 (.nat start)).set 2 (.nat stop))).map (·,s) = _
  rw [Leaves.runChecked_eq _ _ _ _ ok, Leaves.spanNew_exact]
  rfl

theorem syntax_call {img : Array String} (newOk : FrontendErrors.newCheck img = true)
    (synOk : FrontendErrors.syntaxCheck img = true) (fuel : Nat) (s : Store)
    (msg : String) (start stop : Nat) :
    (syntaxWorld img fuel).call "FrontendError::syntax::<&str>" [.str msg,.node "Span" [.nat start,.nat stop]] s =
      some (syntaxValue msg start stop,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (FrontendErrors.syntaxError img msg (FrontendErrors.span start stop)).map (·,s) = _
  rw [FrontendErrors.syntax_exact newOk synOk]
  rfl

theorem unsupported_call {img : Array String} (newOk : FrontendErrors.newCheck img = true)
    (ok : FrontendErrors.unsupportedCheck img = true) (fuel : Nat) (s : Store)
    (msg : String) (start stop : Nat) :
    (syntaxWorld img fuel).call "FrontendError::unsupported::<std::string::String>"
      [.str msg,.node "Span" [.nat start,.nat stop]] s =
      some (unsupportedValue msg start stop,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (FrontendErrors.unsupported img msg (FrontendErrors.span start stop)).map (·,s) = _
  rw [FrontendErrors.unsupported_exact newOk ok]
  rfl

theorem display_call (img : Array String) (fuel : Nat) (s : Store) (r : Val) (v : Nat)
    (held : Decimal.readRef s r = some (.nat v)) :
    (syntaxWorld img fuel).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] s =
      some (.node "display" [.nat v],s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (do
    let .nat d ← Decimal.readRef s r | none
    (pure (Val.node "display" [.nat d],s) : Option (Val × Store))) = _
  rw [held]
  rfl

theorem args_call (img : Array String) (fuel : Nat) (s : Store) (bytes : String) (r : Val) (vs : List Val)
    (v : Val) (held : Decimal.readRef s r = some (.node "[]" vs))
    (fmt : fmtArguments "Arguments::<'_>::new::<59, 2>" bytes vs = some v) :
    (syntaxWorld img fuel).call "Arguments::<'_>::new::<59, 2>" [.str bytes,r] s = some (v,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (do
    let .node "[]" vs ← Decimal.readRef s r | none
    let v ← fmtArguments "Arguments::<'_>::new::<59, 2>" bytes vs
    (pure (v,s) : Option (Val × Store))) = _
  rw [held]
  simp [fmt]

@[local simp] theorem format_call (img : Array String) (fuel : Nat) (s : Store) (msg : String) :
    (syntaxWorld img fuel).call "format" [.node "FmtArgs" [.str msg]] s = some (.str msg,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

@[local simp] theorem mustuse_call (img : Array String) (fuel : Nat) (s : Store) (msg : String) :
    (syntaxWorld img fuel).call "must_use::<std::string::String>" [.str msg] s = some (.str msg,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,Store.set,parserOwner,configOwner,configRef,configValue,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem accepted_suffix {img : Array String} (fuel : Nat) (s : Store)
    (close lo : Nat) (hi : Option Nat) (owner : Val)
    (h49 : s 49 = .nat close) (h6 : s 6 = .nat lo) (h20 : s 20 = optionVal hi)
    (held : s parserOwner = owner) (fits : close+1 < bound) :
    Returns (syntaxWorld img fuel) braceCode 75 s
      (resultAt (acceptedValue lo hi (close+1)) owner) := by
  have added := fixedAdd close 1 fits
  go [added,h49,h20]
  go [h6,h20]
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,Store.set,acceptedValue,okVal,parserOwner,held]
  exact held

end RegexRel.OneReader.Brace
