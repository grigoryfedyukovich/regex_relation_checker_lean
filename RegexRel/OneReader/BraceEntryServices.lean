import RegexRel.OneReader.BraceDelims

namespace RegexRel.OneReader.Brace
open RustParserStream
open RustParserNumber (parseNumber)
open Decimal (blank bound okVal errVal encodeModel)
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def owner (input : String) (pos : Nat) : Val := (Cursor.parser input pos configRef).encoded

theorem numberOk {img : Array String} (ok : syntaxCheck img = true) : Decimal.check img = true := by
  simp only [syntaxCheck,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem errorOk {img : Array String} (ok : syntaxCheck img = true) :
    FrontendErrors.newCheck img = true ∧ FrontendErrors.syntaxCheck img = true ∧
    Leaves.Id.spanNew.capture.check img = true := by
  have er := (Decimal.available (numberOk ok)).2.2.2.2.2
  simp only [Decimal.errorsCheck,Bool.and_eq_true] at er
  exact ⟨er.1.1.1, er.1.1.2, er.2⟩

theorem bump_call {img : Array String} (ok : syntaxCheck img = true) (fuel : Nat)
    (input : String) (pos : Nat) (s : Store) (held : s 180 = owner input pos)
    (len : (charIndices input).length < bound) (fits : pos < bound) :
    (syntaxWorld img fuel).call "Parser::<'_>::bump" [.ref 180 []] s =
      some (Cursor.result (bump input pos).1,s.set 180 (owner input (bump input pos).2)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (Decimal.bumpService img (privateParser s)).map (fun (v,t) => (v,s.set 180 (t 40))) = _
  rw [Decimal.bumpService_exact (numberOk ok) input pos configRef _ (by simp [privateParser,Store.set,parserOwner,held,owner]) len fits]
  rfl

theorem peek_call {img : Array String} (ok : syntaxCheck img = true) (fuel : Nat)
    (input : String) (pos : Nat) (s : Store) (held : s 180 = owner input pos)
    (len : (charIndices input).length < bound) (fits : pos < bound) :
    (syntaxWorld img fuel).call "Parser::<'_>::peek" [.ref 180 []] s = some (Cursor.result (peek input pos),s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (Decimal.peekService img (privateParser s)).map (fun (v,_) => (v,s)) = _
  rw [Decimal.peekService_exact (numberOk ok) input pos configRef _ (by simp [privateParser,Store.set,parserOwner,held,owner]) len fits]
  rfl

def numberAt (img : Array String) (fuel : Nat) (input : String) (pos : Nat) : Prop :=
  Decimal.runNumber img (blank.set 40 (owner input pos)) fuel =
    some ((encodeModel (parseNumber input Decimal.maximum pos)).1,
      owner input (encodeModel (parseNumber input Decimal.maximum pos)).2)

theorem number_call {img : Array String} {fuel : Nat} {input : String} {pos : Nat}
    (at_ : numberAt img fuel input pos) (s : Store) (held : s 180 = owner input pos) :
    (syntaxWorld img fuel).call "Parser::<'_>::parse_number" [.ref 180 []] s =
      some ((encodeModel (parseNumber input Decimal.maximum pos)).1,
        s.set 180 (owner input (encodeModel (parseNumber input Decimal.maximum pos)).2)) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (Decimal.runNumber img (privateParser s) fuel).map (fun (v,p) => (v,s.set 180 p)) = _
  rw [show privateParser s = blank.set 40 (owner input pos) by simp [privateParser,parserOwner,held]]
  rw [numberAt] at at_
  rw [at_]
  rfl

def numberAdequate (img : Array String) (fuel : Nat) (input : String) : Prop :=
  ∀ pos, pos ≤ input.toList.length → numberAt img fuel input pos

theorem enoughFuel {img : Array String} (ok : syntaxCheck img = true) (input : String)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    ∃ fuel, ∀ extra, numberAdequate img (fuel+extra) input := by
  suffices ∀ n, n ≤ input.toList.length →
      ∃ fuel, ∀ extra pos, pos ≤ n → numberAt img (fuel+extra) input pos by
    obtain ⟨fuel,h⟩ := this input.toList.length (Nat.le_refl _)
    exact ⟨fuel,h⟩
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨fuel,h⟩ := Decimal.linked (numberOk ok) input 0 configRef (blank.set 40 (owner input 0))
      (by simp [Store.set,owner]) len (by omega) bytes
    refine ⟨fuel,fun extra pos hp => ?_⟩
    have hp' : pos = 0 := by omega
    subst pos
    exact h extra
  | succ n ih =>
    intro inside
    obtain ⟨prior,hp⟩ := ih (by omega)
    obtain ⟨fresh,hf⟩ := Decimal.linked (numberOk ok) input (n+1) configRef (blank.set 40 (owner input (n+1)))
      (by simp [Store.set,owner]) len (by omega) bytes
    refine ⟨prior+fresh,fun extra pos within => ?_⟩
    by_cases earlier : pos ≤ n
    · simpa [Nat.add_assoc] using hp (fresh+extra) pos earlier
    · have same : pos = n+1 := by omega
      subst pos
      have eq := hf (prior+extra)
      simpa [numberAt,owner,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq

theorem expect_call (img : Array String) (fuel : Nat) (s : Store) (v : Val) :
    (syntaxWorld img fuel).call "std::option::Option::<(usize, char)>::expect" [.node "Some" [v],.str "opening brace"] s = some (v,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem okLower_call (img : Array String) (fuel : Nat) (s : Store) (v c : Val) :
    (syntaxWorld img fuel).call "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>"
      [.node "Some" [v],c] s = some (okVal v,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem okClose_call (img : Array String) (fuel : Nat) (s : Store) (v c : Val) :
    (syntaxWorld img fuel).call "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>"
      [.node "Some" [v],c] s = some (okVal v,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

theorem missing_call {img : Array String} (ok : syntaxCheck img = true) (fuel : Nat) (s : Store)
    (input : String) (pos start : Nat) (held : s 180 = owner input pos) (h2 : s 2 = .nat start)
    (len : (charIndices input).length < bound) (fits : pos < bound) :
    (syntaxWorld img fuel).call "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>"
      [.node "None" [],.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 2 [],.ref 180 []]] s =
      some (errVal (Decimal.syntaxValue lowerMessage start (currentOffset input pos) (.node "Some" [.str lowerHint])),s) := by
  have n := Decimal.available (numberOk ok)
  have m := ok
  simp only [syntaxCheck,Bool.and_eq_true] at m
  have m := missing_linked m.1.1.2 n.1 n.2.2.2.2.2 input pos start configRef len fits
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (missingService img s (.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 2 [],.ref 180 []])).map (fun e => (errVal e,s)) = _
  have ex : missingService img s (.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 2 [],.ref 180 []]) =
      runMissing img input pos start configRef := by
    simp only [missingService,Decimal.readRef,sub,h2,held,Option.bind_some]
    rfl
  rw [ex,m]
  rfl

theorem unterminated_call {img : Array String} (ok : syntaxCheck img = true) (fuel : Nat) (s : Store)
    (input : String) (start : Nat) (h2 : s 2 = .nat start) :
    (syntaxWorld img fuel).call "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>"
      [.node "None" [],.node "{closure@src/parser.rs:228:58: 228:60}" [.ref 2 [],.str input]] s =
      some (errVal (Decimal.syntaxValue unterminatedMessage start input.utf8ByteSize),s) := by
  have n := Decimal.available (numberOk ok)
  have m := ok
  simp only [syntaxCheck,Bool.and_eq_true] at m
  have m := unterminated_linked m.1.2 n.2.2.2.2.2 input start
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  change (unterminatedService img s (.node "{closure@src/parser.rs:228:58: 228:60}" [.ref 2 [],.str input])).map (fun e => (errVal e,s)) = _
  have ex : unterminatedService img s (.node "{closure@src/parser.rs:228:58: 228:60}" [.ref 2 [],.str input]) =
      runUnterminated img input start := by
    simp only [unterminatedService,Decimal.readRef,sub,h2,Option.bind_some]
    rfl
  rw [ex,m]
  rfl

theorem branchLower (img : Array String) (fuel : Nat) (s : Store) (v : Val) :
    (syntaxWorld img fuel).call "<Result<std::option::Option<usize>, FrontendError> as Try>::branch" [v] s = (tryBranch v).map (·,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl
theorem branchNat (img : Array String) (fuel : Nat) (s : Store) (v : Val) :
    (syntaxWorld img fuel).call "<Result<usize, FrontendError> as Try>::branch" [v] s = (tryBranch v).map (·,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl
theorem branchChar (img : Array String) (fuel : Nat) (s : Store) (v : Val) :
    (syntaxWorld img fuel).call "<Result<(usize, char), FrontendError> as Try>::branch" [v] s = (tryBranch v).map (·,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl
theorem residual (img : Array String) (fuel : Nat) (s : Store) (e : Val) :
    (syntaxWorld img fuel).call "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [errVal e] s = some (errVal e,s) := by
  simp only [syntaxWorld,List.mem_cons,List.not_mem_nil,or_false,String.reduceEq,or_self,false_or,true_or,↓reduceIte]
  rfl

end RegexRel.OneReader.Brace
