import RegexRel.OneReader.BraceClose

namespace RegexRel.OneReader.Brace
open RustParserStream
open RustParserNumber (parseNumber)
open Decimal (blank bound optionVal okVal errVal syntaxValue encodeModel maximum)
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def commaSpec (input : String) (start pos lo limit : Nat) : Val × Nat :=
  match parseNumber input maximum (pos+1) with
  | .error e => encodeModel (.error e)
  | .ok (hi,close) => closeSpec input start close lo hi limit

def separatorSpec (input : String) (start pos lo limit : Nat) : Val × Nat :=
  match peek input pos with
  | none => (errVal (syntaxValue unterminatedMessage start input.utf8ByteSize),pos)
  | some e => if e.character = '}' then closeSpec input start pos lo (some lo) limit
    else if e.character = ',' then commaSpec input start pos lo limit
    else (errVal (syntaxValue (MatchCLI.wrongClose false e.character) e.offset (e.offset+e.character.utf8Size)),pos)

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,tags_exact,Store.set,parserOwner,configOwner,configRef,configValue,
      format_call,mustuse_call,branchLower,branchNat,branchChar,tryBranch,residual,okVal,errVal,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem comma_linked_on {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (h2 : s 2 = .nat start) (h6 : s 6 = .nat lo)
    (held : s 180 = owner input pos) (cfg : sub (s 181) [3] = some (.nat limit))
    (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 16 s (encodedResult input (commaSpec input start pos lo limit)) := by
  obtain ⟨b,inside,_,_,_⟩ := bump_success input pos e read
  have fit : pos < bound := by omega
  have bp := bump_call ok fuel input pos s held len fit
  rw [b] at bp
  go [self,bp]
  have number := number_call (adequate (pos+1) (by omega))
  go [self,number]
  cases scan : parseNumber input maximum (pos+1) with
  | error er =>
    simp only [scan,encodeModel]
    go []
    go []
    go []
    refine Returns.done rfl rfl rfl ?_
    simp [encodedResult,resultAt,commaSpec,scan,encodeModel,Store.set,parserOwner,errVal]
  | ok packet =>
    obtain ⟨hi,after⟩ := packet
    have cnt := RustParserNumber.parse_number_contract input maximum (pos+1) (by omega)
    rw [scan] at cnt
    have nextFit : after < bound := by have := cnt.2.1; omega
    simp only [scan,encodeModel]
    go []
    go []
    go []
    simp only [commaSpec,scan]
    apply close_linked_on ok <;> simp [Store.set,self,h2,h6,cfg,len,nextFit,bytes]

theorem comma_linked {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (h2 : s 2 = .nat start) (h6 : s 6 = .nat lo)
    (held : s 180 = owner input pos) (cfg : s 181 = configValue limit)
    (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 16 s (encodedResult input (commaSpec input start pos lo limit)) :=
  comma_linked_on ok fuel s input start pos lo limit adequate self h2 h6 held
    (by simpa [cfg] using (show sub (configValue limit) [3] = some (.nat limit) from rfl)) e read len clen bytes

theorem separator_linked_on {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (h2 : s 2 = .nat start) (h7 : s 7 = .node "Continue" [.nat lo])
    (held : s 180 = owner input pos) (cfg : sub (s 181) [3] = some (.nat limit))
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (fits : pos < bound) (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 10 s (encodedResult input (separatorSpec input start pos lo limit)) := by
  obtain ⟨newOk,synOk,spanOk⟩ := errorOk ok
  have pk (t : Store) (h : t 180 = owner input pos) := peek_call ok fuel input pos t h len fits
  go [self,h7,held,pk]
  cases read : peek input pos with
  | none =>
    simp only [read,Cursor.result]
    go []
    simp only [separatorSpec,read,encodedResult]
    apply no_separator _ _ newOk synOk spanOk <;>
      simp [Store.set,self,h2,held,owner,Cursor.parser,LinkedBodies.ParserState.encoded]
  | some e =>
    obtain ⟨_,inside,off,nextOffset,_⟩ := bump_success input pos e read
    have ofit : e.offset+e.character.utf8Size < bound := by
      rw [← nextOffset]
      exact (offset_bounded input (pos+1)).trans_lt bytes
    simp only [read,Cursor.result]
    go []
    by_cases closes : e.character = '}'
    · go [closes,Cursor.entry]
      go []
      simp only [separatorSpec,read,closes,if_pos]
      apply close_linked_on ok <;> simp [Store.set,self,h2,held,cfg,len,fits,bytes,optionVal]
    · by_cases comma : e.character = ','
      · go [comma,Cursor.entry]
        simp only [separatorSpec,read,closes,comma,if_false,if_pos]
        apply comma_linked_on ok (e := e) <;> simp [Store.set,self,h2,held,cfg,len,clen,bytes,adequate,read]
      · have nc : e.character.toNat ≠ 125 := by
          intro h
          apply closes
          exact Char.toNat_inj.mp h
        have nm : e.character.toNat ≠ 44 := by
          intro h
          apply comma
          exact Char.toNat_inj.mp h
        have nc' : (125 == e.character.toNat) = false := by simp [Ne.symm nc]
        have nm' : (44 == e.character.toNat) = false := by simp [Ne.symm nm]
        go [Cursor.entry,List.find?_cons,nc',nm']
        simp only [separatorSpec,read,closes,comma,if_false,encodedResult]
        apply wrong_separator _ _ newOk synOk spanOk <;> simp [Store.set,held,Cursor.entry,ofit]

theorem separator_linked {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (h2 : s 2 = .nat start) (h7 : s 7 = .node "Continue" [.nat lo])
    (held : s 180 = owner input pos) (cfg : s 181 = configValue limit)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (fits : pos < bound) (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 10 s (encodedResult input (separatorSpec input start pos lo limit)) :=
  separator_linked_on ok fuel s input start pos lo limit adequate self h2 h7 held
    (by simpa [cfg] using (show sub (configValue limit) [3] = some (.nat limit) from rfl)) len clen fits bytes

end RegexRel.OneReader.Brace
