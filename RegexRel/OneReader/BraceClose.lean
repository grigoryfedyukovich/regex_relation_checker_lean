import RegexRel.OneReader.BraceEntryServices

namespace RegexRel.OneReader.Brace
open RustParserStream
open Decimal (bound blank optionVal okVal errVal syntaxValue)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def closeSpec (input : String) (start pos lo : Nat) (hi : Option Nat) (maximum : Nat) : Val × Nat :=
  match peek input pos with
  | none => (errVal (syntaxValue unterminatedMessage start input.utf8ByteSize),pos)
  | some e =>
    let value := if e.character = '}' then boundsValue start (e.offset+1) lo hi maximum
      else errVal (syntaxValue (MatchCLI.wrongClose true e.character) e.offset (e.offset+e.character.utf8Size))
    (value,pos+1)

def encodedResult (input : String) (v : Val × Nat) : Store → Prop :=
  resultAt v.1 (owner input v.2)

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,tags_exact,Store.set,parserOwner,configOwner,configRef,configValue,
      format_call,mustuse_call,branchLower,branchNat,branchChar,tryBranch,residual,okVal,errVal,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem close_linked_on {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo maximum : Nat) (hi : Option Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start)
    (h6 : s 6 = .nat lo) (h20 : s 20 = optionVal hi)
    (held : s 180 = owner input pos) (cfg : sub (s 181) [3] = some (.nat maximum))
    (len : (charIndices input).length < bound) (fits : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 34 s (encodedResult input (closeSpec input start pos lo hi maximum)) := by
  have bp := bump_call ok fuel input pos s held len fits
  obtain ⟨newOk,synOk,spanOk⟩ := errorOk ok
  cases read : peek input pos with
  | none =>
    have b : bump input pos = (none,pos) := by simp [bump,read]
    rw [b] at bp
    simp only [Cursor.result] at bp
    go [self,bp]
    have ef (t : Store) (h : t 2 = .nat start) := unterminated_call ok fuel t input start h
    go [self,held,owner,Cursor.parser,LinkedBodies.ParserState.encoded,ef,h2]
    go []
    go []
    go []
    refine Returns.done rfl rfl rfl ?_
    simp [encodedResult,resultAt,closeSpec,read,Store.set,parserOwner,owner,errVal]
    rfl
  | some e =>
    obtain ⟨b,inside,offset,nextOffset,strict⟩ := bump_success input pos e read
    have ofit : e.offset + e.character.utf8Size < bound := by
      rw [← nextOffset]
      exact (offset_bounded input (pos+1)).trans_lt bytes
    rw [b] at bp
    simp only [Cursor.result] at bp
    go [self,bp]
    go [self,owner,Cursor.parser,LinkedBodies.ParserState.encoded,h2,okClose_call]
    go []
    go []
    by_cases closes : e.character = '}'
    · have one : '}'.utf8Size = 1 := by decide
      have fit1 : e.offset+1 < bound := by simpa [closes,one] using ofit
      go [Cursor.entry,closes,binaryValue,compareUnsigned,binary]
      simp only [closeSpec,read,closes,if_pos,encodedResult]
      apply bounds_suffix_on ok <;> simp [Store.set,self,h2,h6,h20,owner,Cursor.parser,LinkedBodies.ParserState.encoded,cfg,closes,Cursor.entry,fit1] <;> rfl
    · have different : e.character.toNat ≠ 125 := by
        intro h
        exact closes (Char.toNat_inj.mp h)
      have df : (e.character.toNat != 125) = true := by simp [bne,different]
      go [Cursor.entry,binaryValue,compareUnsigned,binary,different,df]
      simp only [closeSpec,read,closes,if_false,encodedResult]
      apply wrong_closing _ _ newOk synOk spanOk <;> simp [Store.set,Cursor.entry,owner,ofit] <;> rfl

theorem close_linked {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (start pos lo maximum : Nat) (hi : Option Nat)
    (self : s 1 = .ref 180 []) (h2 : s 2 = .nat start)
    (h6 : s 6 = .nat lo) (h20 : s 20 = optionVal hi)
    (held : s 180 = owner input pos) (cfg : s 181 = configValue maximum)
    (len : (charIndices input).length < bound) (fits : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 34 s (encodedResult input (closeSpec input start pos lo hi maximum)) :=
  close_linked_on ok fuel s input start pos lo maximum hi self h2 h6 h20 held
    (by simpa [cfg] using (show sub (configValue maximum) [3] = some (.nat maximum) from rfl)) len fits bytes

end RegexRel.OneReader.Brace
