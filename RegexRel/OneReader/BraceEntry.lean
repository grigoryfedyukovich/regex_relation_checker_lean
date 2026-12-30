import RegexRel.OneReader.BracePrefix

namespace RegexRel.OneReader.Brace
open RustParserStream
open RustParserNumber (parseNumber)
open Decimal (blank bound optionVal okVal errVal syntaxValue encodeModel maximum)
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def bracedSpec (input : String) (pos limit : Nat) : Val × Nat :=
  let start := currentOffset input pos
  match parseNumber input maximum (pos+1) with
  | .error e => encodeModel (.error e)
  | .ok (none,next) => (errVal (syntaxValue lowerMessage start (currentOffset input next) (.node "Some" [.str lowerHint])),next)
  | .ok (some lo,next) => separatorSpec input start next lo limit

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Decimal.tags,tags_exact,Store.set,parserOwner,configOwner,configRef,configValue,
      format_call,mustuse_call,branchLower,branchNat,branchChar,tryBranch,residual,okVal,errVal,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem entry_linked_on {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (pos limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (held : s 180 = owner input pos) (cfg : sub (s 181) [3] = some (.nat limit))
    (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 0 s (encodedResult input (bracedSpec input pos limit)) := by
  obtain ⟨b,inside,off,_,_⟩ := bump_success input pos e read
  have fit : pos < bound := by omega
  have bp := bump_call ok fuel input pos s held len fit
  rw [b] at bp
  simp only [Cursor.result] at bp
  go [self,bp]
  go [expect_call]
  have number := number_call (adequate (pos+1) (by omega))
  go [self,Cursor.entry,number]
  cases scan : parseNumber input maximum (pos+1) with
  | error er =>
    simp only [scan,encodeModel]
    go []
    go []
    go []
    refine Returns.done rfl rfl rfl ?_
    simp [encodedResult,resultAt,bracedSpec,scan,encodeModel,Store.set,parserOwner,errVal]
  | ok packet =>
    obtain ⟨low,after⟩ := packet
    have cnt := RustParserNumber.parse_number_contract input maximum (pos+1) (by omega)
    rw [scan] at cnt
    have nextFit : after < bound := by have := cnt.2.1; omega
    simp only [scan,encodeModel]
    go []
    go []
    cases low with
    | none =>
      have ef (t : Store) (h : t 180 = owner input after) (st : t 2 = .nat e.offset) :=
        missing_call ok fuel t input after e.offset h st len nextFit
      go [self,Cursor.entry,ef,optionVal]
      go []
      go []
      go []
      refine Returns.done rfl rfl rfl ?_
      simp [encodedResult,resultAt,bracedSpec,scan,Store.set,parserOwner,errVal,off]
    | some lo =>
      go [self,optionVal,okLower_call]
      go []
      go []
      simp only [bracedSpec,scan,← off]
      apply separator_linked_on ok <;> simp [Store.set,self,Cursor.entry,cfg,adequate,len,clen,nextFit,bytes]

theorem entry_linked {img : Array String} (ok : syntaxCheck img = true)
    (fuel : Nat) (s : Store) (input : String) (pos limit : Nat)
    (adequate : numberAdequate img fuel input) (self : s 1 = .ref 180 [])
    (held : s 180 = owner input pos) (cfg : s 181 = configValue limit)
    (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    Returns (syntaxWorld img fuel) braceCode 0 s (encodedResult input (bracedSpec input pos limit)) :=
  entry_linked_on ok fuel s input pos limit adequate self held
    (by simpa [cfg] using (show sub (configValue limit) [3] = some (.nat limit) from rfl)) e read len clen bytes

-- The physical body runs under a single supplied fuel for every parse_number
-- invocation. The proof constructs a uniform adequate budget for all cursor
-- positions, rather than assuming either number result.
def runBracesFuelled (img : Array String) (input : String) (pos limit numberFuel bodyFuel : Nat) :
    Option (Val × Val) := do
  guard (syntaxCheck img)
  let g ← braceRead
  let t ← run (syntaxWorld img numberFuel) g bodyFuel 0 (frame input pos limit)
  return (t 0,t parserOwner)

theorem linked {img : Array String} (ok : syntaxCheck img = true)
    (input : String) (pos limit : Nat) (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < bound) (clen : input.toList.length < bound)
    (bytes : input.utf8ByteSize < bound) :
    ∃ numberFuel bodyFuel, ∀ extra, runBracesFuelled img input pos limit numberFuel (bodyFuel+extra) =
      some ((bracedSpec input pos limit).1, owner input (bracedSpec input pos limit).2) := by
  obtain ⟨nf,adequacy⟩ := enoughFuel ok input len clen bytes
  have adequate := adequacy 0
  simp only [Nat.add_zero] at adequate
  have ran := entry_linked ok nf (frame input pos limit) input pos limit adequate
    (by simp [frame,parserOwner,configOwner,Store.set]) (by simp [frame,parserOwner,configOwner,Store.set,owner])
    (by simp [frame,parserOwner,configOwner,Store.set]) e read len clen bytes
  obtain ⟨bf,t,⟨value,after⟩,finished⟩ := ran
  refine ⟨nf,bf,fun extra => ?_⟩
  have gate := ok
  simp only [syntaxCheck,Bool.and_eq_true] at gate
  unfold runBracesFuelled
  rw [ok,braceLowered gate.1.1.1.1]
  change (run (syntaxWorld img nf) braceCode (bf+extra) 0 (frame input pos limit)).bind
    (fun t => some (t 0,t parserOwner)) = _
  rw [finished extra]
  simp [value,after]

end RegexRel.OneReader.Brace
