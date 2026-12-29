import RegexRel.OneReader.Link

/-! Link the captured `Parser::bump` and `Parser::peek` bodies. The remaining
calls model read-only standard-library operations on the value store. -/
namespace RegexRel.OneReader.LinkedBodies

private def peekName := "Parser::<'_>::peek"
private def bumpName := "Parser::<'_>::bump"
private def derefName := "<Vec<(usize, char)> as Deref>::deref"
private def getName := "core::slice::<impl [(usize, char)]>::get::<usize>"
private def copyName := "std::option::Option::<&(usize, char)>::copied"
private def isSomeName := "std::option::Option::<(usize, char)>::is_some"

structure Capture where
  first : Nat
  entry : Nat
  signature : String
  text : List (List String × String)

def Capture.check (b : Capture) (image : Array String) : Bool :=
  let blocks := b.text.zipIdx.map fun ((stmts, term), pc) =>
    ["    bb" ++ toString pc ++ ": {"] ++ (stmts ++ [term]).map ("        " ++ ·) ++ ["    }"]
  let lines := (blocks.intersperse [""]).flatten ++ ["}"]
  b.first < b.entry && image[b.first - 1]? == some b.signature &&
    (image.extract b.first (b.entry - 1)).all
      (fun line => (line == "" || line.startsWith "    ") && !line.startsWith "    bb") &&
    (image.extract (b.entry - 1) (b.entry - 1 + lines.length)).toList == lines

def peekCapture : Capture := ⟨53957, 53965,
  "fn parser::<impl at src/parser.rs:84:1: 84:20>::peek(_1: &Parser<'_>) -> std::option::Option<(usize, char)> {",
  [(["_4 = &((*_1).1: std::vec::Vec<(usize, char)>);"],
    "_3 = <Vec<(usize, char)> as Deref>::deref(move _4) -> [return: bb1, unwind unreachable];"),
   (["_5 = copy ((*_1).2: usize);"],
    "_2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5) -> [return: bb2, unwind unreachable];"),
   ([], "_0 = std::option::Option::<&(usize, char)>::copied(move _2) -> [return: bb3, unwind unreachable];"),
   ([], "return;")]⟩

def bumpCapture : Capture := ⟨54020, 54031,
  "fn parser::<impl at src/parser.rs:84:1: 84:20>::bump(_1: &mut Parser<'_>) -> std::option::Option<(usize, char)> {",
  [(["_2 = &(*_1);"], "_0 = Parser::<'_>::peek(move _2) -> [return: bb1, unwind unreachable];"),
   (["_4 = &_0;"], "_3 = std::option::Option::<(usize, char)>::is_some(move _4) -> [return: bb2, unwind unreachable];"),
   ([], "switchInt(move _3) -> [0: bb5, otherwise: bb3];"),
   (["_5 = AddWithOverflow(copy ((*_1).2: usize), const 1_usize);"],
    "assert(!move (_5.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy ((*_1).2: usize), const 1_usize) -> [success: bb4, unwind unreachable];"),
   (["((*_1).2: usize) = move (_5.0: usize);"], "goto -> bb5;"),
   ([], "return;")]⟩

private def atLocal (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩

private def peekCode : List Code :=
  [⟨[(⟨4, []⟩, .ref ⟨1, [.deref, .field 1]⟩)], .call ⟨3, []⟩ derefName [atLocal 4] 1⟩,
   ⟨[(⟨5, []⟩, .use (atLocal 1 [.deref, .field 2]))],
    .call ⟨2, []⟩ getName [atLocal 3, atLocal 5] 2⟩,
   ⟨[], .call ⟨0, []⟩ copyName [atLocal 2] 3⟩,
   ⟨[], .ret⟩]

private def bumpCode : List Code :=
  [⟨[(⟨2, []⟩, .ref ⟨1, [.deref]⟩)], .call ⟨0, []⟩ peekName [atLocal 2] 1⟩,
   ⟨[(⟨4, []⟩, .ref ⟨0, []⟩)], .call ⟨3, []⟩ isSomeName [atLocal 4] 2⟩,
   ⟨[], .switch (atLocal 3) [(0, 5)] (some 3)⟩,
   ⟨[(⟨5, []⟩, .wordOp "AddWithOverflow" 64 (atLocal 1 [.deref, .field 2]) (.nat 1))],
    .check false (atLocal 5 [.field 1]) 4⟩,
   ⟨[(⟨1, [.deref, .field 2]⟩, .use (atLocal 5 [.field 0]))], .goto 5⟩,
   ⟨[], .ret⟩]

#guard decide (compile peekCapture.text = some peekCode)
#guard decide (compile bumpCapture.text = some bumpCode)

/-- Slot six is the parser owner. The frames reuse slots zero through five in
a callee store that is discarded after extracting the result and owner. -/
private def parserRef : Val := .ref 6 []

structure ParserState where
  input : Val
  chars : List Val
  pos : Nat
  config : Val

def ParserState.encoded (p : ParserState) : Val :=
  .node "Parser" [p.input, .node "slice" p.chars, .nat p.pos, p.config]

private def optionValue : Option Val → Val
  | none => .node "None" []
  | some v => .node "Some" [v]

def ParserState.peek (p : ParserState) : Val := optionValue p.chars[p.pos]?

def ParserState.bump (p : ParserState) : ParserState :=
  { p with pos := if p.chars[p.pos]?.isSome then p.pos + 1 else p.pos }

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def service (i : Invocation) : Option Val :=
  if i.name = derefName then
    match i.args with
    | [v@(.ref ..)] => some v
    | _ => none
  else if i.name = getName then
    match i.args with
    | [.ref r p, .nat pos] => do
      let .node "slice" entries ← sub (i.caller r) p | none
      return optionValue (entries[pos]?.map fun _ => .ref r (p ++ [pos]))
    | _ => none
  else if i.name = copyName then
    match i.args with
    | [.node "None" []] => some (optionValue none)
    | [.node "Some" [r]] => (readRef i.caller r).map fun v => optionValue (some v)
    | _ => none
  else if i.name = isSomeName then
    match i.args with
    | [r] => match readRef i.caller r with
      | some (.node "Some" [_]) => some (.bool true)
      | some (.node "None" []) => some (.bool false)
      | _ => none
    | _ => none
  else none

private def isService (name : String) : Bool :=
  [derefName, getName, copyName, isSomeName].contains name

private def parserProcedure (code : List Code) (writing : Bool) (fuel : Nat) : Procedure where
  code := code
  enter i := i.caller.set 1 (i.args.headD (.node "()" []))
  leave i final := some (final 0, if writing then i.caller.set 6 (final 6) else i.caller)
  fuel _ := fuel

private def program (peekBlocks bumpBlocks : List Code) : Program where
  target name :=
    if name = peekName then .body (parserProcedure peekBlocks false 4)
    else if name = bumpName then .body (parserProcedure bumpBlocks true 6)
    else if isService name then .external else .unresolved
  external := ⟨fun _ => 0, fun _ => none, fun name args s => (service ⟨name, args, s⟩).map (·, s)⟩
  rank i := if i.name = bumpName then 1 else 0

private abbrev model := program peekCode bumpCode

private def localPre (i : Invocation) : Prop :=
  ∃ p : ParserState, i.args = [parserRef] ∧ i.caller 6 = p.encoded ∧
    p.chars.length < 2 ^ 64 ∧ p.pos < 2 ^ 64

private def localPost (writing : Bool) (i : Invocation) (v : Val) (s : Store) : Prop :=
  ∀ p : ParserState, i.caller 6 = p.encoded →
    v = p.peek ∧ s = if writing then i.caller.set 6 p.bump.encoded else i.caller

private def contract : Contract where
  pre i := if isService i.name then (service i).isSome = true else localPre i
  post i v s := if isService i.name then service i = some v ∧ s = i.caller
    else localPost (i.name == bumpName) i v s

private theorem encoded_injective : Function.Injective ParserState.encoded := by
  intro p q h
  cases p
  cases q
  simp [ParserState.encoded] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem serviceCall {i caller : Invocation} {call : Call} {v : Val}
    (calls : CallContracts model contract caller call) (external : model.target i.name = .external)
    (known : isService i.name = true) (expected : service i = some v) :
    call i.name i.args i.caller = some (v, i.caller) := by
  obtain ⟨w, t, called, post⟩ := calls.external i external (by simp [contract, known, expected])
  have ⟨value, returned⟩ : v = w ∧ t = i.caller := by
    simpa [contract, known, expected] using post
  simpa [← value, returned] using called

private theorem externalProofs : ExternalProofs model contract := by
  intro i resolved pre
  have known : isService i.name = true := by
    by_cases p : i.name = peekName
    · simp [program, p] at resolved
    · by_cases b : i.name = bumpName
      · simp [program, b, peekName, bumpName] at resolved
      · by_cases known : isService i.name = true
        · exact known
        · simp [program, p, b, known] at resolved
  have admissible : (service i).isSome = true := by simpa [contract, known] using pre
  cases expected : service i with
  | none => simp [expected] at admissible
  | some v => exact ⟨v, i.caller, by simp [program, expected], by simp [contract, known, expected]⟩


@[local simp] private theorem set_same (s : Store) (k : Nat) (v : Val) :
    s.set k v k = v := by simp [Store.set]

@[local simp] private theorem set_other (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]

private def charsRef : Val := .ref 6 [1]
private def entryRef (p : ParserState) : Val :=
  optionValue (p.chars[p.pos]?.map fun _ => .ref 6 [1, p.pos])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem peekBody (p : ParserState) (s : Store) (held : s 6 = p.encoded) (call : Call)
    (calls : CallContracts model contract ⟨peekName, [parserRef], s⟩ call) :
    ChecksBody contract ⟨peekName, [parserRef], s⟩ (parserProcedure peekCode false 4)
      { model.external with call } := by
  let entered := s.set 1 parserRef
  let derefStore := entered.set 4 charsRef
  let getStore := (derefStore.set 3 charsRef).set 5 (.nat p.pos)
  let copyStore := getStore.set 2 (entryRef p)
  have derefCall := serviceCall (i := ⟨derefName, [charsRef], derefStore⟩) calls rfl rfl (v := charsRef) rfl
  have getCall := serviceCall (i := ⟨getName, [charsRef, .nat p.pos], getStore⟩) calls rfl rfl
    (v := entryRef p) (by
      simp [service, derefName, getName, charsRef, getStore, derefStore, entered, sub, held, ParserState.encoded, entryRef])
  have copyCall := serviceCall (i := ⟨copyName, [entryRef p], copyStore⟩) calls rfl rfl
    (v := p.peek) (by
      cases found : p.chars[p.pos]? <;>
        simp [service, derefName, getName, copyName, entryRef, optionValue, found, ParserState.peek,
          readRef, copyStore, getStore, derefStore, entered, held, parserRef, charsRef, ParserState.encoded, sub])
  change call derefName [charsRef] derefStore = some (charsRef, derefStore) at derefCall
  change call getName [charsRef, .nat p.pos] getStore = some (entryRef p, getStore) at getCall
  change call copyName [entryRef p] copyStore = some (p.peek, copyStore) at copyCall
  simp only [copyStore, getStore, derefStore, entered, parserRef, charsRef] at derefCall getCall copyCall
  refine ⟨copyStore.set 0 p.peek, ?_, ?_⟩
  · simp [parserProcedure, run, peekCode, atLocal, assignAll, End.next, Arg.eval, Rhs.eval, load, store,
      locate, walk, put, sub, held, ParserState.encoded, entered, derefStore, getStore, copyStore,
      charsRef, parserRef, derefCall, getCall, copyCall]
  · refine ⟨p.peek, s, by simp [parserProcedure], ?_⟩
    change localPost false ⟨peekName, [parserRef], s⟩ p.peek s
    intro q qHeld
    have same := encoded_injective (held.symm.trans qHeld)
    subst q
    exact ⟨rfl, rfl⟩


private theorem bumpPost (p : ParserState) (s t : Store) (held : s 6 = p.encoded)
    (result : t 0 = p.peek) (owner : t 6 = p.bump.encoded) :
    contract.meets ⟨bumpName, [parserRef], s⟩
      ((parserProcedure bumpCode true 6).leave ⟨bumpName, [parserRef], s⟩ t) := by
  refine ⟨p.peek, s.set 6 p.bump.encoded, by simp [parserProcedure, result, owner], ?_⟩
  change localPost true ⟨bumpName, [parserRef], s⟩ p.peek (s.set 6 p.bump.encoded)
  intro q qHeld
  have same := encoded_injective (held.symm.trans qHeld)
  subst q
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem bumpBody (p : ParserState) (s : Store) (held : s 6 = p.encoded)
    (lengthFits : p.chars.length < 2 ^ 64) (posFits : p.pos < 2 ^ 64) (call : Call)
    (calls : CallContracts model contract ⟨bumpName, [parserRef], s⟩ call) :
    ChecksBody contract ⟨bumpName, [parserRef], s⟩ (parserProcedure bumpCode true 6)
      { model.external with call } := by
  let peekStore := (s.set 1 parserRef).set 2 parserRef
  let peekInvocation : Invocation := ⟨peekName, [parserRef], peekStore⟩
  have heldPeek : peekStore 6 = p.encoded := by simp [peekStore, held]
  have admissible : contract.pre peekInvocation := by
    change localPre peekInvocation
    exact ⟨p, rfl, heldPeek, lengthFits, posFits⟩
  obtain ⟨v, t, peekCall, peekPost⟩ := calls.internal peekInvocation (parserProcedure peekCode false 4)
    rfl (by change 0 < 1; decide) admissible
  change localPost false peekInvocation v t at peekPost
  obtain ⟨value, returned⟩ := peekPost p heldPeek
  change t = peekStore at returned
  subst v t
  change call peekName [parserRef] peekStore = some (p.peek, peekStore) at peekCall
  let testStore := (peekStore.set 0 p.peek).set 4 (.ref 0 [])
  let hasEntry := p.chars[p.pos]?.isSome
  have testCall := serviceCall (i := ⟨isSomeName, [.ref 0 []], testStore⟩) calls rfl rfl
    (v := .bool hasEntry) (by
      cases found : p.chars[p.pos]? <;>
        simp [service, derefName, getName, copyName, isSomeName, testStore, hasEntry, readRef, sub,
          ParserState.peek, optionValue, found])
  change call isSomeName [.ref 0 []] testStore = some (.bool hasEntry, testStore) at testCall
  simp only [testStore, peekStore, parserRef] at peekCall testCall
  let tested := testStore.set 3 (.bool hasEntry)
  cases found : p.chars[p.pos]? with
  | none =>
    refine ⟨tested, ?_, ?_⟩
    · simp [parserProcedure, run, bumpCode, atLocal, assignAll, End.next, Arg.eval, Rhs.eval,
        load, store, locate, walk, put, sub, truth, tested, testStore, peekStore, parserRef,
        peekCall, testCall, hasEntry, found]
    · apply bumpPost p s tested held
      · simp [tested, testStore]
      · simp [tested, testStore, peekStore, held, ParserState.bump, found]
  | some entry =>
    have belowLength := (List.getElem?_eq_some_iff.mp found).1
    have incrementFits : p.pos + 1 < 2 ^ 64 := by omega
    have noOverflow : ¬18446744073709551615 ≤ p.pos := by
      change p.pos + 1 < 18446744073709551616 at incrementFits
      omega
    let final :=
      (tested.set 5 (.node "" [.nat (p.pos + 1), .bool false])).set 6 p.bump.encoded
    refine ⟨final, ?_, ?_⟩
    · simp [parserProcedure, run, bumpCode, atLocal, assignAll, End.next, Arg.eval, Rhs.eval,
        load, store, locate, walk, put, sub, truth, final, tested, testStore, peekStore, parserRef,
        peekCall, testCall, hasEntry, found, wordBinary, held, ParserState.encoded, ParserState.bump,
        posFits, noOverflow, Nat.mod_eq_of_lt incrementFits]
    · apply bumpPost p s final held
      · simp [final, tested, testStore]
      · simp [final]


private theorem bodyProofs : BodyProofs model contract := by
  intro i proc resolved pre call calls
  rcases i with ⟨name, args, s⟩
  by_cases peek : name = peekName
  · subst name
    have r : proc = parserProcedure peekCode false 4 := by simpa [program] using resolved.symm
    subst proc
    change localPre ⟨peekName, args, s⟩ at pre
    obtain ⟨p, rfl, held, _, _⟩ := pre
    exact peekBody p s held call calls
  · by_cases bump : name = bumpName
    · subst name
      have r : proc = parserProcedure bumpCode true 6 := by simpa [program, peek] using resolved.symm
      subst proc
      change localPre ⟨bumpName, args, s⟩ at pre
      obtain ⟨p, rfl, held, lengthFits, posFits⟩ := pre
      exact bumpBody p s held lengthFits posFits call calls
    · by_cases external : isService name = true <;> simp [program, peek, bump, external] at resolved

private theorem peekInvokes (p : ParserState) (s : Store) (held : s 6 = p.encoded)
    (lengthFits : p.chars.length < 2 ^ 64) (posFits : p.pos < 2 ^ 64) :
    model.invoke ⟨peekName, [parserRef], s⟩ = some (p.peek, s) := by
  obtain ⟨v, t, ran, final⟩ := model.invoke_meets bodyProofs externalProofs
    (i := ⟨peekName, [parserRef], s⟩) (proc := parserProcedure peekCode false 4) rfl
    ⟨p, rfl, held, lengthFits, posFits⟩
  change localPost false ⟨peekName, [parserRef], s⟩ v t at final
  obtain ⟨value, returned⟩ := final p held
  simpa [value, returned] using ran

private theorem bumpInvokes (p : ParserState) (s : Store) (held : s 6 = p.encoded)
    (lengthFits : p.chars.length < 2 ^ 64) (posFits : p.pos < 2 ^ 64) :
    model.invoke ⟨bumpName, [parserRef], s⟩ = some (p.peek, s.set 6 p.bump.encoded) := by
  obtain ⟨v, t, ran, final⟩ := model.invoke_meets bodyProofs externalProofs
    (i := ⟨bumpName, [parserRef], s⟩) (proc := parserProcedure bumpCode true 6) rfl
    ⟨p, rfl, held, lengthFits, posFits⟩
  change localPost true ⟨bumpName, [parserRef], s⟩ v t at final
  obtain ⟨value, returned⟩ := final p held
  simpa [value, returned] using ran

/-- Checks both function signatures, every captured block, and the lowering
of those blocks to the code used in the linking proof. -/
def check (image : Array String) : Bool :=
  (peekCapture.check image && bumpCapture.check image) &&
    (decide (compile peekCapture.text = some peekCode) &&
      decide (compile bumpCapture.text = some bumpCode))

private def checkedProgram (image : Array String) : Option Program := do
  if check image then
    return program (← compile peekCapture.text) (← compile bumpCapture.text)
  else none

private theorem checkedProgram_eq {image : Array String} (ok : check image = true) :
    checkedProgram image = some model := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  obtain ⟨_, peek, bump⟩ := lowering
  simp [checkedProgram, ok, peek, bump]

/-- Execute the checked `Parser::peek` body. -/
def runPeek (image : Array String) (s : Store) : Option (Val × Store) :=
  (checkedProgram image).bind fun p => p.invoke ⟨peekName, [parserRef], s⟩

/-- Execute the checked `Parser::bump` body linked to the checked `peek` body. -/
def runBump (image : Array String) (s : Store) : Option (Val × Store) :=
  (checkedProgram image).bind fun p => p.invoke ⟨bumpName, [parserRef], s⟩

/-- Reading the entry returns the option at the cursor and preserves the caller's store. -/
theorem peek_exact {image : Array String} (ok : check image = true) (p : ParserState)
    (s : Store) (held : s 6 = p.encoded) (lengthFits : p.chars.length < 2 ^ 64)
    (posFits : p.pos < 2 ^ 64) : runPeek image s = some (p.peek, s) := by
  rw [runPeek, checkedProgram_eq ok, Option.bind_some]
  exact peekInvokes p s held lengthFits posFits

/-- A successful read increments the cursor once. End of input leaves the
cursor unchanged. Both paths return the option from the original cursor. -/
theorem bump_exact {image : Array String} (ok : check image = true) (p : ParserState)
    (s : Store) (held : s 6 = p.encoded) (lengthFits : p.chars.length < 2 ^ 64)
    (posFits : p.pos < 2 ^ 64) : runBump image s = some (p.peek, s.set 6 p.bump.encoded) := by
  rw [runBump, checkedProgram_eq ok, Option.bind_some]
  exact bumpInvokes p s held lengthFits posFits

end RegexRel.OneReader.LinkedBodies
