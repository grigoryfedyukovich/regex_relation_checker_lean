module

public import RegexRel.SourceMatch.NfaBinding
public import RegexRel.MatchRelC3TimedImage

/-!
# Recovering the M5 control choices

The frontend is specific to one build. The separate byte check fixes the
entire context of each operand below, including the outputs and exceptional
edges. The projections here only decode the variable choices of the M5
machines. They are not standalone decoders for other programs.
-/

@[expose] public section
namespace RegexRel.SourceMatch.NfaPin

def atExit (b : Body) (i : Nat) : Exit := (b.code[i]?.map Block.exit).getD .dead

def assigned (b : Body) (i j : Nat) : String :=
  ((b.code[i]?).bind fun block => block.locals[j]?).getD ""

def calls (b : Body) (i : Nat) : String :=
  match atExit b i with
  | .call text _ => text
  | _ => ""

def onTrue (b : Body) (i target : Nat) : Bool :=
  match atExit b i with
  | .boolean _ _ nz => nz == target
  | _ => false

def seedCode (b : Body) : MatchRelA4NfaBoundary.StartControl :=
  ⟨if assigned b 0 0 == "_3 = copy ((*_1).1: usize);" then .start else .accept⟩

def closureCode (b predicate : Body) : MatchRelA4Closure.Program :=
  ⟨calls b 1 == "_3 = std::vec::from_elem::<bool>(const true, move _4)", onTrue b 10 5, assigned b 12 0 == "(*_16) = const true;",
    onTrue b 21 18, assigned b 23 0 == "(*_37) = const true;",
    calls predicate 0 == "_0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3)"⟩

def stepCode (b : Body) : MatchRelA4StepDecode.Plan :=
  ⟨calls b 1 == "_4 = std::vec::from_elem::<bool>(const true, move _5)", assigned b 19 0 == "(*_30) = const true;",
    onTrue b 15 16, onTrue b 17 18⟩

def acceptCode (b predicate : Body) : MatchRelA4NfaBoundary.AcceptControl :=
  ⟨if assigned b 5 0 == "_10 = &((*_1).2: usize);" then .accept else .start,
    if assigned predicate 2 1 == "_0 = Lt(move _3, move _7);" then .lt else .le, onTrue b 2 5⟩

theorem graph_operands :
    seedCode body0 = MatchRelA4NfaBoundaryCaptured.start ∧
    closureCode body1 body2 = MatchRelA4Closure.capturedClosure ∧
    stepCode body3 = MatchRelA4StepCaptured.captured ∧
    acceptCode body4 body5 = MatchRelA4NfaBoundaryCaptured.accept := by
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace ValidatorCode

open MatchRelA4Matches (Operand Rvalue Callee Terminator pinnedMatches)

def reg (n : Nat) : String :=
  (["_0", "_1", "_2", "_3", "_4", "_5", "_6", "_7", "_8", "_9", "_10", "_11", "_12", "_13", "_14", "_15", "_16", "_17"][n]?).getD "unsupported"

def arg : Operand → String
  | .copy n => "copy " ++ reg n
  | .move n => "move " ++ reg n

def value : Rvalue → String
  | .operand x => arg x
  | .borrow n isMut => (if isMut then "&mut " else "&") ++ reg n
  | .discriminant n => "discriminant(" ++ reg n ++ ")"
  | .optionPayload n k => "copy ((" ++ reg n ++ " as Some)." ++ (if k == 0 then "0" else "unsupported") ++ ": char)"
  | .bool v => if v then "const true" else "const false"

def name : Callee → String
  | .start => "Nfa::start_subset"
  | .chars => "core::str::<impl str>::chars"
  | .intoIter => "<Chars<'_> as IntoIterator>::into_iter"
  | .nextChar => "<Chars<'_> as Iterator>::next"
  | .derefVec => "<Vec<usize> as Deref>::deref"
  | .advance => "Nfa::step"
  | .isEmpty => "Vec::<usize>::is_empty"
  | .accept => "Nfa::is_accepting"

def argList : List Operand → String
  | [] => ""
  | [a] => arg a
  | a :: b :: tail => arg a ++ ", " ++ argList (b :: tail)

def lowerExit : Terminator → Option Exit
  | .ret => some .done
  | .jump n => some (.jump n)
  | .unreachable => some .dead
  | .drop n k => some (.drop (reg n) k)
  | .call out callee args k =>
    some (.call (reg out ++ " = " ++ name callee ++ "(" ++
      argList args ++ ")") k)
  | .branch t [(0, a), (1, b)] k => some (.tag (arg t) false a b k)
  | .branch t [(0, a)] b => some (.boolean (arg t) a b)
  | .branch .. => none

def encode (b : MatchRelA4Matches.Block) : Option Block := do
  let exit ← lowerExit b.terminator
  return ⟨b.assignments.map (fun (n, v) => reg n ++ " = " ++ value v ++ ";"), exit⟩

/- All assignments, operands, call results, jumps and move modes coincide. -/
set_option maxRecDepth 4096 in
theorem matches_code : pinnedMatches.mapM encode = some body6.code := by rfl

end ValidatorCode

open MatchRelC3Timed (Layout Program pinnedWorker pinnedNormalTargets)

/-- Decode the disposition of a returned result from the tag assignment
and the final aggregate. The fixed body also binds each referenced local
to its unique definition. -/
def resultLayout (b : Body) (tag pack idx : Nat) : Option Layout := do
  let status := assigned b tag 0
  let aggregate := assigned b pack idx
  if status == "_26 = BackendStatus::Timeout;" &&
      aggregate == "_0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };" then
    return ⟨.timeout, .absent, .absent, .visited, .generated, 0⟩
  if status == "_47 = BackendStatus::StateLimit;" &&
      aggregate == "_0 = BackendResult { status: move _47, witness: move _48, relation: move _49, visited_states: move _50, generated_transitions: move _52, analysis_ms: move _53, witness_extraction_ms: const 0_u128 };" then
    return ⟨.stateLimit, .absent, .absent, .visited, .generated, 0⟩
  if status == "_69 = BackendStatus::Found;" &&
      aggregate == "_0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };" then
    return ⟨.found, .original, .relation, .visited, .generated, 0⟩
  if status == "_78 = BackendStatus::Exhausted;" &&
      aggregate == "_0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };" then
    return ⟨.exhausted, .absent, .absent, .visited, .generated, 0⟩
  none

def workerCode (b : Body) (constant : String) : Option Program := do
  guard (constant == "const IN_LANGUAGE: &str = const \"in_language\";")
  guard (assigned b 20 0 == "_36 = AddWithOverflow(copy _13, const 1_usize);")
  guard (onTrue b 24 33)
  return ⟨if calls b 14 == "_21 = <Duration as PartialOrd>::ge(move _22, move _25)" then .ge else .gt, onTrue b 15 16, 1,
    if assigned b 26 1 == "_43 = Ge(move _44, move _46);" then .ge else .gt, onTrue b 26 27,
    onTrue b 38 39, "in_language", ← resultLayout b 16 19 0, ← resultLayout b 27 30 0,
    ← resultLayout b 39 42 1, ← resultLayout b 43 44 1⟩

theorem timed_edges : body7.code.map (·.exit.targets) = pinnedNormalTargets := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem timed_code : workerCode body7 relation = some pinnedWorker := by rfl

end RegexRel.SourceMatch.NfaPin
