module

public import RegexRel.SourceRelation.Checked.AnalysisFormatBytes
public import RegexRel.SourceRelation.Checked.OriginalValidation

/-! Execute the query guard at the public binary entry, including the
reachable Internal return when the caller supplies Empty or Match. The
derived Query Debug body selects the embedded name by discriminant. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisCallerEntry

open SourceMatch
open RelationModel (Request)
open RustSearchMachine (ProductQuery)

inductive Query where
  | empty | overlap | includes | equivalent | match
  deriving DecidableEq, Repr

def Query.tag : Query → Nat
  | .empty => 0
  | .overlap => 1
  | .includes => 2
  | .equivalent => 3
  | .match => 4

def Query.name : Query → String
  | .empty => "Empty"
  | .overlap => "Overlap"
  | .includes => "Includes"
  | .equivalent => "Equivalent"
  | .match => "Match"

def Query.pair : Query → Option ProductQuery
  | .empty | .match => none
  | .overlap => some .overlap
  | .includes => some .inclusion
  | .equivalent => some .equivalence

def ofPair : ProductQuery → Query
  | .overlap => .overlap
  | .inclusion => .includes
  | .equivalence => .equivalent

structure Code where
  binaryArms : List Nat
  defaultArm : Nat
  falseBranch : Nat
  trueBranch : Nat
  guardFalse : Bool
  guardTrue : Bool
  guardFormat : List String
  debugArms : List Nat
  debugLiterals : List String
  deriving DecidableEq, Repr

def message (name : String) : String :=
  "binary analysis called with a non-binary query (" ++ name ++
    "); use analyze_empty_with_backend or analyze_match_with_backend instead"

def expected : Code :=
  ⟨[2,2,2],1,4,9,false,true,
    ["binary analysis called with a non-binary query (",
      "); use analyze_empty_with_backend or analyze_match_with_backend instead"],
    [6,5,4,3,2],["Match","Equivalent","Includes","Overlap","Empty"]⟩

def read (mir : String) : Option Code := do
  let rows := (Artifact.rows mir).toArray
  let [overlap,includes,equivalent,fallback,stop,parse,emptyDbg,overlapDbg,includesDbg,equivDbg,matchDbg] ←
    CallRoute.lines rows [
      (73830,"fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"),
      (74028,"    bb0: {"),
      (74029,"        _7 = discriminant(_1);"),
      (74030,"        switchInt(move _7) -> [1: bb§, 2: bb§, 3: bb§, otherwise: bb§];"),
      (74033,"    bb1: {"),
      (74035,"        goto -> bb3;"),
      (74038,"    bb2: {"),
      (74040,"        goto -> bb3;"),
      (74043,"    bb3: {"),
      (74044,"        switchInt(move _6) -> [0: bb§, otherwise: bb§];"),
      (74047,"    bb4: {"),
      (74048,"        _13 = &_1;"),
      (74049,"        _12 = (move _13,);"),
      (74050,"        _106 = no_retag copy (_12.0: &analysis::Query);"),
      (74051,"        _15 = core::fmt::rt::Argument::<'_>::new_debug::<Query>(copy _106) -> [return: bb5, unwind unreachable];"),
      (74054,"    bb5: {"),
      (74055,"        _14 = [move _15];"),
      (74057,"        _17 = &_14;"),
      (74058,"        _11 = Arguments::<'_>::new::<123, 1>(move _16, copy _17) -> [return: bb6, unwind unreachable];"),
      (74061,"    bb6: {"),
      (74062,"        _10 = format(move _11) -> [return: bb7, unwind unreachable];"),
      (74065,"    bb7: {"),
      (74066,"        _9 = must_use::<std::string::String>(move _10) -> [return: bb8, unwind unreachable];"),
      (74069,"    bb8: {"),
      (74070,"        _8 = AnalyzeError::Internal(move _9);"),
      (74071,"        _0 = Result::<report::Report, AnalyzeError>::Err(move _8);"),
      (74072,"        goto -> bb61;"),
      (74075,"    bb9: {"),
      (74076,"        _18 = Instant::now() -> [return: bb10, unwind unreachable];"),
      (74079,"    bb10: {"),
      (74080,"        _20 = parse(copy _2, copy _4) -> [return: bb11, unwind unreachable];"),
      (74353,"    bb61: {"),
      (74354,"        return;"),
      (5391,"fn analysis::<impl at src/analysis.rs:15:23: 15:28>::fmt(_1: &Query, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"),
      (5398,"    bb0: {"),
      (5399,"        _4 = discriminant((*_1));"),
      (5400,"        switchInt(move _4) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, otherwise: bb1];"),
      (5403,"    bb1: {"),
      (5404,"        unreachable;"),
      (5407,"    bb2: {"),
      (5409,"        goto -> bb7;"),
      (5412,"    bb3: {"),
      (5414,"        goto -> bb7;"),
      (5417,"    bb4: {"),
      (5419,"        goto -> bb7;"),
      (5422,"    bb5: {"),
      (5424,"        goto -> bb7;"),
      (5427,"    bb6: {"),
      (5429,"        goto -> bb7;"),
      (5432,"    bb7: {"),
      (5433,"        _0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb8, unwind unreachable];"),
      (5436,"    bb8: {"),
      (5437,"        return;"),
      (74495,"    bb0: {"),
      (74496,"        _4 = Instant::now() -> [return: bb1, unwind unreachable];"),
      (74499,"    bb1: {"),
      (74500,"        _6 = parse(copy _1, copy _2) -> [return: bb2, unwind unreachable];")] | none
  let readBit := fun (line : Nat) => do
    let data ← rows[line - 1]?
    match data with
    | "        _6 = const false;" => some false
    | "        _6 = const true;" => some true
    | _ => none
  let getName := fun (line : Nat) => do
    let text ← rows[line - 1]?
    AuxRoute.between text "        _3 = const \"" "\";"
  return ⟨[overlap,includes,equivalent],fallback,stop,parse,
    ← readBit 74034,← readBit 74039,← AnalysisFormatBytes.read rows 74056 16 123 1,
    [emptyDbg,overlapDbg,includesDbg,equivDbg,matchDbg],
    ← [5408,5413,5418,5423,5428].mapM getName⟩

structure Image (mir : String) where
  code : Code
  readCode : read mir = some code
  expectedCode : code = expected

def decode (mir : String) : Option (Image mir) :=
  match h : read mir with
  | none => none
  | some code => if e : code = expected then some ⟨code,h,e⟩ else none

inductive Enter where
  | parse (bb : Nat)
  | internal (detail : String) (returnedAt : Nat)
  deriving DecidableEq, Repr

def Code.debug (code : Code) (q : Query) : Option String := do
  let target ← code.debugArms[q.tag]?
  guard (2 ≤ target)
  code.debugLiterals[target-2]?

def Code.binary (code : Code) (q : Query) : Option Enter := do
  let tag := q.tag
  let hit := if 1 ≤ tag && tag ≤ 3 then (code.binaryArms[tag-1]?).getD code.defaultArm
    else code.defaultArm
  let decision ← match hit with
    | 1 => some code.guardFalse
    | 2 => some code.guardTrue
    | _ => none
  match (if decision then code.trueBranch else code.falseBranch) with
  | 9 => some (.parse 9)
  | 4 => do
    let name ← code.debug q
    let detail ← AnalysisFormatBytes.render code.guardFormat [name]
    return .internal detail 61
  | _ => none

theorem debug_exact {mir : String} (p : Image mir) (q : Query) :
    p.code.debug q = some q.name := by
  rw [p.expectedCode]
  cases q <;> rfl

theorem binary_exact {mir : String} (p : Image mir) (q : Query) :
    p.code.binary q = some (match q.pair with
      | some _ => .parse 9
      | none => .internal (message q.name) 61) := by
  rw [p.expectedCode]
  cases q <;> rfl

def Code.enter (code : Code) (x : Request) : Option Enter :=
  match x with
  | .empty _ => some (.parse 0)
  | .pair k .. => code.binary (ofPair k)

def parseLabel : Request → Nat
  | .empty _ => 0
  | .pair .. => 9

theorem selected {mir : String} (p : Image mir) (x : Request) :
    p.code.enter x = some (.parse (parseLabel x)) := by
  cases x with
  | empty => rfl
  | pair k => cases k <;> simp only [Code.enter,binary_exact,ofPair,Query.pair,parseLabel]

/-- A direct call can present any Query tag. On either rejected tag the
callee returns its own Internal string before invoking the supplied continuation. -/
def invokeBinary (code : Code) (q : Query) (left right : String)
    (proceed : Request → Option α) : Option (Except String α) := do
  match ← code.binary q with
  | .internal detail _ => return .error detail
  | .parse _ =>
    let kind ← q.pair
    (proceed (.pair kind left right)).map Except.ok

theorem invoke_exact {mir : String} (p : Image mir) (q : Query) (left right : String)
    (proceed : Request → Option α) :
    invokeBinary p.code q left right proceed = match q.pair with
      | some k => (proceed (.pair k left right)).map Except.ok
      | none => some (.error (message q.name)) := by
  simp only [invokeBinary,binary_exact,Bind.bind,Option.bind_some]
  cases q <;> rfl

/-- After the library or CLI has selected a relation command, use the
same guard before executing the corresponding checked caller. -/
def run {ctx : Canonical.Context} (pg : CommandTrace.Program ctx.pin)
    (calls : CallRoute.Program) (guarded : Image ctx.pin.mir)
    (validator : OriginalValidation.Image ctx.pin.mir) (viaCLI : Bool) (x : Request) :
    Option AnalysisReturn := do
  let .parse _ ← guarded.code.enter x | none
  if viaCLI then OriginalValidation.analyze ctx pg calls validator x
  else OriginalValidation.direct ctx pg calls validator x

theorem run_exact {ctx : Canonical.Context} (pg : CommandTrace.Program ctx.pin)
    (calls : CallRoute.Program) (guarded : Image ctx.pin.mir)
    (validator : OriginalValidation.Image ctx.pin.mir) (viaCLI : Bool) (x : Request) :
    run pg calls guarded validator viaCLI x = if viaCLI then
      OriginalValidation.analyze ctx pg calls validator x
      else OriginalValidation.direct ctx pg calls validator x := by
  simp only [run,selected,Bind.bind,Option.bind_some]

end RegexRel.SourceRelation.Checked.AnalysisCallerEntry
