import RegexRel.OneReader.BaseReport
import RegexRel.OneReader.Promotions

/-! The pinned Match report constructor calls the admitted witness closure and
base report body. The promoted verdict controls the diagnostic input update. -/
namespace RegexRel.OneReader.MatchOutcome

open ReportHelpers (CheckedBody)
open BaseReport (OpaqueValue)
open MatchRelA4BaseReport (Runtime)
open MatchRelA4MatchReport (capturedReport arguments modelCalls modelBase executeModel)
open MatchReport (RawResult)
open MatchJSON (Settings)
open RustNfaArena (Nfa)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def loc (n : Nat) (path : List Step := []) : Loc := ⟨n, path⟩
private def arg (n : Nat) (path : List Step := []) : Arg := .at (loc n path)
private def assign (n : Nat) (rhs : Rhs) : Loc × Rhs := (loc n, rhs)
private def construct (n : Nat) (tag : String) (args : List Arg := []) : Loc × Rhs :=
  assign n (.make tag args)
private def borrow (dest source : Nat) (path : List Step := []) : Loc × Rhs :=
  assign dest (.ref (loc source path))
private def read_ (n : Nat) (a : Arg) : Loc × Rhs := assign n (.use a)

private def cloneName := "<std::option::Option<std::string::String> as Clone>::clone"
private def mapName :=
  "std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>"
private def closureName := "ZeroSized: {closure@src/analysis.rs:1852:22: 1852:25}"
private def promotionName := "analysis::report_from_match_outcome::promoted[0]"
private def inputPath : List Step := [.field 6, .field 2]

def body : CheckedBody where
  capture := ⟨15156, 15203,
    "fn report_from_match_outcome(_1: &Nfa, _2: &str, _3: BackendResult, _4: &Config, _5: Duration, _6: Duration, _7: &dyn RelationBackend) -> report::Report {",
    [(["_13 = discriminant((_3.0: analysis::BackendStatus));"],
      "switchInt(move _13) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"),
     ([],
      "unreachable;"),
     (["_24 = Verdict::Unknown;",
       "_25 = std::option::Option::<Witness>::None;",
       "_12 = (move _24, move _25, const \"match.unsupported\", const \"this backend does not implement this entry point directly (internal error)\");"],
      "goto -> bb9;"),
     (["_22 = Verdict::Unknown;",
       "_23 = std::option::Option::<Witness>::None;",
       "_12 = (move _22, move _23, const \"match.timeout\", const \"analysis reached the configured timeout\");"],
      "goto -> bb9;"),
     (["_20 = Verdict::Unknown;",
       "_21 = std::option::Option::<Witness>::None;",
       "_12 = (move _20, move _21, const \"match.state_limit\", const \"analysis reached the configured product-state limit\");"],
      "goto -> bb9;"),
     (["_18 = Verdict::No;",
       "_19 = std::option::Option::<Witness>::None;",
       "_12 = (move _18, move _19, const \"match.no\", const \"input does not belong to the language\");"],
      "goto -> bb9;"),
     (["_14 = Verdict::Yes;",
       "_17 = &(_3.1: std::option::Option<std::string::String>);"],
      "_16 = <std::option::Option<std::string::String> as Clone>::clone(move _17) -> [return: bb7, unwind unreachable];"),
     ([],
      "_15 = std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>(move _16, const ZeroSized: {closure@src/analysis.rs:1852:22: 1852:25}) -> [return: bb8, unwind unreachable];"),
     (["_12 = (move _14, move _15, const \"match.yes\", const \"input belongs to the language\");"],
      "goto -> bb9;"),
     (["_8 = copy (_12.0: report::Verdict);",
       "_9 = move (_12.1: std::option::Option<report::Witness>);",
       "_10 = copy (_12.2: &str);",
       "_11 = copy (_12.3: &str);",
       "_27 = Query::Match;",
       "_29 = &((*_1).0: std::vec::Vec<nfa::State>);"],
      "_28 = Vec::<State>::len(move _29) -> [return: bb10, unwind unreachable];"),
     (["_30 = std::option::Option::<usize>::None;"],
      "_26 = base_report(move _27, copy _8, copy _9, copy _10, copy _11, move _28, move _30, copy _3, copy _4, copy _5, copy _6, copy _7) -> [return: bb11, unwind unreachable];"),
     (["_32 = &(_26.4: report::Verdict);",
       "_33 = const analysis::report_from_match_outcome::promoted[0];"],
      "_31 = <Verdict as PartialEq>::eq(move _32, move _33) -> [return: bb12, unwind unreachable];"),
     ([],
      "switchInt(move _31) -> [0: bb16, otherwise: bb13];"),
     ([],
      "_35 = <str as ToOwned>::to_owned(copy _2) -> [return: bb14, unwind unreachable];"),
     (["_34 = std::option::Option::<std::string::String>::Some(move _35);"],
      "drop(((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>)) -> [return: bb15, unwind unreachable];"),
     (["((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>) = move _34;"],
      "goto -> bb16;"),
     (["_0 = move _26;"],
      "return;")]⟩
  code :=
    [⟨[assign 13 (.disc (loc 3 [.field 0]))], .switch (arg 13) [(0,6),(1,5),(2,4),(3,3),(4,2)] (some 1)⟩,
     ⟨[], .stop⟩,
     ⟨[construct 24 "Unknown", construct 25 "None",
       construct 12 "" [arg 24, arg 25, .str "match.unsupported",
         .str "this backend does not implement this entry point directly (internal error)"]], .goto 9⟩,
     ⟨[construct 22 "Unknown", construct 23 "None",
       construct 12 "" [arg 22, arg 23, .str "match.timeout", .str "analysis reached the configured timeout"]], .goto 9⟩,
     ⟨[construct 20 "Unknown", construct 21 "None",
       construct 12 "" [arg 20, arg 21, .str "match.state_limit", .str "analysis reached the configured product-state limit"]], .goto 9⟩,
     ⟨[construct 18 "No", construct 19 "None",
       construct 12 "" [arg 18, arg 19, .str "match.no", .str "input does not belong to the language"]], .goto 9⟩,
     ⟨[construct 14 "Yes", borrow 17 3 [.field 1]], .call (loc 16) cloneName [arg 17] 7⟩,
     ⟨[], .call (loc 15) mapName [arg 16, .named closureName] 8⟩,
     ⟨[construct 12 "" [arg 14, arg 15, .str "match.yes", .str "input belongs to the language"]], .goto 9⟩,
     ⟨[read_ 8 (arg 12 [.field 0]), read_ 9 (arg 12 [.field 1]), read_ 10 (arg 12 [.field 2]),
       read_ 11 (arg 12 [.field 3]), construct 27 "Match", borrow 29 1 [.deref, .field 0]],
       .call (loc 28) "Vec::<State>::len" [arg 29] 10⟩,
     ⟨[construct 30 "None"], .call (loc 26) "base_report"
       [arg 27, arg 8, arg 9, arg 10, arg 11, arg 28, arg 30, arg 3, arg 4, arg 5, arg 6, arg 7] 11⟩,
     ⟨[borrow 32 26 [.field 4], read_ 33 (.named promotionName)],
       .call (loc 31) "<Verdict as PartialEq>::eq" [arg 32, arg 33] 12⟩,
     ⟨[], .switch (arg 31) [(0,16)] (some 13)⟩,
     ⟨[], .call (loc 35) "<str as ToOwned>::to_owned" [arg 2] 14⟩,
     ⟨[construct 34 "Some" [arg 35]], .drop (loc 26 inputPath) 15⟩,
     ⟨[(loc 26 inputPath, .use (arg 34))], .goto 16⟩,
     ⟨[read_ 0 (arg 26)], .ret⟩]

structure Request where
  graph : Nfa
  subject : String
  outcome : RawResult
  config : Settings
  parseElapsed : Nat
  buildElapsed : Nat

def Request.base (q : Request) : BaseReport.Input Unit :=
  arguments capturedReport modelCalls q.graph q.outcome q.config q.parseElapsed q.buildElapsed ()

def Request.model (q : Request) : Option MatchReport.Record :=
  executeModel capturedReport q.graph q.subject q.outcome q.config q.parseElapsed q.buildElapsed ()

def admitted (image : Array String) : Bool :=
  body.check image && BaseReport.admitted image && ReportHelpers.closureBody.check image &&
    ReportHelpers.witnessBody.check image && Promotions.check image #[] .reportVerdict

def promotedVerdict (image : Array String) : Option Val :=
  (Promotions.runChecked image #[] .reportVerdict BaseReport.scratch).map (· 1)

/-- The report observes the state-vector length. State entries are opaque to this body. -/
def graphValue (g : Nfa) : Val :=
  .node "Nfa" [.node "Vec" (g.states.map fun _ => .node "State" [])]

def entered (q : Request) (s : Store) (promoted : Val) : Store :=
  let owners := ((s.set 60 (graphValue q.graph)).set 61 (BaseReport.configValue q.config)).set 62 promoted
  let params : List Val :=
    [.ref 60 [], .str q.subject, BaseReport.outcomeValue q.outcome, .ref 61 [],
      .nat q.parseElapsed, .nat q.buildElapsed, BaseReport.backendToken]
  (params.zipIdx 1).foldl (fun t (value, index) => t.set index value) owners

private def cloneWitness (s : Store) (ref : Val) : Option Val := do
  let (none, value) ← receiver s ref | none
  match value with
  | .node "None" [] => some value
  | .node "Some" [.str _] => some value
  | _ => none

private def mapWitness (image : Array String) : Val → Option Val
  | .node "None" [] => some (.node "None" [])
  | .node "Some" [.str value] =>
    (ReportHelpers.closureBody.invoke image (ReportHelpers.closureWorld image)
      (BaseReport.scratch.set 2 (.str value))).map (fun w => .node "Some" [w])
  | _ => none

/-- The base constructor receives the actual evaluated arguments of the caller. -/
def world (image : Array String) (r : Runtime) (encodeOpaque : OpaqueValue) : World where
  tagNumber
    | "Found" => 0 | "Exhausted" => 1 | "StateLimit" => 2 | "Timeout" => 3 | "Unsupported" => 4
    | _ => 5
  const name :=
    if name == closureName then some (.node "WitnessClosure" [])
    else if name == promotionName then some (.ref 62 []) else none
  call name args s :=
    if name == cloneName then
      match args with
      | [a] => (cloneWitness s a).map (·, s)
      | _ => none
    else if name == mapName then
      match args with
      | [a, .node "WitnessClosure" []] => (mapWitness image a).map (·, s)
      | _ => none
    else match name, args with
      | "Vec::<State>::len", [a] => do
        let (none, .node "Vec" states) ← receiver s a | none
        return (.nat states.length, s)
      | "base_report", args => (BaseReport.invokeArgs image r encodeOpaque s args).map (·, s)
      | "<Verdict as PartialEq>::eq", [a, b] => do
        let (none, .node left []) ← receiver s a | none
        let (none, .node right []) ← receiver s b | none
        return (.bool (left == right), s)
      | "<str as ToOwned>::to_owned", [.str value] => some (.str value, s)
      | "@drop", [.ref _ _, .node "None" []] => some (.node "()" [], s)
      | _, _ => none

def invoke (image : Array String) (r : Runtime) (encodeOpaque : OpaqueValue) (q : Request)
    (s : Store) : Option Val :=
  if admitted image then
    (compile body.capture.text).bind fun code =>
      (promotedVerdict image).bind fun promoted =>
        (run (world image r encodeOpaque) code code.length 0 (entered q s promoted)).map (· 0)
  else none

theorem admitted_parts {image : Array String} (ok : admitted image = true) :
    body.check image = true ∧ BaseReport.admitted image = true ∧
    ReportHelpers.closureBody.check image = true ∧ ReportHelpers.witnessBody.check image = true ∧
    Promotions.check image #[] .reportVerdict = true := by
  simpa [admitted, and_assoc] using ok

private theorem promotion_exact {image : Array String}
    (ok : Promotions.check image #[] .reportVerdict = true) :
    promotedVerdict image = some (.node "No" []) := by
  have ran := Promotions.checked_exact image #[] .reportVerdict BaseReport.scratch ok
  have payload := congrArg (Option.map Prod.fst) ran
  simpa [promotedVerdict, Promotions.observe, Promotions.Id.value, Option.map_map, Function.comp_def] using payload

private theorem clone_exact (s : Store) (o : RawResult) (held : s 3 = BaseReport.outcomeValue o) :
    cloneWitness s (.ref 3 [1]) = some (BaseReport.optionValue .str o.witness) := by
  cases h : o.witness <;>
    simp [cloneWitness, receiver, held, BaseReport.outcomeValue, h, BaseReport.optionValue, sub]

private theorem map_exact {image : Array String}
    (clos : ReportHelpers.closureBody.check image = true)
    (wit : ReportHelpers.witnessBody.check image = true) (w : Option String) :
    mapWitness image (BaseReport.optionValue .str w) =
      some (BaseReport.optionValue ReportHelpers.encodeWitness (w.map MatchReport.makeWitness)) := by
  cases w <;> simp [mapWitness, BaseReport.optionValue, ReportHelpers.closure_exact clos wit]

private def selected (q : Request) : Val :=
  let a := q.base
  .node "" [BaseReport.verdictValue a.verdict, BaseReport.optionValue ReportHelpers.encodeWitness a.witness,
    .str a.id, .str a.message]

private def Frame (q : Request) (s : Store) : Prop :=
  s 1 = .ref 60 [] ∧ s 2 = .str q.subject ∧ s 3 = BaseReport.outcomeValue q.outcome ∧
  s 4 = .ref 61 [] ∧ s 5 = .nat q.parseElapsed ∧ s 6 = .nat q.buildElapsed ∧
  s 7 = BaseReport.backendToken ∧ s 60 = graphValue q.graph ∧
  s 61 = BaseReport.configValue q.config ∧ s 62 = .node "No" []

private def diagnosed (q : Request) : MatchReport.Record :=
  let record := modelBase q.base
  if q.base.verdict = .no then {record with input := some q.subject} else record

local notation "TimingsLimit" => (340282366920938463463374607431768211456 : Nat)

private theorem model_eq (q : Request) :
    q.model = if (modelBase q.base).total < TimingsLimit then some (diagnosed q) else none := by
  have total : (diagnosed q).total = (modelBase q.base).total := by
    unfold diagnosed
    split <;> rfl
  change (if (diagnosed q).total < 2 ^ 128 then some (diagnosed q) else none) = _
  rw [total, Refresh.limit_eq]

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) :
    s.set n v m = s m := by
  simp [Store.set, other]

private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) {result : Option (Nat × Store)}
    (moved : advance w c s = result) :
    run w g (fuel + 1) pc s =
      result.bind fun (next, t) => run w g fuel next t := by
  rw [← moved]
  simp [run, found, live, advance, Option.bind_assoc]

private theorem modelVerdict (a : BaseReport.Input Backend) : (modelBase a).verdict = a.verdict := rfl
private theorem modelInput (a : BaseReport.Input Backend) : (modelBase a).input = none := rfl

private theorem call_base {image : Array String} (baseOk : BaseReport.admitted image = true)
    (r : Runtime) (encodeOpaque : OpaqueValue) (q : Request) (s : Store)
    (config : s 61 = BaseReport.configValue q.config) (fit : BaseReport.WordInputs q.base) :
    BaseReport.invokeArgs image r encodeOpaque s
      [.node "Match" [], BaseReport.verdictValue q.base.verdict,
       BaseReport.optionValue ReportHelpers.encodeWitness q.base.witness, .str q.base.id, .str q.base.message,
       .nat q.graph.states.length, .node "None" [], BaseReport.outcomeValue q.outcome, .ref 61 [],
       .nat q.parseElapsed, .nat q.buildElapsed, BaseReport.backendToken] =
      if (modelBase q.base).total < TimingsLimit then
        some (BaseReport.encodeRecord r encodeOpaque .«match» none (modelBase q.base)) else none := by
  have cfg : receiver s (.ref 61 []) = some (none, BaseReport.configValue q.base.config) := by
    simp [receiver, config, sub, Request.base, arguments]
  exact BaseReport.invokeArgs_exact baseOk r encodeOpaque q.base s (.ref 61 []) cfg fit

local macro "reportStep" : tactic => `(tactic|
  (rewrite [runStep]
   case found => rfl
   case live => decide
   case moved =>
     simp [advance, body, loc, arg, assign, construct, borrow, read_,
       world, cloneName, mapName, closureName, promotionName, inputPath, entered, graphValue,
       BaseReport.outcomeValue, BaseReport.statusValue, BaseReport.verdictValue, modelVerdict, modelInput,
       selected, BaseReport.encodeRecord, BaseReport.optionValue, assignAll, Rhs.eval, Arg.eval,
       load, store, locate, walk, sub, put, receiver, storeReadSame, storeReadOther, End.next, truth,
       dropArgs, finishDrop, *] <;> rfl
   simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some]))

private theorem suffix_exact {image : Array String} (baseOk : BaseReport.admitted image = true)
    (r : Runtime) (encodeOpaque : OpaqueValue) (q : Request) {s : Store} {fuel : Nat}
    (frame : Frame q s) (selection : s 12 = selected q) (widths : BaseReport.WordInputs q.base) :
    (run (world image r encodeOpaque) body.code (fuel + 8) 9 s).map (· 0) =
      if (modelBase q.base).total < TimingsLimit then
        some (BaseReport.encodeRecord r encodeOpaque .«match» none (diagnosed q)) else none := by
  obtain ⟨nfa, subject, outcome, cfg, parse, build, backend, states, settings, promoted⟩ := frame
  let caller := (s.set 8 (BaseReport.verdictValue q.base.verdict))
    |>.set 9 (BaseReport.optionValue ReportHelpers.encodeWitness q.base.witness)
    |>.set 10 (.str q.base.id)
    |>.set 11 (.str q.base.message)
    |>.set 27 (.node "Match" [])
    |>.set 29 (.ref 60 [0])
    |>.set 28 (.nat q.graph.states.length)
    |>.set 30 (.node "None" [])
  have savedConfig : caller 61 = BaseReport.configValue q.config := by
    simp [caller, storeReadSame, storeReadOther, settings]
  have callee := call_base baseOk r encodeOpaque q caller savedConfig widths
  simp only [caller, BaseReport.outcomeValue, BaseReport.statusValue, BaseReport.optionValue,
    BaseReport.verdictValue] at callee
  by_cases fits : (modelBase q.base).total < TimingsLimit
  · simp only [fits, ite_true]
    cases verdict : q.base.verdict <;>
      (simp only [verdict] at callee
       iterate 4 reportStep
       try (iterate 3 reportStep))
    all_goals simp [body, loc, arg, assign, read_, run, assignAll, Rhs.eval, Arg.eval,
      load, store, locate, walk, sub, put,
      storeReadSame, storeReadOther, BaseReport.encodeRecord, BaseReport.verdictValue,
      BaseReport.optionValue, diagnosed, modelVerdict, modelInput, verdict, fits]
  · simp only [fits, ite_false]
    iterate 2 reportStep

/-- Match the existing status, witness, diagnostic, and timing model with the
base and witness calls linked to their admitted frames. -/
theorem exact {image : Array String} (ok : admitted image = true) (r : Runtime)
    (encodeOpaque : OpaqueValue) (q : Request) (s : Store) (widths : BaseReport.WordInputs q.base) :
    invoke image r encodeOpaque q s =
      q.model.map (BaseReport.encodeRecord r encodeOpaque .«match» none) := by
  obtain ⟨bodyOk, baseOk, closureOk, witnessOk, promoteOk⟩ := admitted_parts ok
  have promoted := promotion_exact promoteOk
  have length : body.code.length = 17 := rfl
  have cloned := fun t h => clone_exact t q.outcome h
  have mapped := map_exact closureOk witnessOk q.outcome.witness
  simp only [BaseReport.optionValue] at mapped
  simp only [invoke, ok, ite_true, body.compiled bodyOk, Option.bind_some, promoted, length, model_eq]
  simp only [Option.map_ite]
  cases status : q.outcome.code
  case found =>
    iterate 4 reportStep
    apply suffix_exact baseOk r encodeOpaque q _ _ widths
    all_goals simp [Frame, entered, selected, Request.base, arguments, modelCalls,
      capturedReport, MatchRelA4MatchReport.Image.branch, MatchRelA4MatchReport.modelWitness,
      MatchReport.makeWitness, BaseReport.verdictValue, BaseReport.outcomeValue, BaseReport.statusValue,
      BaseReport.optionValue, graphValue, status, storeReadSame, storeReadOther]
    rfl
  all_goals
    (iterate 2 reportStep
     apply suffix_exact baseOk r encodeOpaque q _ _ widths
     all_goals simp [Frame, entered, selected, Request.base, arguments, modelCalls,
       capturedReport, MatchRelA4MatchReport.Image.branch, BaseReport.verdictValue, BaseReport.outcomeValue,
       BaseReport.statusValue, BaseReport.optionValue, graphValue, status, storeReadSame, storeReadOther])

theorem exactFromOutcome {image : Array String} (ok : admitted image = true) (r : Runtime)
    (encodeOpaque : OpaqueValue) (q : Request) (s : Store) (widths : BaseReport.WordInputs q.base) :
    invoke image r encodeOpaque q s =
      (if q.parseElapsed + q.buildElapsed + q.outcome.analysis + q.outcome.extraction < 2 ^ 128 then
        some (MatchReport.fromOutcome
          ⟨q.config, q.graph.states.length, q.parseElapsed, q.buildElapsed⟩ q.subject q.outcome)
      else none).map (BaseReport.encodeRecord r encodeOpaque .«match» none) := by
  rw [exact ok r encodeOpaque q s widths, Request.model,
    MatchRelA4MatchReport.captured_report_width]

end RegexRel.OneReader.MatchOutcome
