module

public import RegexRel.MatchRelG3AnalyzeCaptured

@[expose] public section
namespace RegexRel.MatchRelG3Analyze

/-- Observable call contract for the original pattern and subject. A successful
validation returns the validator's amended report. A typed error returns the
error carried by the result residual and releases the owned report. -/
def contract (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) : Option (Except Error Report × List Cleanup) := do
  let parsed ← calls.parse input.pattern input.config
  match parsed with
  | .error error =>
    if calls.isUnsupported error then
      let elapsed := calls.elapsed .parse (calls.now .parse)
      let report ← calls.unsupported .matchQuery "regex" error input.config elapsed input.backend
      return (.ok report, [])
    else return (.error (calls.convertError error), [])
  | .ok expr =>
    let parseTime := calls.elapsed .parse (calls.now .parse)
    let graph ← calls.compile expr
    let buildTime := calls.elapsed .build (calls.now .build)
    let out ← calls.dispatch input.backend expr graph input.subject input.config
    let report ← calls.report graph input.subject out input.config parseTime buildTime input.backend
    let (validated, decision) ← calls.validate report graph input.subject
    match decision with
    | .ok () => return (.ok validated, [.graph, .expression])
    | .error error => return (.error error, [.report, .graph, .expression])

private theorem option_some (value : A) (next : A → Option B) :
    (do let x ← some value; next x) = next value := rfl

private theorem option_none (next : A → Option B) :
    (do let x ← (none : Option A); next x) = none := rfl

private theorem capture_start
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) :
    run captured calls input = (do
      let parsed ← calls.parse input.pattern input.config
      execute captured calls input 25 2
        { parseStart := some (calls.now .parse), parsed := some parsed }) := by
  simp only [run, execute_block analyzer_bb0, execute_block analyzer_bb1,
    interpretStep, Input.text]

private theorem capture_parse_error
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (error : Frontend) :
    execute captured calls input 25 2 {parseStart := some (calls.now .parse), parsed := some (.error error)} =
      if calls.isUnsupported error then do
        let report ← calls.unsupported .matchQuery "regex" error input.config
          (calls.elapsed .parse (calls.now .parse)) input.backend
        return (.ok report, [])
      else some (.error (calls.convertError error), []) := by
  cases classification : calls.isUnsupported error <;>
    simp only [execute_block analyzer_bb2, execute_block analyzer_bb4,
      execute_block analyzer_bb6, execute_block analyzer_bb7, execute_block analyzer_bb8,
      execute_block analyzer_bb9, execute_block analyzer_bb10, execute_block analyzer_bb11,
      execute_block analyzer_bb26, interpretStep, option_some, Frame.error, Frame.stamp,
      classification, Bool.false_eq_true, ite_false, ite_true] <;> rfl

private theorem capture_validation
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend)
    (s : Frame Stamp Duration Frontend Expr Graph Outcome Report Error)
    (report : Report) (checked : Except Error Unit) :
    execute captured calls input 17 18
      { s with report := some report, checked := some checked, drops := [] } =
      match checked with
      | .ok () => pure (.ok report, [.graph, .expression])
      | .error error => pure (.error error, [.report, .graph, .expression]) := by
  rcases checked with error | ⟨⟩ <;>
    simp only [execute_block analyzer_bb18, execute_block analyzer_bb19,
      execute_block analyzer_bb20, execute_block analyzer_bb21, execute_block analyzer_bb22,
      execute_block analyzer_bb23, execute_block analyzer_bb24, execute_block analyzer_bb25,
      execute_block analyzer_bb26, interpretStep, option_some, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append] <;> rfl

private theorem capture_parse_success
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (expr : Expr) :
    execute captured calls input 25 2 {parseStart := some (calls.now .parse), parsed := some (.ok expr)} =
      (do
        let parseTime := calls.elapsed .parse (calls.now .parse)
        let graph ← calls.compile expr
        let buildTime := calls.elapsed .build (calls.now .build)
        let out ← calls.dispatch input.backend expr graph input.subject input.config
        let report ← calls.report graph input.subject out input.config parseTime buildTime input.backend
        let (validated, checked) ← calls.validate report graph input.subject
        execute captured calls input 17 18
          { parseStart := some (calls.now .parse), buildStart := some (calls.now .build),
            parseTime := some parseTime, buildTime := some buildTime, parsed := some (.ok expr),
            graph := some graph, outcome := some out, report := some validated, checked := some checked }) := by
  simp only [execute_block analyzer_bb2, execute_block analyzer_bb5, execute_block analyzer_bb12,
    execute_block analyzer_bb13, execute_block analyzer_bb14, execute_block analyzer_bb15,
    execute_block analyzer_bb16, execute_block analyzer_bb17, interpretStep, Input.text,
    Frame.expr, Frame.time, Frame.stamp, option_some]

private theorem option_bind_congr (value : Option A) {f g : A → Option B}
    (equal : ∀ x, f x = g x) :
    (do let x ← value; f x) = (do let x ← value; g x) :=
  congrArg (fun k => do let x ← value; k x) (funext equal)

theorem captured_analyzer_refines
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) :
    run captured calls input = contract calls input := by
  rewrite [capture_start]
  unfold contract
  apply option_bind_congr
  intro result
  cases result with
  | error error =>
    rewrite [capture_parse_error]
    rfl
  | ok expr =>
    rewrite [capture_parse_success]
    apply option_bind_congr
    intro graph
    apply option_bind_congr
    intro out
    apply option_bind_congr
    intro report
    apply option_bind_congr
    rintro ⟨validated, checked⟩
    exact capture_validation calls input
      { parseStart := some (calls.now .parse), buildStart := some (calls.now .build),
        parseTime := some (calls.elapsed .parse (calls.now .parse)),
        buildTime := some (calls.elapsed .build (calls.now .build)),
        parsed := some (.ok expr), graph := some graph, outcome := some out }
      validated checked

theorem captured_frontend_refusal
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (error : Frontend)
    (parsed : calls.parse input.pattern input.config = some (.error error)) :
    run captured calls input =
      if calls.isUnsupported error then
        (calls.unsupported .matchQuery "regex" error input.config
          (calls.elapsed .parse (calls.now .parse)) input.backend).map (fun report => (.ok report, []))
      else some (.error (calls.convertError error), []) := by
  rw [captured_analyzer_refines]
  simp only [contract, parsed, option_some]
  split
  · cases calls.unsupported .matchQuery "regex" error input.config
      (calls.elapsed .parse (calls.now .parse)) input.backend <;> rfl
  · rfl

theorem captured_original_validation
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (expr : Expr) (graph : Graph) (out : Outcome) (report : Report)
    (parsed : calls.parse input.pattern input.config = some (.ok expr))
    (compiled : calls.compile expr = some graph)
    (dispatched : calls.dispatch input.backend expr graph input.subject input.config = some out)
    (constructed : calls.report graph input.subject out input.config
      (calls.elapsed .parse (calls.now .parse)) (calls.elapsed .build (calls.now .build)) input.backend =
        some report) :
    run captured calls input = (do
      let (validated, result) ← calls.validate report graph input.subject
      match result with
      | .ok () => return (.ok validated, [.graph, .expression])
      | .error error => return (.error error, [.report, .graph, .expression])) := by
  simp only [captured_analyzer_refines, contract, parsed, compiled, dispatched, constructed, option_some]

end RegexRel.MatchRelG3Analyze
