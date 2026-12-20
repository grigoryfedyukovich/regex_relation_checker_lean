module

public import RegexRel.SourceMatch.Argv

/-!
# Ordered service calls through Match configuration

The observation starts at the OS argument iterator and ends before writing
the optional configuration header. The benchmark and local path tests occur
at distinct times. No agreement between their answers is assumed. The TOML
reader supplies document errors or ordered field events. The project visitor
and the six ordered stores remain inside the checked computation.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Argv

open MatchRelG3CliEndpoint (Input Format wordMax)
open MatchRelG3ConfigFile (Entries ParseFailure deserialize)
open MatchRelG3Config (executableDisplay)
open MatchRelG3RawNfa (NativeConfig)
open MatchCLI (Process)

inductive Event (I S : Type) where
  | collect (args : List String)
  | benchmark (path : String) (file : Bool)
  | clap (args : List String) (result : Reply)
  | probe (file : Bool)
  | read (path : String) (result : Except I String)
  | toml (contents : String) (result : Except S Entries)
  | pathDisplay (path display : String)
  | ioDisplay (source : I) (display : String)
  | tomlDisplay (source : ParseFailure S) (display : String)
  | pretty (validated : RegexConfig.Config) (display : Except Process ByteArray)

def probes (svc : Services) (args : List String) : List (Event I S) :=
  (pathToProbe args).toList.map fun p => .benchmark p (svc.isFile p)

def entry (svc : Services) (args : List String) : List (Event I S) :=
  .collect args :: (probes svc (rewrite args) ++
    (observe svc args).toList.map fun result => .clap (rewrite args) result)

def fileEvents (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (path : String) :
    List (Event I S) :=
  let failure := fun e => [Event.pathDisplay path (fs.displayPath path), .tomlDisplay e (fmt.toml e)]
  .read path (fs.readText path) :: match fs.readText path with
  | .error e => [.pathDisplay path (fs.displayPath path), .ioDisplay e (fmt.io e)]
  | .ok text =>
    .toml text (fs.entries text) :: match fs.entries text with
    | .error e => failure (.document e)
    | .ok fields =>
      match deserialize wordMax fields with
      | .error e => failure (.field text e)
      | .ok _ => []

def configEvents (input : Input) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    List (Event I S) :=
  match input.options.explicit with
  | some path => fileEvents fs fmt path
  | none =>
    .probe (fs.isFile "regexrel.toml") ::
      if fs.isFile "regexrel.toml" then fileEvents fs fmt "regexrel.toml" else []

/-- The pretty event records the rendering call's result after the project's
fixed error wrapper or trailing newline. It does not assert a successful write. -/
def renderEvents (input : Input) (fs : MatchRelG3ConfigFile.Services I S) : List (Event I S) :=
  match Config.resolved input fs with
  | .error _ => []
  | .ok v => if input.options.printConfig then [.pretty v (executableDisplay true v)] else []

def trace (svc : Services) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) : List (Event I S) :=
  entry svc args ++ match decode svc args with
  | none => []
  | some input => configEvents input fs fmt ++ renderEvents input fs

variable {svc : Services} {args : List String} {input : Input}
  (h : Ordinary svc args input) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)

include h in
theorem entry_exact : entry (I := I) (S := S) svc args =
    .collect args :: (probes svc args ++
      [.clap args (.matched input.options input.pattern input.subject)]) := by
  simp [entry, rewrite_plain h.plain, observe_plain h.plain h.keep, h.clap]

include h in
theorem trace_exact :
    trace svc args fs fmt = entry svc args ++ (configEvents input fs fmt ++ renderEvents input fs) := by
  rw [trace, decode_exact h]

include h in
theorem rejected_before_pretty {e} (failure : Config.resolved input fs = .error e) :
    trace svc args fs fmt = entry svc args ++ configEvents input fs fmt ∧
      startup svc args fs fmt = some (.error (Config.rejected fmt e)) := by
  rw [trace_exact h, startup_exact h]
  simp [renderEvents, Config.startup, failure]

theorem selected_read {path : String} (chosen : Config.Chosen input fs path) :
    configEvents input fs fmt =
      (if input.options.explicit.isSome then [] else [.probe true]) ++ fileEvents fs fmt path := by
  rcases chosen with explicit | ⟨implicit, localFile, rfl⟩
  · simp [configEvents, explicit]
  · simp [configEvents, implicit, localFile]

include h in
theorem read_failure {path : String} (chosen : Config.Chosen input fs path) {e}
    (bad : fs.readText path = .error e) :
    trace svc args fs fmt = entry svc args ++
      ((if input.options.explicit.isSome then [] else [.probe true]) ++
       [.read path (.error e), .pathDisplay path (fs.displayPath path), .ioDisplay e (fmt.io e)]) ∧
    startup svc args fs fmt = some (.error (Config.readFailure fmt (fs.displayPath path) e)) := by
  have loaded := Config.chosen_eq input fs path chosen
  rw [Config.read_stops fs path bad] at loaded
  have stopped := rejected_before_pretty h fs fmt (e := .read (fs.displayPath path) e)
    (by unfold Config.resolved; rw [loaded]; rfl)
  rw [stopped.1, selected_read fs fmt chosen]
  exact ⟨by simp [fileEvents, bad], stopped.2⟩

include h in
theorem document_failure {path text : String} (chosen : Config.Chosen input fs path) {e}
    (read : fs.readText path = .ok text) (bad : fs.entries text = .error e) :
    fileEvents fs fmt path = [.read path (.ok text), .toml text (.error e),
      .pathDisplay path (fs.displayPath path), .tomlDisplay (.document e) (fmt.toml (.document e))] ∧
    startup svc args fs fmt =
      some (.error (Config.parseFailure fmt (fs.displayPath path) (.document e))) := by
  rw [startup_exact h, Config.document_diagnostic input fs fmt path text chosen read bad]
  exact ⟨by simp [fileEvents, read, bad], rfl⟩

include h in
theorem field_failure {path text : String} (chosen : Config.Chosen input fs path) {fields e}
    (read : fs.readText path = .ok text) (parsed : fs.entries text = .ok fields)
    (bad : deserialize wordMax fields = .error e) :
    fileEvents fs fmt path = [.read path (.ok text), .toml text (.ok fields),
      .pathDisplay path (fs.displayPath path), .tomlDisplay (.field text e) (fmt.toml (.field text e))] ∧
    startup svc args fs fmt =
      some (.error (Config.parseFailure fmt (fs.displayPath path) (.field text e))) := by
  rw [startup_exact h, Config.field_diagnostic input fs fmt path text chosen read parsed bad]
  exact ⟨by simp [fileEvents, read, parsed, bad], rfl⟩

include h in
theorem startup_iff {cfg : NativeConfig} {header : ByteArray} :
    startup svc args fs fmt = some (.ok (cfg, header)) ↔
      (∃ raw, (Config.load fs input.options.explicit).result = .ok raw ∧
        cfg.values = Config.writes input.options.flags raw ∧ RegexConfig.ValidConfig cfg.values) ∧
      executableDisplay input.options.printConfig cfg.values = .ok header := by
  rw [startup_exact h, Option.some.injEq, Config.startup_iff]

include h in
theorem validation_order {raw} (loaded : (Config.load fs input.options.explicit).result = .ok raw) :
    startup svc args fs fmt =
      some (Config.afterWrites input.options.printConfig (Config.writes input.options.flags raw)) := by
  rw [startup_exact h, Config.validation_order input fs fmt loaded]

include h in
theorem pretty_event {v} (valid : Config.resolved input fs = .ok v)
    (requested : input.options.printConfig = true) :
    trace svc args fs fmt = entry svc args ++
      (configEvents input fs fmt ++ [.pretty v (executableDisplay true v)]) ∧
    startup svc args fs fmt = some ((executableDisplay true v).map fun b => (Config.native v, b)) := by
  rw [trace_exact h, startup_exact h]
  simp [renderEvents, Config.startup, valid, requested]

include h in
theorem rendering_failure {v exit} (valid : Config.resolved input fs = .ok v) :
    startup svc args fs fmt = some (.error exit) ↔
      input.options.printConfig = true ∧
      (2^63 ≤ v.maxProductStates ∨ 2^63 ≤ v.timeoutMs ∨ 2^63 ≤ v.maxRepeat) ∧
      exit = MatchConfig.renderFailure := by
  rw [startup_exact h, Option.some.injEq, Config.rendering_only_after_validation input fs fmt valid]

end RegexRel.SourceMatch.Argv
