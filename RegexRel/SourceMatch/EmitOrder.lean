module

public import RegexRel.SourceMatch.EmitFirst

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply Process utf)

def opening (input : Input) (head : ByteArray) : List Action :=
  if input.options.printConfig then [.write .header head] else []

def debug : AnalysisError → List Action
  | .frontend _ => []
  | .internal _ => [.debugArgs]

def sites (as : List Action) : List Site :=
  as.filterMap fun
    | .write site _ => some site
    | _ => none

variable (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String)
    {cfg : NativeConfig} {head : ByteArray} {reply : Reply} {bytes : ByteArray}

theorem startup_order {e : Process} (start : Config.startup input fs fmt = .error e) :
    calls (program input fs fmt analyze render args) = [.write .diagnostic e.err] := by
  rw [program, start]
  rfl

theorem dispatch_order (start : Config.startup input fs fmt = .ok (cfg, head)) :
    calls (program input fs fmt analyze render args) =
      opening input head ++ .analyze ::
        (match analyze cfg with
        | none => []
        | some (.error e) => calls (diagnostic args e)
        | some (.ok r) => calls (rendering input cfg render r)) := by
  rw [program,start]
  cases h : input.options.printConfig <;> cases analyzeEq : analyze cfg with
  | none => simp only [opening,before,h,Bool.false_eq_true,↓reduceIte,dispatch,calls,analyzeEq,List.nil_append,List.cons_append]
  | some result =>
    cases result <;> simp only [opening,before,h,Bool.false_eq_true,↓reduceIte,dispatch,calls,analyzeEq,List.nil_append,List.cons_append]

theorem analysis_order {e : AnalysisError} (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.error e)) :
    calls (program input fs fmt analyze render args) =
      opening input head ++ .analyze ::
        (debug e ++ [.write .diagnostic (TextOut.diagnosticBytes args e)]) := by
  rw [dispatch_order input fs fmt analyze render args start, ha, TextOut.diagnostic_lf]
  cases e <;> rfl

theorem rendering_order (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) :
    calls (program input fs fmt analyze render args) =
      opening input head ++ .analyze :: .render input.options.json ::
        (match render reply with
        | none => []
        | some (.error e) => [.write .diagnostic (utf (e.message ++ ['\n']))]
        | some (.ok bs) => [.write (body input.options.json) bs,
            .policy (input.options.rule.getD defaultRule) (MatchCLI.status reply)]) := by
  rw [dispatch_order input fs fmt analyze render args start, ha]
  cases h : render reply with
  | none => simp only [rendering,calls,h]
  | some result =>
    cases result <;> simp only [rendering,calls,h,failed,reject,publish]

theorem render_error_order {e : RunError} (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.error e)) :
    calls (program input fs fmt analyze render args) =
      opening input head ++ [.analyze, .render input.options.json,
        .write .diagnostic (utf (e.message ++ ['\n']))] := by
  rw [rendering_order input fs fmt analyze render args start ha,hr]

theorem success_order (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes)) :
    calls (program input fs fmt analyze render args) =
      opening input head ++ [.analyze, .render input.options.json, .write (body input.options.json) bytes,
        .policy (input.options.rule.getD defaultRule) (MatchCLI.status reply)] := by
  rw [rendering_order input fs fmt analyze render args start ha,hr]

/-- Site-indexed replies suffice, since even a counterfactual continuation
which returns from every print visits each site at most once. -/
theorem distinct_sites :
    let seen := sites (calls (program input fs fmt analyze render args))
    seen.Nodup ∧ seen.length ≤ 2 := by
  cases h : Config.startup input fs fmt with
  | error e => rw [startup_order input fs fmt analyze render args h]; simp [sites]
  | ok pair =>
    obtain ⟨cfg, head⟩ := pair
    cases a : analyze cfg with
    | none =>
      rw [dispatch_order input fs fmt analyze render args h, a]
      cases b : input.options.printConfig <;> simp [opening, b, sites]
    | some result =>
      cases result with
      | error e =>
        rw [analysis_order input fs fmt analyze render args h a]
        cases e <;> cases b : input.options.printConfig <;> simp [opening,b,debug,sites]
      | ok reply =>
        rw [rendering_order input fs fmt analyze render args h a]
        cases r : render reply with
        | none => cases b : input.options.printConfig <;> simp [opening,b,sites]
        | some rendered =>
          cases rendered <;> cases b : input.options.printConfig <;>
            cases j : input.options.json <;> simp [opening,b,sites,body]

theorem success_complete_iff (io : Service) (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes)) :
    Complete io (program input fs fmt analyze render args) ↔
      (input.options.printConfig = true → io .header head = .delivered) ∧
      io (body input.options.json) bytes = .delivered := by
  rw [Complete, success_order input fs fmt analyze render args start ha hr, opening]
  cases input.options.printConfig <;> simp [or_imp, forall_and]

theorem process_bytes (io : Service) (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes))
    (hd : input.options.printConfig = true → io .header head = .delivered)
    (bd : io (body input.options.json) bytes = .delivered) :
    observe (run io input fs fmt analyze render args) =
      some ⟨status cfg input.options.rule (MatchCLI.status reply), head ++ bytes, ByteArray.empty⟩ := by
  rw [complete_run ((success_complete_iff input fs fmt analyze render args io start ha hr).mpr ⟨hd,bd⟩)]
  exact run_ok input fs fmt analyze render args start ha hr

end RegexRel.SourceMatch.Emit
