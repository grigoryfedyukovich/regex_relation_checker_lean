module

public import RegexRel.SourceMatch.EmitOrder

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply Process utf)

variable (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String)
    (io : Service) {cfg : NativeConfig} {head : ByteArray} {reply : Reply} {bytes : ByteArray}
    {f : Fault} {n : Nat}

/-- The first print failed. No analyzer, renderer, error-channel write,
or CI policy call occurs even if those services would also fail. -/
theorem header_abort (start : Config.startup input fs fmt = .ok (cfg, head))
    (on : input.options.printConfig = true) (bad : io .header head = .abort f n) :
    run io input fs fmt analyze render args =
      ⟨[(.write .header head, .abort f n)], .abort f⟩ ∧
    stream .stdout (run io input fs fmt analyze render args).events = head.extract 0 n ∧
    observe (run io input fs fmt analyze render args) = none := by
  unfold run program
  rw [start]
  simp only [before, on, ↓reduceIte, step_abort bad]
  exact ⟨trivial,ByteArray.append_empty,rfl⟩

theorem startup_abort {e : Process} (start : Config.startup input fs fmt = .error e)
    (bad : io .diagnostic e.err = .abort f n) :
    run io input fs fmt analyze render args =
      ⟨[(.write .diagnostic e.err, .abort f n)], .abort f⟩ := by
  rw [run,program,start]
  exact step_abort bad _

theorem opening_returns
    (hd : input.options.printConfig = true → (io .header head).fault = none) :
    Returns io (opening input head) := by
  intro a mem
  unfold opening at mem
  split at mem
  · rename_i on
    obtain rfl := List.mem_singleton.mp mem
    exact hd on
  · contradiction

/-- The report write failed. The action list ends before policy_fails. -/
theorem report_abort (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes))
    (hd : input.options.printConfig = true → (io .header head).fault = none)
    (bad : io (body input.options.json) bytes = .abort f n) :
    run io input fs fmt analyze render args =
      ⟨record io (opening input head ++ [.analyze, .render input.options.json]) ++
        [(.write (body input.options.json) bytes, .abort f n)], .abort f⟩ := by
  refine first_trace (s := program input fs fmt analyze render args)
    ⟨⟨[.policy (input.options.rule.getD defaultRule) (MatchCLI.status reply)], ?_⟩,?_,bad⟩
  · rw [success_order input fs fmt analyze render args start ha hr, List.append_assoc]
    rfl
  · intro a mem
    rcases List.mem_append.mp mem with before | after
    · exact opening_returns input io hd a before
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with rfl | rfl <;> rfl

/-- A failed syntax or internal-error write cannot be mistaken for
the ordinary process carrying its intended error code. -/
theorem analysis_abort {e : AnalysisError} (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.error e))
    (hd : input.options.printConfig = true → (io .header head).fault = none)
    (bad : io .diagnostic (TextOut.diagnosticBytes args e) = .abort f n) :
    run io input fs fmt analyze render args =
      ⟨record io (opening input head ++ .analyze :: debug e) ++
        [(.write .diagnostic (TextOut.diagnosticBytes args e), .abort f n)], .abort f⟩ := by
  refine first_trace (s := program input fs fmt analyze render args) ⟨⟨[],?_⟩,?_,bad⟩
  · rw [analysis_order input fs fmt analyze render args start ha, List.append_assoc]
    rfl
  · intro a mem
    rcases List.mem_append.mp mem with before | after
    · exact opening_returns input io hd a before
    · cases e <;> simp only [debug, List.mem_cons, List.not_mem_nil, or_false] at after
      · subst a; rfl
      · rcases after with rfl | rfl <;> rfl

theorem render_abort {e : RunError} (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.error e))
    (hd : input.options.printConfig = true → (io .header head).fault = none)
    (bad : io .diagnostic (utf (e.message ++ ['\n'])) = .abort f n) :
    run io input fs fmt analyze render args =
      ⟨record io (opening input head ++ [.analyze, .render input.options.json]) ++
        [(.write .diagnostic (utf (e.message ++ ['\n'])), .abort f n)], .abort f⟩ := by
  refine first_trace (s := program input fs fmt analyze render args) ⟨⟨[],?_⟩,?_,bad⟩
  · rw [render_error_order input fs fmt analyze render args start ha hr, List.append_assoc]
    rfl
  · intro a mem
    rcases List.mem_append.mp mem with before | after
    · exact opening_returns input io hd a before
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with rfl | rfl <;> rfl

/-- A returning short write still reaches the policy branch. It is
therefore unsound to deduce full bytes just from the exit status. -/
theorem short_report (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes))
    (hd : input.options.printConfig = true → io .header head = .delivered)
    (short : io (body input.options.json) bytes = .short n) :
    observe (run io input fs fmt analyze render args) =
      some ⟨status cfg input.options.rule (MatchCLI.status reply),
        head ++ bytes.extract 0 n, ByteArray.empty⟩ := by
  have returns : Returns io (calls (program input fs fmt analyze render args)) := by
    rw [success_order input fs fmt analyze render args start ha hr]
    intro a mem
    rcases List.mem_append.mp mem with before | after
    · exact opening_returns input io (fun on => by rw [hd on]; rfl) a before
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with rfl | rfl | rfl | rfl <;> simp only [response, short, Receipt.fault]
  have ok := run_ok input fs fmt analyze render args start ha hr
  have stop : (run good input fs fmt analyze render args).stop =
      .exit (status cfg input.options.rule (MatchCLI.status reply)) := by
    unfold observe at ok
    split at ok
    · rename_i code eq
      exact eq.trans (congrArg Stop.exit (congrArg Process.code (Option.some.inj ok)))
    · contradiction
  unfold run at stop ⊢
  rw [returning_trace returns, success_order input fs fmt analyze render args start ha hr]
  cases p : input.options.printConfig
  · simp only [observe, stop, opening, p, Bool.false_eq_true, ↓reduceIte, record, List.nil_append,
      List.map_cons, List.map_nil, stream, response, short, Receipt.bytes, body_stdout,
      ByteArray.append_empty, no_header start p, ByteArray.empty_append]
    rfl
  · simp only [observe, stop, opening, p, ↓reduceIte, record, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, stream, response, short, hd p, Receipt.bytes, body_stdout,
       ByteArray.append_empty]
    rfl

end RegexRel.SourceMatch.Emit
