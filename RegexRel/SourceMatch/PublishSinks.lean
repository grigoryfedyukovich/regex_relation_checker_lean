module
public import RegexRel.SourceMatch.PublishTotal
public import RegexRel.SourceMatch.EmitOrder

/-! Only the actual writes must succeed. A write panic ends the trace at
the first failing call, with the committed prefix on each stream. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace Publish
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

def script (files : BuiltinPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (input : Input) (fs : Services I S) (fmt : Format I S) (args : List String) :=
  Emit.program input fs fmt (analysis files input fs states edges t ns) (render input)
    (MatchRelG3Diagnostic.debugArgs args)

theorem trace (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (states edges : Nat) (t : Time) (ns : Nat) (fs : Services I S) (fmt : Format I S) (io : Emit.Service) :
    cli pinFiles states edges t ns svc args fs fmt io =
      some (Emit.play io (script pinFiles.builtin states edges t ns input fs fmt args)) :=
  entry pin ordinary _ _ _ _ _ _ _

theorem written (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (complete : Emit.Complete io (script pinFiles.builtin states edges t ns input fs fmt args)) :
    (cli pinFiles states edges t ns svc args fs fmt io).bind Emit.observe =
      process pinFiles states edges t ns svc args fs fmt := by
  rw [process,trace pin ordinary,trace pin ordinary,Emit.play_complete complete]

theorem interrupted (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    {tr : Emit.Trace} (run : cli pinFiles states edges t ns svc args fs fmt io = some tr)
    (why : Emit.Fault) :
    tr.stop = .abort why ↔
      ∃ prior site frame n,
        Emit.First io (script pinFiles.builtin states edges t ns input fs fmt args) prior site frame why n ∧
        tr.events = Emit.record io prior ++ [(.write site frame, .abort why n)] ∧
        Emit.observe tr = none ∧
        ∀ ch, Emit.stream ch tr.events = Emit.stream ch (Emit.record io prior) ++
          (if site.channel = ch then frame.extract 0 n else ByteArray.empty) := by
  rw [trace pin ordinary] at run
  obtain rfl := Option.some.inj run
  rw [Emit.first_iff]
  constructor
  · rintro ⟨prior,site,frame,n,h⟩
    exact ⟨_,_,_,_,h,congrArg Emit.Trace.events (Emit.first_trace h),
      (Emit.first_bytes h .stdout).2,fun ch => (Emit.first_bytes h ch).1⟩
  · rintro ⟨_,_,_,_,h,_⟩
    exact ⟨_,_,_,_,h⟩

theorem Published.order (start : Config.startup input fs fmt = .ok (cfg,header))
    (h : Published pinFiles states edges t ns svc args input fs fmt cfg header r) :
    let a := answer input fs states edges t ns r
    Emit.calls (script pinFiles.builtin states edges t ns input fs fmt args) =
      Emit.opening input header ++ [.analyze,.render input.options.json,
        .write (Emit.body input.options.json) (bytes input a),
        .policy (input.options.rule.getD MatchRelG3CliEndpoint.defaultRule) (MatchCLI.status a)] :=
  Emit.success_order _ _ _ _ _ _ start h.identified (render_ok _ h.fits)

theorem Published.writes (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (h : Published pinFiles states edges t ns svc args input fs fmt cfg header r)
    (hd : input.options.printConfig = true → io .header header = .delivered)
    (bd : io (Emit.body input.options.json) (bytes input (answer input fs states edges t ns r)) = .delivered) :
    (cli pinFiles states edges t ns svc args fs fmt io).bind Emit.observe =
      some (output input cfg header (answer input fs states edges t ns r)) := by
  rw [entry pin ordinary,Option.bind_some]
  exact Emit.process_bytes _ _ _ _ _ _ io start h.identified (render_ok _ h.fits) hd bd

end Publish
end RegexRel.SourceMatch
