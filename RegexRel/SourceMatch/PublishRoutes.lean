module
public import RegexRel.SourceMatch.PublishTotal

/-! Each typed analysis has two publications. The text route includes
both values of the statistics flag. The representative substitution
preserves the event trace even for a stream that returns a short write. -/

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

open MatchRelG3CliInnerAliases (withInner)

inductive Role where
  | analysis | text | prettyJson
  deriving DecidableEq

def roles := [Role.analysis,.text,.prettyJson]
def mode (input : Input) : Role := if input.options.json then .prettyJson else .text
def rows := roles ×ˢ Builtin.rows
def selections := roles ×ˢ Builtin.Cases.matrix

theorem lengths : rows.length = 252 ∧ selections.length = 972 := by
  rw [rows,selections,List.length_product,List.length_product,Builtin.ledger.1,Builtin.Cases.matrix_size]
  exact ⟨rfl,rfl⟩

theorem distinct : rows.Nodup ∧ selections.Nodup :=
  ⟨(show roles.Nodup from by decide).product Builtin.ledger.2.1,
   (show roles.Nodup from by decide).product
     (Builtin.Cases.selections_unique.product (by decide))⟩

theorem coverage (k : Role) (s : Selection) (a : Alphabet) :
    rows.count (k,Builtin.key s a) = 1 ∧ selections.count (k,s,a) = 1 := by
  have member : k ∈ roles := by cases k <;> decide
  have hit : Builtin.key s a ∈ Builtin.rows := by
    by_contra miss
    have one := Builtin.unique_row s a
    rw [Builtin.ledger.2.1.count,ite_eq_right miss] at one
    contradiction
  have present : (s,a) ∈ Builtin.Cases.matrix :=
    List.mem_product.mpr ⟨MatchRelG3CliInnerAliases.all_decoded_choices s, by cases a <;> simp⟩
  exact ⟨distinct.1.count.trans (ite_eq_left (List.mem_product.mpr ⟨member,hit⟩)),
    distinct.2.count.trans (ite_eq_left (List.mem_product.mpr ⟨member,present⟩))⟩

theorem inner_trace (files : BuiltinPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (input : Input) (fs : Services I S) (fmt : Format I S) (args : List String) (io : Emit.Service)
    (choice : Option RegexConfig.InnerBackend) :
    execute files states edges t ns (withInner input choice) fs fmt args io =
      execute files states edges t ns input fs fmt args io := by
  have startup : Config.startup (withInner input choice) fs fmt = Config.startup input fs fmt := by
    simp only [Config.startup,Config.resolved,withInner]
  have work : analysis files (withInner input choice) fs states edges t ns =
      analysis files input fs states edges t ns := by
    funext c
    have sel : (withInner input choice).options.selection =
        {input.options.selection with inner := choice.getD MatchRelG3CliEndpoint.defaultSelection.inner} := rfl
    rw [analysis,sel,Orient.analyze_inner]
    rfl
  rw [execute,execute,work,Emit.run,Emit.run,Emit.program,Emit.program,startup]
  rfl

theorem representative_trace (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input) (states edges : Nat) (t : Time) (ns : Nat)
    (fs : Services I S) (fmt : Format I S) (io : Emit.Service) :
    let rep := Builtin.representative input.options.selection
    let alt := withInner input (some rep.inner)
    alt.options.selection = rep ∧ mode alt = mode input ∧
      cli pinFiles states edges t ns svc args fs fmt io =
        some (execute pinFiles.builtin states edges t ns alt fs fmt args io) := by
  dsimp only
  rw [inner_trace,entry pin ordinary]
  refine ⟨?_,rfl,rfl⟩
  unfold Builtin.representative
  split <;> rfl

end Publish

variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

open Publish (rows selections mode coverage)

theorem match_process_routes (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (rendered : DurationReading ns) :
    let sel := input.options.selection
    let rep := Builtin.key sel cfg.alphabet
    let alt := MatchRelG3CliInnerAliases.withInner input (some rep.1.inner)
    rows.length = 252 ∧ selections.length = 972 ∧
    rows.count (.analysis,rep) = 1 ∧ rows.count (mode input,rep) = 1 ∧
    selections.count (.analysis,sel,cfg.alphabet) = 1 ∧
    selections.count (mode input,sel,cfg.alphabet) = 1 ∧
    alt.options.selection = rep.1 ∧
    MatchRelG3CliInnerAliases.factoryRoute rep.1 = MatchRelG3CliInnerAliases.factoryRoute sel ∧
    (∀ io, Publish.cli pinFiles states edges t ns svc args fs fmt io =
      some (Publish.execute pinFiles.builtin states edges t ns alt fs fmt args io)) ∧
    ∃ out, Publish.process pinFiles states edges t ns svc args fs fmt = some out ∧
      Publish.Outcome pinFiles states edges t ns svc args input fs fmt out := by
  have ready : Builtin.Ready states edges t input fs fmt := by
    intro c h ok
    cases Except.ok.inj (start.symm.trans ok)
    exact domain
  obtain ⟨out,⟨done,why,_⟩,_⟩ := match_process_source_complete pin ordinary ready rendered
  have aliased := Publish.representative_trace pin ordinary states edges t ns fs fmt
  exact ⟨Publish.lengths.1,Publish.lengths.2,(coverage ..).1,(coverage ..).1,
    (coverage ..).2,(coverage ..).2,(aliased Emit.good).1,Builtin.factory_same _,
    fun stream => (aliased stream).2.2,out,done,why⟩

end RegexRel.SourceMatch
