module

public import RegexRel.SourceMatch.Resource.Forward
public import RegexRel.SourceMatch.Resource.ForwardAst
public import RegexRel.SourceMatch.Resource.ForwardConstruction
public import RegexRel.SourceMatch.Resource.ForwardOutput

/-! Combine the parser, retained AST, builder, worker, validator and text
publication reserves on one canonical receipt. This charges both the
retained AST and the graph when they can coexist. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustParserRecursive (Parsed)
open RustNfaArena (Nfa)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchRelB2MirSyntaxBudget (treeSize)

def forwardPayload (input : Input) (cfg : NativeConfig) (tree : Parsed) : Nat :=
  max (parserBytes input.pattern)
    (retainedPatternBytes input.pattern + builderBytes tree +
      workerBytes cfg input.subject (planFor tree).states)

/-- Exact syntax constraints and the resource lifetime bounds also hold before
any cap or clock decision. The parser heap snapshots are governed by their
explicit allocation contract. -/
structure ForwardPhases (input : Input) (cfg : NativeConfig) (tree : Parsed) (g : Nfa) : Prop where
  consumed : tree.next = scalarSlots input.pattern
  astNodes : (treeSize tree.expr).nodes ≤ scalarSlots input.pattern + 2
  repeatDepth : 3 * (treeSize tree.expr).repeatDepth ≤ scalarSlots input.pattern + 1
  invocations : buildCalls tree.expr ≤ (scalarSlots input.pattern + 2) * (planFor tree).states
  parser : ∀ live : ParserPayload, live.Fits (scalarSlots input.pattern) →
    live.bytes ≤ forwardPayload input cfg tree
  building : retainedAstBytes tree.expr + builderBytes tree ≤ forwardPayload input cfg tree
  working : retainedAstBytes tree.expr + Build.payload g.states +
    workerBytes cfg input.subject (planFor tree).states ≤ forwardPayload input cfg tree

theorem forward_phases {input : Input} {cfg : NativeConfig} {tree : Parsed} {g : Nfa}
    (prepared : prepare cfg input.pattern input.subject = .ok tree)
    (stored : ForwardStorage cfg input tree g) :
    ForwardPhases input cfg tree g := by
  obtain ⟨consumed,nodes,depth⟩ := parser_exact_syntax_bounds prepared
  have frames := plan_depth (prepare_ok.mp prepared).2.1
  have calls := build_calls_le MatchRelG3CliEndpoint.wordMax tree.expr
  have retained := retained_ast_from_prepare prepared
  refine ⟨consumed,nodes,depth,calls.trans (Nat.mul_le_mul_right _ frames),?_,?_,?_⟩
  · intro live fits
    exact (parser_payload fits).trans (Nat.le_max_left ..)
  · exact ((Nat.add_le_add_right retained _).trans (Nat.le_add_right ..)).trans (Nat.le_max_right ..)
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add retained stored.joint).trans (by
      rw [← Nat.add_assoc]
      exact Nat.le_max_right ..)

variable {I S : Type} {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {input : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {cfg : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat}
  {t : Public.Time} {tree : Parsed}

/-- One reserve certificate across the admitted source phases. Publication
and verdicts are obtained from the existing checked process route. The
byte cap for the ordinary text body is computed from the subject alone. -/
theorem forward_match_reserve_with_phases
    (pin : ProcessPin.load files = some p)
    (ordinary : Argv.Ordinary svc args input)
    (startup : Config.startup input fs fmt = .ok (cfg, header))
    (selection : input.options.selection = defaultSelection)
    (prepared : prepare cfg input.pattern input.subject = .ok tree)
    (time : t.Valid input.subject.length)
    (rendered : DurationReading ns) :
    ∃ r report out,
      Publish.Published files (planFor tree).states (planFor tree).edges t ns
        svc args input fs fmt cfg header r ∧
      ForwardPhases input cfg tree r.analysis.graph ∧
      ForwardStorage cfg input tree r.analysis.graph ∧
      NfaReserve.Bound (forwardWorker input t cfg tree r) Public.collisions report out ∧
      out.live.report.raw = r.analysis.raw ∧
      r.validator.visits ≤ scalarSlots input.subject ∧
      (input.options.json = false →
        let a := Publish.answer input fs (planFor tree).states (planFor tree).edges t ns r
        (Publish.bytes input a).size ≤ textBytes input.subject ∧
        (header ++ Publish.bytes input a).size ≤ textPublicationBytes header input.subject) ∧
      ((scalarSlots input.subject + 1 ≤ cfg.cap.toNat) →
        (∀ i < scalarSlots input.subject, MatchSource.clock t.worker i < cfg.deadline.toNat) →
        let a := Publish.answer input fs (planFor tree).states (planFor tree).edges t ns r
        (MatchCLI.status a = .yes ∨ MatchCLI.status a = .no) ∧
        (MatchCLI.status a = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
        (MatchCLI.status a = .no ↔ ¬ Public.Member cfg input.pattern input.subject)) := by
  obtain ⟨r,report,out,o,pub,storage,_,budget,_,raw,same,_,_,visits,decides⟩ :=
    forward_match_reserve_sound pin ordinary startup selection prepared time rendered
  exact ⟨r,report,out,pub,forward_phases prepared storage,storage,budget,raw,same ▸ visits,
    fun text => forward_text_publication pub text (prepare_ok.mp prepared).2.2.2.2,decides⟩

end RegexRel.SourceMatch.Resource
