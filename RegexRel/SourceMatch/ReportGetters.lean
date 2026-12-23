module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.ReportPhases
public import RegexRel.SourceMatch.PublicPin

/-!
# Metadata calls on the public Automata backend

Read the five literal-return blocks from the admitted MIR. The selection
getter returns None, while name, version, orientation and witness order
are string constants. These bodies have no other calls or branches.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Report

open PublicPin (pin6485 pin6499 pin6509 pin7015 pin7030)
open Fix04.PublicPin (pinBodies)
open MatchRelA4BaseReport (Runtime invocationRuntime runAssumptions pinnedAssumptions
  runBase pinnedBase)
open MatchRelG3RawNfa (NativeConfig)

/-- Decoder for the pinned ASCII getter form. No escapes or second
statement are part of this fragment. -/
def readString (program : String) : Option String :=
  let prefixText := "    bb0: {\n        _0 = const \""
  let tail := "\";\n        return;\n    }\n}\n"
  let value := (program.toList.drop prefixText.length).take
    (program.length - prefixText.length - tail.length)
  if value.all (fun c => c.isAlphanum || c == '_' || c == '.') ∧
      program = prefixText ++ String.ofList value ++ tail then some (String.ofList value) else none

def readRuntime (cfg : NativeConfig) (ls : List String) : Option Runtime := do
  let name ← readString (pin7015.codeAt ls)
  let version ← readString (pin7030.codeAt ls)
  let orientation ← readString (pin6485.codeAt ls)
  guard (pin6499.codeAt ls =
    "    bb0: {\n        _0 = std::option::Option::<OrientationSelection>::None;\n        return;\n    }\n}\n")
  let order ← readString (pin6509.codeAt ls)
  return ⟨id, id, 0, name, version, orientation, .absent, order,
    .strings (runAssumptions pinnedAssumptions cfg.settings), true⟩

private theorem render_one (statement : String) :
    Artifact.join [({statements := [statement], terminator := "return;"} : PublicPin.Block).render 0] ++
      "}\n" = "    bb0: {\n        " ++ statement ++ "\n        return;\n    }\n}\n" := by
  simp [Artifact.join, PublicPin.Block.render, String.append_assoc,
    show Nat.repr 0 = "0" by
      rw [Nat.repr_of_lt (by decide), String.singleton_eq_ofList, Nat.digitChar_eq_zero.mpr rfl]]
  rw [← String.append_assoc, show "    bb0: {\n" ++ "        " = "    bb0: {\n        " by decide +kernel]

theorem metadata_from_mir {text : String} (image : PublicPin.Image text.toUTF8 pinBodies)
    (cfg : NativeConfig) :
    readRuntime cfg (Artifact.rows text) =
      some (invocationRuntime cfg.settings .automata .forward) := by
  have body (b : PublicPin.Body) (i : Nat) (atIndex : pinBodies[i]? = some b) :
      b.codeAt (Artifact.rows text) = b.program :=
    (image.read (List.mem_of_getElem? atIndex)).code
  rw [readRuntime, body pin7015 12 rfl, body pin7030 13 rfl, body pin6485 6 rfl,
    body pin6499 7 rfl, body pin6509 8 rfl,
    show readString pin7015.program = some "in_process_automata" by
      simp only [PublicPin.Body.program, pin7015, List.zipIdx, List.map_cons, List.map_nil, render_one]
      decide +kernel,
    show readString pin7030.program = some "0.1.2" by
      simp only [PublicPin.Body.program, pin7030, List.zipIdx, List.map_cons, List.map_nil, render_one]
      decide +kernel,
    show readString pin6485.program = some "forward" by
      simp only [PublicPin.Body.program, pin6485, List.zipIdx, List.map_cons, List.map_nil, render_one]
      decide +kernel,
    show readString pin6509.program = some "shortest_codepoint_length_then_lowest_scalar_value" by
      simp only [PublicPin.Body.program, pin6509, List.zipIdx, List.map_cons, List.map_nil, render_one]
      decide +kernel,
    show pin6499.program =
      "    bb0: {\n        _0 = std::option::Option::<OrientationSelection>::None;\n        return;\n    }\n}\n"
      by
      simp only [PublicPin.Body.program, pin6499, List.zipIdx, List.map_cons, List.map_nil, render_one]
      decide +kernel, MatchRelA4BaseReport.pinned_assumptions_exact]
  rfl

variable {files : PublicPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

theorem source_base (pin : Fix04.PublicPin.load files = some p) (cfg : NativeConfig)
    (timing : MatchJSON.Measured) (width : PhasesFit timing)
    (e : NfaEvidence files.nfa f mem hash x stride r out o) :
    ∃ text : String, files.nfa.mir = text.toUTF8 ∧
      (readRuntime cfg (Artifact.rows text)).bind (fun svc =>
        runBase pinnedBase svc (baseArgs cfg timing x.graph out.live.report)) =
          some (baseRow cfg timing x.graph out.live.report) := by
  have image := Fix04.PublicPin.library_bound pin
  obtain ⟨text, encoding, _⟩ := image
  have bound := Fix04.PublicPin.library_bound pin
  rw [encoding] at bound
  refine ⟨text, encoding, ?_⟩
  rw [metadata_from_mir bound, Option.bind_some]
  exact base_executes cfg timing width e

theorem changed_getter :
    readString "    bb0: {\n        _0 = const \"reversed\";\n        return;\n    }\n}\n" =
      some "reversed" ∧
    readString "    bb0: {\n        _0 = const \"forward\";\n        goto -> bb1;\n    }\n}\n" = none := by
  decide +kernel

end RegexRel.SourceMatch.Report
