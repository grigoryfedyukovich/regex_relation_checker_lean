module

public import RegexRel.SourceMatch.JsonOutSchema
public import RegexRel.SourceMatch.JsonOutControls
public import RegexRel.SourceMatch.PublishQualified

/-! Selection of the interpreted JSON continuation, format literals and
Serde discriminants from the checked MIR images. The common frontend
contract still covers the interpretation of blocks, local types and
library calls. The output theorem takes no answer from a JSON oracle. -/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchCLI (Reply Status)
open MatchRelA4CliJson (pinnedJson)
open MatchRelA4PrettyJson (details)
open SchemaPin (term)
open PublicPin (Body Bound cli16620 cli18055)
open ProcessPin (Files load cli18819 pin5478 pin52992 pin64115)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def statement (body : Body) (bb i : Nat) : Option String :=
  body.blocks[bb]?.bind fun op => op.statements[i]?

/-- The two patch names, search direction and println suffix are
reconstructed independently from the certificate. -/
structure Plan where
  first : String
  second : String
  forward : Bool
  newline : Bool
  deriving DecidableEq

def selected : Plan := ⟨pinnedJson.renderingKey,pinnedJson.totalKey,true,true⟩

def Plan.operands (choice : Plan) : List (Option String) :=
  [some ("_155 = const \"" ++ choice.first ++ "\";"),
   some ("_162 = const \"" ++ choice.second ++ "\";"),
   some ("_38 = core::str::<impl str>::" ++ (if choice.forward then "find" else "rfind") ++
     "::<&std::string::String>(copy _39, move _41) -> [return: bb16, unwind unreachable];"),
   some (if choice.newline then r###"_172 = const b"\xc0\x01\n\x00";"###
      else r###"_172 = const b"\xc0\x00";"###)]

def readPlan (main helper : Body) : List (Option String) :=
  [statement main 97 1,statement main 100 1,term helper 15,statement main 106 1]

theorem operands : readPlan cli16620 cli18819 = selected.operands := rfl

theorem Plan.unique {x y : Plan} (same : x.operands = y.operands) : x = y := by
  rcases x with ⟨x₁,x₂,x₃,x₄⟩
  rcases y with ⟨y₁,y₂,y₃,y₄⟩
  simp only [operands,List.cons.injEq,Option.some.injEq,String.append_left_inj,
    String.append_right_inj] at same
  obtain ⟨a,b,c,d,_⟩ := same
  have dir : x₃ = y₃ := by
    cases x₃ <;> cases y₃ <;> first | rfl | simp at c
  have feed : x₄ = y₄ := by
    cases x₄ <;> cases y₄ <;> first | rfl | simp at d
  rw [a,b,dir,feed]

theorem decode_iff (x : Plan) : readPlan cli16620 cli18819 = x.operands ↔ x = selected :=
  ⟨fun eq => Plan.unique (eq.symm.trans operands),fun eq => eq.symm ▸ operands⟩

theorem altered_key (key : String) (diff : key ≠ "total_ms") :
    readPlan cli16620 cli18819 ≠ ({selected with second := key}).operands :=
  fun eq => diff (congrArg Plan.second ((decode_iff _).mp eq))

theorem altered_search :
    readPlan cli16620 cli18819 ≠ ({selected with forward := false}).operands :=
  fun eq => Bool.false_ne_true (congrArg Plan.forward ((decode_iff _).mp eq))

theorem altered_newline :
    readPlan cli16620 cli18819 ≠ ({selected with newline := false}).operands :=
  fun eq => Bool.false_ne_true (congrArg Plan.newline ((decode_iff _).mp eq))

def timingOps (main : Body) :=
  [statement main 88 0, statement main 88 1, term main 88, term main 89, term main 93,
   term main 95, statement main 96 0, term main 96, term main 97, term main 100, term main 107]

def timingImage : List (Option String) :=
  [some "_135 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128);",
   some "_136 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).6: u128);",
   some "_137 = Instant::now() -> [return: bb89, unwind unreachable];",
   some "_141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];",
   some "_148 = Instant::elapsed(move _149) -> [return: bb95, unwind unreachable];",
   some "_146 = Duration::as_millis(move _147) -> [return: bb96, unwind unreachable];",
   some "(((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128) = move _146;",
   some "_150 = Timings::refresh_total(move _151) -> [return: bb97, unwind unreachable];",
   some "_153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];",
   some "_160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];",
   some "_166 = std::io::_print(move _167) -> [return: bb108, unwind unreachable];"]

theorem timing_operands : timingOps cli16620 = timingImage := rfl

def editOps (helper err : Body) :=
  [statement helper 2 1, statement helper 7 1, term helper 16, term helper 17, statement helper 19 0,
   statement helper 20 1,term helper 21,statement helper 11 1,statement err 1 1]

def editImage : List (Option String) :=
  [some r###"_14 = const b"\x01\"\xc0\x03\": \xc0\x00";"###,
   some r###"_25 = const b"\x01\"\xc0\x03\": \xc0\x00";"###,
   some "switchInt(move _42) -> [1: bb17, 0: bb18, otherwise: bb26];",
   some "_46 = std::string::String::len(move _47) -> [return: bb19, unwind unreachable];",
   some "_48 = AddWithOverflow(copy _37, copy _46);",
   some "_44 = std::ops::Range::<usize> { start: copy _37, end: move _45 };",
   some "_43 = std::string::String::replace_range::<std::ops::Range<usize>>(copy _1, move _44, copy _49) -> [return: bb22, unwind unreachable];",
   some r###"_35 = const b"2internal error while finalizing JSON timing field \xc0\x00";"###,
   some r###"_10 = const b"%internal error while rendering JSON: \xc0\x00";"###]

theorem edit_operands : editOps cli18819 cli18055 = editImage := rfl

def variant (ty : String) (disc : Nat) (name : String) (dest : Nat) :=
  "_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const \"" ++
    ty ++ "\", const " ++ SchemaPin.index disc ++ "_u32, const \"" ++ name ++ "\"" ++
    SchemaPin.target dest

theorem query_operand : term pin5478 2 = some (variant "Query" 4 "match" 7) := rfl

theorem unsupported_operand :
    term pin52992 2 = some (variant "FrontendErrorKind" 1 "unsupported" 4) := rfl

def ordinal : Status → Nat
  | .yes => 0 | .no => 1 | .unknown => 2 | .unsupported => 3

theorem verdict_operand (r : Reply) :
    let i := ordinal (MatchCLI.status r)
    term pin64115 (5-i) = some (variant "Verdict" i (details r).1 6) := by
  cases r with
  | declined _ => rfl
  | normal doc =>
    rcases doc with ⟨⟨decision,_,_,_⟩,_⟩
    cases decision <;> rfl

def Loaded (f : Files) : Prop :=
  (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
    Bound cli16620 (Artifact.rows text) ∧ Bound cli18819 (Artifact.rows text) ∧
    Bound cli18055 (Artifact.rows text)) ∧
  (∃ text : String, f.builtin.publicFiles.nfa.mir = text.toUTF8 ∧
    Bound pin5478 (Artifact.rows text) ∧ Bound pin52992 (Artifact.rows text) ∧
    Bound pin64115 (Artifact.rows text) ∧ SchemaPin.Inventory (Artifact.rows text)) ∧
  (∀ x, readPlan cli16620 cli18819 = x.operands ↔ x = selected) ∧
  timingOps cli16620 = timingImage ∧ editOps cli18819 cli18055 = editImage

theorem loaded {f : Files} {p} (ok : load f = some p) : Loaded f := by
  obtain ⟨cli,eq,main⟩ := ProcessPin.run_bound ok
  obtain ⟨lib,same,inv⟩ := SchemaPin.inventory ok
  have library := (ProcessPin.load_iff.mp ok).1
  rw [same] at library
  refine ⟨⟨cli,eq,main,?_,?_⟩,⟨lib,same,?_,?_,?_,inv⟩,decode_iff,timing_operands,edit_operands⟩
  · obtain ⟨u,id,h⟩ := ProcessPin.patch_bound ok
    rw [eq] at id
    have : cli = u := by cases cli; cases u; congr
    exact this.symm ▸ h
  · obtain ⟨u,id,h⟩ := ProcessPin.json_error_bound ok
    rw [eq] at id
    have : cli = u := by cases cli; cases u; congr
    exact this.symm ▸ h
  · exact library.read (List.mem_of_getElem? (show ProcessPin.pinBodies[0]? = some pin5478 from rfl))
  · exact library.read (List.mem_of_getElem? (show ProcessPin.pinBodies[1]? = some pin52992 from rfl))
  · exact library.read (List.mem_of_getElem? (show ProcessPin.pinBodies[3]? = some pin64115 from rfl))

theorem pinned {f : Files} {p} (ok : load f = some p) (b : RegexConfig.Backend)
    (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    Loaded f ∧ render b m r old =
      if MatchCLI.elapsed (.result r) < 2^128 then some (.ok (MatchRelF3.jsonBytes b m r)) else none :=
  ⟨loaded ok,render_exact b m r old⟩


open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3MeterWidths (DurationReading)
open MatchRelA4Unsupported (ofIssue)

variable {f : Files} {p : MatchRelA1MirDecode.Lookup} {cfg : NativeConfig}
  {header : ByteArray} {t : Public.Time} {states edges ns : Nat} {input : Input}
  {fs : Services I S} {fmt : Format I S} {svc : Argv.Services} {args : List String}

theorem rejected_widths (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    {pat s : String} {e : MatchCLI.Issue}
    (ready : Parse.Ready pat) (bad : Parse.run cfg pat = .error (ofIssue e))
    (valid : t.Valid s.length) (duration : DurationReading ns) :
    Widths b m (Publish.declined cfg t ns pat s e) := by
  have limits := (Parse.on_failure _ _ _ bad).bounds
  have address : pat.utf8ByteSize < 2^64 := ready.bytes.trans_lt (by decide)
  exact declined_widths b m ⟨limits.1.trans_lt address,limits.2.trans_lt address⟩ valid duration

theorem recover_output (json : input.options.json = true) (cfg : NativeConfig)
    (header : ByteArray) (r : Reply) (fits : MatchCLI.FitsTime (.result r)) :
    recover input.options.selection.backend (MatchOrient.mode input.options.selection.orientation)
      header.size (Publish.output input cfg header r).out = some r := by
  simp only [Publish.output,Publish.bytes,json,↓reduceIte]
  exact prefixed_recovery _ _ _ 0 header ((render_success_iff ..).mpr ⟨fits,rfl⟩)

/-- The selected process alone, given the known header length and route,
recovers the very reply satisfying all four decision laws. -/
theorem qualified (pin : load f = some p)
    (ordinary : Argv.Ordinary svc args input) (json : input.options.json = true)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Public.Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (duration : DurationReading ns) :
    let b := input.options.selection.backend
    let m := MatchOrient.mode input.options.selection.orientation
    Loaded f ∧ ∃ (out : MatchCLI.Process) (r : Reply),
      Publish.process f states edges t ns svc args fs fmt = some out ∧
      recover b m header.size out.out = some r ∧ Widths b m r ∧
      Publish.Decision (Publish.Fit input fs states edges t cfg)
        (Public.Member cfg input.pattern input.subject) r := by
  obtain ⟨receipt,h,_⟩ := match_process_source_qualified pin ordinary start domain admitted duration
  have widthsOk := normal_widths (MatchRelG3CliEndpoint.platform states edges)
    (input.job_typed fs states edges) (by rw [domain.machine]; decide)
    (domain.subjectBytes.trans (by decide)) h.detail.model domain.time duration
  exact ⟨loaded pin,_,_,h.delivered,recover_output json _ _ _ h.fits,widthsOk,h.decision⟩

end RegexRel.SourceMatch.JsonOut
