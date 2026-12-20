module

public import RegexRel.SourceMatch.PublicPin
public import RegexRel.SourceMatch.PublicRun

/-!
# Entry certificate for the public analyzer

For the fixed ABI, every accepted register assignment, Rust call, branch,
cleanup and continuation has a unique slot. The table is deliberately
partial. The operand projection and Rust meaning of those templates belong
to the named frontend. Lean checks the templates against all block bytes,
and executes their typed control flow with executable services.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public.Entry

open MatchRelG3Analyze (Step captured)
open PublicPin (Body Block pinBodies pin14920 pin14890 pin6592 pin14909 pin15145)

def encode : Nat → Step → Option Block
  | 0, .start .parse 1 => some
    ⟨[],
      r###"_5 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩
  | 1, .parse .pattern 2 => some
    ⟨[],
      r###"_7 = parse(copy _1, copy _3) -> [return: bb2, unwind unreachable];"###⟩
  | 2, .parseBranch 5 4 3 => some
    ⟨[r###"_8 = discriminant(_7);"###],
      r###"switchInt(move _8) -> [0: bb5, 1: bb4, otherwise: bb3];"###⟩
  | 3, .unreachable => some
    ⟨[],
      r###"unreachable;"###⟩
  | 4, .classify 6 => some
    ⟨[r###"_11 = &((_7 as Err).0: parser::FrontendError);"###, r###"_13 = &((*_11).0: parser::FrontendErrorKind);"###, r###"_14 = const analysis::analyze_match_with_backend::promoted[0];"###],
      r###"_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb6, unwind unreachable];"###⟩
  | 5, .readTime .parse 12 => some
    ⟨[r###"_9 = move ((_7 as Ok).0: ast::Expr);"###, r###"_6 = move _9;"###, r###"_23 = &_5;"###],
      r###"_22 = Instant::elapsed(move _23) -> [return: bb12, unwind unreachable];"###⟩
  | 6, .classifyBranch 8 7 => some
    ⟨[],
      r###"switchInt(move _12) -> [0: bb8, otherwise: bb7];"###⟩
  | 7, .readTime .parse 9 => some
    ⟨[r###"_10 = move ((_7 as Err).0: parser::FrontendError);"###, r###"_16 = Query::Match;"###, r###"_17 = const "regex";"###, r###"_19 = &_5;"###],
      r###"_18 = Instant::elapsed(move _19) -> [return: bb9, unwind unreachable];"###⟩
  | 8, .convertError 11 => some
    ⟨[r###"_20 = move ((_7 as Err).0: parser::FrontendError);"###],
      r###"_21 = <FrontendError as Into<AnalyzeError>>::into(copy _20) -> [return: bb11, unwind unreachable];"###⟩
  | 9, .unsupported .matchQuery "regex" 10 => some
    ⟨[],
      r###"_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb10, unwind unreachable];"###⟩
  | 10, .success 26 => some
    ⟨[r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"###],
      r###"goto -> bb26;"###⟩
  | 11, .jump 26 => some
    ⟨[r###"_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"###],
      r###"goto -> bb26;"###⟩
  | 12, .start .build 13 => some
    ⟨[],
      r###"_24 = Instant::now() -> [return: bb13, unwind unreachable];"###⟩
  | 13, .compile 14 => some
    ⟨[r###"_26 = &_6;"###],
      r###"_25 = Nfa::from_expr(copy _26) -> [return: bb14, unwind unreachable];"###⟩
  | 14, .readTime .build 15 => some
    ⟨[r###"_28 = &_24;"###],
      r###"_27 = Instant::elapsed(move _28) -> [return: bb15, unwind unreachable];"###⟩
  | 15, .dispatch .input 16 => some
    ⟨[r###"_30 = &_6;"###, r###"_31 = &_25;"###],
      r###"_29 = <dyn RelationBackend as RelationBackend>::match_input(copy _4, copy _30, copy _31, copy _2, copy _3) -> [return: bb16, unwind unreachable];"###⟩
  | 16, .report .input .parse .build 17 => some
    ⟨[r###"_33 = &_25;"###],
      r###"_32 = report_from_match_outcome(copy _33, copy _2, copy _29, copy _3, copy _22, copy _27, copy _4) -> [return: bb17, unwind unreachable];"###⟩
  | 17, .validate .input 18 => some
    ⟨[r###"_36 = &mut _32;"###, r###"_37 = &_25;"###],
      r###"_35 = validate_match_witness(copy _36, copy _37, copy _2) -> [return: bb18, unwind unreachable];"###⟩
  | 18, .tryBranch 19 => some
    ⟨[],
      r###"_34 = <Result<(), AnalyzeError> as Try>::branch(move _35) -> [return: bb19, unwind unreachable];"###⟩
  | 19, .checkBranch 20 21 3 => some
    ⟨[r###"_38 = discriminant(_34);"###],
      r###"switchInt(move _38) -> [0: bb20, 1: bb21, otherwise: bb3];"###⟩
  | 20, .successCleanup .graph 23 => some
    ⟨[r###"_40 = move _32;"###, r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _40);"###],
      r###"drop(_25) -> [return: bb23, unwind unreachable];"###⟩
  | 21, .residual 22 => some
    ⟨[r###"_39 = move ((_34 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"###],
      r###"_0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _39) -> [return: bb22, unwind unreachable];"###⟩
  | 22, .cleanup .report 24 => some
    ⟨[],
      r###"drop(_32) -> [return: bb24, unwind unreachable];"###⟩
  | 23, .cleanup .expression 26 => some
    ⟨[],
      r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩
  | 24, .cleanup .graph 25 => some
    ⟨[],
      r###"drop(_25) -> [return: bb25, unwind unreachable];"###⟩
  | 25, .cleanup .expression 26 => some
    ⟨[],
      r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩
  | 26, .finish => some
    ⟨[],
      r###"return;"###⟩
  | _, _ => none

def emit (code : Array Step) : Option (List Block) :=
  code.toList.zipIdx.mapM fun (op,slot) => encode slot op

theorem all_blocks : emit captured = some pin14920.blocks := rfl

theorem entry_operands :
    pin14909.blocks = [⟨["_1 = AutomataBackend;", "_0 = &_1;"], "return;"⟩] ∧
    pin14890.blocks = [⟨["_5 = const analysis::analyze_match::promoted[0];",
      "_4 = copy _5 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"],
      "_0 = analyze_match_with_backend(copy _1, copy _2, copy _3, move _4) -> [return: bb1, unwind unreachable];"⟩,
      ⟨[], "return;"⟩] ∧
    pin15145.blocks = [⟨["_1 = FrontendErrorKind::Unsupported;", "_0 = &_1;"], "return;"⟩] ∧
    pin6592.blocks = [⟨[],
      "_0 = nfa_match_input(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"⟩,
      ⟨[], "return;"⟩] := ⟨rfl,rfl,rfl,rfl⟩

theorem wrong_operands :
    encode 1 (.parse .input 2) = none ∧ encode 15 (.dispatch .pattern 16) = none ∧
    encode 16 (.report .input .build .parse 17) = none ∧ encode 17 (.validate .pattern 18) = none ∧
    encode 20 (.successCleanup .report 23) = none ∧ encode 25 (.cleanup .graph 26) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def wrappers := [pin14890,pin14909,pin14920,pin15145,pin6592]

theorem included : ∀ b ∈ wrappers, b ∈ pinBodies := by
  intro b h
  simp only [wrappers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact List.mem_of_getElem? (i := 28) rfl
  · exact List.mem_of_getElem? (i := 29) rfl
  · exact List.mem_of_getElem? (i := 30) rfl
  · exact List.mem_of_getElem? (i := 31) rfl
  · exact List.mem_of_getElem? (i := 10) rfl

def code (rows : List String) (program : Array Step) : Option (Array Step) := do
  let blocks ← emit program
  let body := {pin14920 with blocks}
  if body.check rows && wrappers.all (·.check rows) then some program else none

theorem code_bound {rows} (bound : ∀ b ∈ pinBodies, PublicPin.Bound b rows) :
    code rows captured = some captured := by
  have all : wrappers.all (·.check rows) = true :=
    List.all_eq_true.mpr (fun b h => PublicPin.Body.check_iff.mpr (bound b (included b h)))
  have one : pin14920.check rows = true :=
    PublicPin.Body.check_iff.mpr (bound _ (included _ (by simp [wrappers])))
  unfold code
  rw [all_blocks]
  change (if pin14920.check rows && wrappers.all (·.check rows) then some captured else none) = _
  rw [all,one]
  rfl

variable {files : PublicPin.Files} {p : MatchRelA1MirDecode.Lookup}

theorem bound (pin : PublicPin.load files = some p) :
    ∃ text : String, files.nfa.mir = text.toUTF8 ∧
      code (Artifact.rows text) captured = some captured ∧
      ∀ b ∈ wrappers, b.codeAt (Artifact.rows text) = b.program := by
  obtain ⟨s,eq,h⟩ := PublicPin.library_bound pin
  exact ⟨s,eq,code_bound h,fun b hb => (h _ (included b hb)).code⟩

end RegexRel.SourceMatch.Public.Entry
