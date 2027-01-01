import RegexRel.OneReader.MatchFundedTotal
import RegexRel.OneReader.MatchBudgetRefusalBody

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- The only external services permitted by this Match caller are its
clock samples, library Result control operations, the pinned promotions,
and explicit value destruction. Every uninstalled first-party call is
refused rather than supplied an arbitrary result. -/
def externalWorld (parse build : Nat) : World where
  tagNumber t := if t == "Err" || t == "Some" || t == "Break" then 1 else 0
  const n := match n with
    | "analysis::analyze_match_with_backend::promoted[0]" => some (.ref 72 [])
    | "std::time::Duration::ZERO" => some (.nat 0)
    | _ => none
  call name args s :=
    match name,args with
    | "Instant::now",[] => some (.node "Instant" [],s)
    | "Instant::elapsed",[.ref 5 []] => some (.nat parse,s)
    | "Instant::elapsed",[.ref 36 []] => some (.nat build,s)
    | "<Result<(), AnalyzeError> as Try>::branch",[.node "Err" [x]] =>
        some (.node "Break" [.node "Err" [x]],s)
    | "<Result<(), AnalyzeError> as Try>::branch",[.node "Ok" [x]] =>
        some (.node "Continue" [x],s)
    | "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
        [.node "Err" [x]] => some (.node "Err" [x],s)
    | "@drop",[.ref k [],v] => some (.node "()" [],s.set 73 (MatchRoute.record (s 73) k v))
    | _,_ => none

/-- Only used to transport the inherited successful-prefix lemma. The
closed world's execution does not use this record, or any first-party
callback supplied by it. -/
def clockCalls (parse build : Nat) : MatchRoute.Calls where
  parse := fun _ _ => .error ("uninstalled",.node "uninstalled" [])
  unsupported := fun _ _ _ _ _ _ => .node "uninstalled" []
  into := fun _ => .node "uninstalled" []
  required := fun _ _ => .error (.node "uninstalled" [])
  refusal := fun _ _ _ _ _ _ _ => .node "uninstalled" []
  build := fun _ => .node "uninstalled" []
  remaining := fun _ _ => none
  backend := fun _ _ _ _ _ => .node "uninstalled" []
  makeReport := fun _ _ _ _ _ _ _ => .node "uninstalled" []
  validate := fun _ _ _ => (.error (.node "uninstalled" []),.node "uninstalled" [])
  parseTime := .nat parse
  buildTime := .nat build

def closedBase (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build : Nat) : World :=
  installGraphWorker (installBudget
    (MatchParserRefusal.world (externalWorld parse build) img pb cfg form r enc parse) img cfg form) img samples

def closedWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) : World :=
  MatchSizeRefusal.timeoutWorld (closedBase img samples pb cfg form r enc parse build)
    img r enc cfg form sf B R d bf

/-- The reached successful prefix has identical transitions in the closed
world, where no first-party result can come from the legacy callback. -/
theorem closedFunded_path (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (s : Store) :
    follow (closedWorld img samples pb cfg form r enc parse build sf B R d bf) MatchRoute.coreCode
      [0,1,2,5,12,13,15,17,18,19,21,22,24] s =
    follow (fundedCallerWorld (clockCalls parse build) img samples pb cfg form sf B R d bf)
      MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22,24] s := by
  change follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _ =
    follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> first | rfl |
    simp [Option.bind_assoc,Store.set,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      closedWorld,closedBase,MatchSizeRefusal.timeoutWorld,MatchSizeRefusal.sizeWorld,
      MatchSizeRefusal.graphDrop,MatchSizeRefusal.baseWithZero,MatchSizeRefusal.installRefusal,
      MatchParserRefusal.world,MatchParserRefusal.clock,externalWorld,fundedCallerWorld,
      frontendWorld,install,installBudget,installGraphWorker,installUnsupportedCall,
      installReportErrorLeaves,installReportParser,MatchRoute.world,clockCalls]

end RegexRel.OneReader.MatchSizeBuilderCalls
