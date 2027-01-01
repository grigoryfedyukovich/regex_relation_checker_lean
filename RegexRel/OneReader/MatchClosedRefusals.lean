import RegexRel.OneReader.MatchClosedWorld

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
open MatchSizeRefusal (Fields Exit TimeoutExit)
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

theorem closedParsed_path (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (s : Store) :
    follow (closedWorld img samples pb cfg form r enc parse build sf B R d bf) MatchRoute.coreCode
      [0,1,2,5,12] s =
    follow (frontendWorld (clockCalls parse build) img pb cfg form sf B R d bf)
      MatchRoute.coreCode [0,1,2,5,12] s := by
  change follow _ _ ([0,1,2,5] ++ [12]) _ = follow _ _ ([0,1,2,5] ++ [12]) _
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> first | rfl |
    simp [Option.bind_assoc,Store.set,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      closedWorld,closedBase,MatchSizeRefusal.timeoutWorld,MatchSizeRefusal.sizeWorld,
      MatchSizeRefusal.graphDrop,MatchSizeRefusal.baseWithZero,MatchSizeRefusal.installRefusal,
      MatchParserRefusal.world,MatchParserRefusal.clock,externalWorld,frontendWorld,install,
      installBudget,installGraphWorker,installUnsupportedCall,
      installReportErrorLeaves,installReportParser,MatchRoute.world,clockCalls]

/-- Entire size-refusal caller, including actual parser and required_states,
the original refusal report, and explicit expression retirement. No opaque
parser/size/report result is assumed; every other service refuses. -/
theorem closedSizeRefusal {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (reportGate : BuildRefusal.gate img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (why : Refusal) (refused : required tree.expr cfg.cap.toNat = .error why)
    (form : ConfigForm) (s : Store) (input : String) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (parse build B R d bf : Nat) (fits : parse < 2^128) (owner : s 71 = graphWorkerBackend) :
    ∃ pb, Returns (closedWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2) B R d bf)
      MatchRoute.coreCode 0 (callerInitial (s.set 94 MatchParserRefusal.noWorker) cfg form pattern input graphWorkerReceiver)
      (Exit r enc cfg why parse (ParserGroup.modelValue tree.expr) (s 73)) := by
  let init := s.set 94 MatchParserRefusal.noWorker
  let sf := 2*sizeOf tree.expr+2
  let t := beforeSize (clockCalls parse build) init cfg form pattern input graphWorkerReceiver tree
  obtain ⟨pb,hp⟩ := parsedPrefix callerGate parserGate texts scope member parsed (clockCalls parse build)
    form init input graphWorkerReceiver
  have h := hp sf B R d bf
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold prefixRun at h
  rw [callerGate,compiled.2.1] at h
  have closed := (closedParsed_path img samples pb cfg form r enc parse build sf B R d bf
    (callerInitial init cfg form pattern input graphWorkerReceiver)).trans h
  let base := MatchSizeRefusal.graphDrop (closedBase img samples pb cfg form r enc parse build)
  have fields : Fields cfg form parse (ParserGroup.modelValue tree.expr) (s 73) t := by
    constructor <;> simp [t,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,
      MatchRoute.initial,clockCalls,init,owner,graphWorkerReceiver,matchReceiver,graphWorkerBackend]
  have tail := MatchSizeRefusal.sizeFrom12 reportGate sizeGate base rfl rfl r enc cfg form
    (2*sizeOf tree.expr+1) B R d bf why parse fits t tree.expr (s 73) fields cfg.cap.toNat_lt (by omega) refused
  refine ⟨pb,?_⟩
  exact returns_after_path [1,2,5] closed tail

theorem closedBudget_path (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf stop : Nat) (s : Store) :
    follow (closedWorld img samples pb cfg form r enc parse build sf B R d bf) MatchRoute.coreCode
      ([0,1,2,5,12,13,15,17,18,19,21] ++ [stop]) s =
    follow (installBudget (frontendWorld (clockCalls parse build) img pb cfg form sf B R d bf) img cfg form)
      MatchRoute.coreCode ([0,1,2,5,12,13,15,17,18,19,21] ++ [stop]) s := by
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> first | rfl |
    simp [Option.bind_assoc,Store.set,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      closedWorld,closedBase,MatchSizeRefusal.timeoutWorld,MatchSizeRefusal.sizeWorld,
      MatchSizeRefusal.graphDrop,MatchSizeRefusal.baseWithZero,MatchSizeRefusal.installRefusal,
      MatchParserRefusal.world,MatchParserRefusal.clock,externalWorld,frontendWorld,install,
      installBudget,installGraphWorker,installUnsupportedCall,installReportErrorLeaves,
      installReportParser,MatchRoute.world,clockCalls]

/-- Entire post-build timeout using the admitted parser, size, builder and
remaining-budget calls, with real report and ordered caller drops. -/
theorem closedTimeout {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed} {n : Nat}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (reportGate : BuildRefusal.gate img = true) (texts : List String)
    (scope : SourceMatch.Scope.Canonical cfg texts) (member : pattern ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (form : ConfigForm) (s : Store) (input : String) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (extra parse build : Nat) (fits : parse+build < 2^128)
    (timeout : SourceMatch.Guarded.remaining cfg build = none) (owner : s 71 = graphWorkerBackend) :
    ∃ pb g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      Returns (closedWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2)
        (bodyFuel tree.expr).1 (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra))
        MatchRoute.coreCode 0
        (callerInitial (s.set 94 MatchParserRefusal.noWorker) cfg form pattern input graphWorkerReceiver)
        (TimeoutExit r enc cfg n parse build (ParserGroup.modelValue tree.expr) (BuilderEntry.encodeNfa g) (s 73)) := by
  let init := s.set 94 MatchParserRefusal.noWorker
  let sf := 2*sizeOf tree.expr+2
  let B := (bodyFuel tree.expr).1
  let R := (bodyFuel tree.expr).2
  let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
  let bf := 3+extra
  obtain ⟨g,built,_,_,_⟩ := canonicalGraph parsed sized scope.cap.2
  obtain ⟨pb,hp⟩ := canonicalBudgetPrefix callerGate parserGate sizeGate entryGate builderGate budgetGate
    texts scope member parsed sized (clockCalls parse build) form init input graphWorkerReceiver extra build rfl (by omega)
  simp only [timeout,Option.isSome_none,ite_false,built,Option.map_some] at hp
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold budgetPrefixRun at hp
  rw [callerGate,compiled.2.1] at hp
  let t := fundedBefore (clockCalls parse build) init cfg form pattern input tree n build g
  have closed := (closedBudget_path img samples pb cfg form r enc parse build sf B R d bf 23
    (callerInitial init cfg form pattern input graphWorkerReceiver)).trans hp
  have fields : Fields cfg form parse (ParserGroup.modelValue tree.expr) (s 73) t := by
    constructor <;> simp [t,fundedBefore,afterBudget,budgetBranchStore,budgetAfter,buildElapsedAfter,
      buildElapsedFrame,builderAfter,builderFrame,builtBefore,afterSize,requiredAfter,requiredFrame,beforeSize,
      sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial,clockCalls,init,
      owner,graphWorkerReceiver,matchReceiver,graphWorkerBackend]
  have held : t 28 = .nat n ∧ t 37 = BuilderEntry.encodeNfa g ∧ t 39 = .nat build := by
    simp [t,fundedBefore,afterBudget,budgetBranchStore,budgetAfter,buildElapsedAfter,
      buildElapsedFrame,builderAfter,builderFrame,builtBefore,afterSize,requiredAfter,requiredFrame,
      beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial,clockCalls,init]
  have tail := MatchSizeRefusal.timeoutSuffix reportGate (closedBase img samples pb cfg form r enc parse build)
    r enc cfg form sf B R d bf n parse build fits t (ParserGroup.modelValue tree.expr) (BuilderEntry.encodeNfa g)
    (s 73) fields held.1 held.2.1 held.2.2
  refine ⟨pb,g,built,?_⟩
  exact returns_after_path [1,2,5,12,13,15,17,18,19,21] closed tail

end RegexRel.OneReader.MatchSizeBuilderCalls
