import RegexRel.OneReader.RelationOutcomeWorld

/-! Shared base_report builds a relation result from the live Query value.
The old exact body proof specialized that slot to Match. The same checked
17-block body here is proved for an arbitrary query slot, so all four
relation constructors retain their own query in the original report. -/
namespace RegexRel.OneReader.RelationBaseQuery
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
open MatchRelA4ReportLeaves (timingFields)
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
local notation "TimingsLimit" => (340282366920938463463374607431768211456 : Nat)

def code : List Code :=
  [{ body := [({ base := 15, path := [] }, Rhs.ref { base := 10, path := [] })],
     last := End.call
               { base := 14, path := [] }
               "Duration::as_millis"
               [Arg.at { base := 15, path := [] }]
               1 },
   { body := [({ base := 17, path := [] }, Rhs.ref { base := 11, path := [] })],
     last := End.call
               { base := 16, path := [] }
               "Duration::as_millis"
               [Arg.at { base := 17, path := [] }]
               2 },
   { body := [({ base := 18, path := [] },
               Rhs.use
                 (Arg.at { base := 8, path := [Step.field 5] })),
              ({ base := 19, path := [] },
               Rhs.use
                 (Arg.at { base := 8, path := [Step.field 6] }))],
     last := End.call { base := 20, path := [] } "<Timings as Default>::default" [] 3 },
   { body := [({ base := 13, path := [] },
               Rhs.make
                 "Timings"
                 [Arg.at { base := 14, path := [] },
                  Arg.at { base := 16, path := [] },
                  Arg.at { base := 18, path := [] },
                  Arg.at { base := 19, path := [] },
                  Arg.at { base := 20, path := [Step.field 4] },
                  Arg.at { base := 20, path := [Step.field 5] },
                  Arg.at { base := 20, path := [Step.field 6] }]),
              ({ base := 22, path := [] }, Rhs.ref { base := 13, path := [] })],
     last := End.call
               { base := 21, path := [] }
               "Timings::refresh_total"
               [Arg.at { base := 22, path := [] }]
               4 },
   { body := [],
     last := End.call
               { base := 25, path := [] }
               "<dyn RelationBackend as RelationBackend>::name"
               [Arg.at { base := 12, path := [] }]
               5 },
   { body := [],
     last := End.call
               { base := 24, path := [] }
               "<str as ToOwned>::to_owned"
               [Arg.at { base := 25, path := [] }]
               6 },
   { body := [],
     last := End.call
               { base := 27, path := [] }
               "<dyn RelationBackend as RelationBackend>::version"
               [Arg.at { base := 12, path := [] }]
               7 },
   { body := [],
     last := End.call
               { base := 26, path := [] }
               "<str as ToOwned>::to_owned"
               [Arg.at { base := 27, path := [] }]
               8 },
   { body := [],
     last := End.call
               { base := 29, path := [] }
               "<dyn RelationBackend as RelationBackend>::orientation"
               [Arg.at { base := 12, path := [] }]
               9 },
   { body := [],
     last := End.call
               { base := 28, path := [] }
               "<str as ToOwned>::to_owned"
               [Arg.at { base := 29, path := [] }]
               10 },
   { body := [],
     last := End.call
               { base := 30, path := [] }
               "<dyn RelationBackend as RelationBackend>::orientation_selection"
               [Arg.at { base := 12, path := [] }]
               11 },
   { body := [({ base := 23, path := [] },
               Rhs.make
                 "BackendInfo"
                 [Arg.at { base := 24, path := [] },
                  Arg.at { base := 26, path := [] },
                  Arg.at { base := 28, path := [] },
                  Arg.at { base := 30, path := [] }])],
     last := End.call
               { base := 32, path := [] }
               "<str as ToOwned>::to_owned"
               [Arg.at { base := 4, path := [] }]
               12 },
   { body := [],
     last := End.call
               { base := 33, path := [] }
               "<str as ToOwned>::to_owned"
               [Arg.at { base := 5, path := [] }]
               13 },
   { body := [({ base := 34, path := [] }, Rhs.make "None" []),
              ({ base := 35, path := [] }, Rhs.make "None" [])],
     last := End.call
               { base := 36, path := [] }
               "assumptions"
               [Arg.at { base := 9, path := [] }]
               14 },
   { body := [({ base := 31, path := [] },
               Rhs.make
                 "Diagnostic"
                 [Arg.at { base := 32, path := [] },
                  Arg.at { base := 33, path := [] },
                  Arg.at { base := 34, path := [] },
                  Arg.at { base := 35, path := [] },
                  Arg.at { base := 36, path := [] }]),
              ({ base := 38, path := [] },
               Rhs.use
                 (Arg.at { base := 8, path := [Step.field 3] })),
              ({ base := 39, path := [] },
               Rhs.use
                 (Arg.at { base := 8, path := [Step.field 4] })),
              ({ base := 40, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 9, path := [Step.deref, Step.field 1] })),
              ({ base := 41, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 9, path := [Step.deref, Step.field 2] })),
              ({ base := 42, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 9, path := [Step.deref, Step.field 0] })),
              ({ base := 43, path := [] },
               Rhs.use (Arg.at { base := 13, path := [] })),
              ({ base := 37, path := [] },
               Rhs.make
                 "Statistics"
                 [Arg.at { base := 6, path := [] },
                  Arg.at { base := 7, path := [] },
                  Arg.at { base := 38, path := [] },
                  Arg.at { base := 39, path := [] },
                  Arg.at { base := 40, path := [] },
                  Arg.at { base := 41, path := [] },
                  Arg.at { base := 42, path := [] },
                  Arg.at { base := 43, path := [] }])],
     last := End.call
               { base := 44, path := [] }
               "semantics"
               [Arg.at { base := 9, path := [] }, Arg.at { base := 12, path := [] }]
               15 },
   { body := [({ base := 0, path := [] },
               Rhs.make
                 "Report"
                 [Arg.str "1",
                  Arg.str "0.1.2",
                  Arg.at { base := 23, path := [] },
                  Arg.at { base := 1, path := [] },
                  Arg.at { base := 2, path := [] },
                  Arg.at { base := 3, path := [] },
                  Arg.at { base := 31, path := [] },
                  Arg.at { base := 37, path := [] },
                  Arg.at { base := 44, path := [] }])],
     last := End.drop { base := 8, path := [] } 16 },
   { body := [], last := End.ret }]
theorem code_exact : code = BaseReport.body.code := rfl
def inputs (query : Val) (a : BaseReport.Input Backend) (cfg : Val) : List Val :=
  query :: (BaseReport.argumentValues a cfg).drop 1

def frame (query : Val) (a : BaseReport.Input Backend) : Store :=
  ((inputs query a (.ref 45 [])).zipIdx 1).foldl (fun t (v,i) => t.set i v)
    (BaseReport.scratch.set 45 (BaseReport.configValue a.config))

private def simpleWorld : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩
private theorem configModel_fields (cfg : Settings) :
    BaseReport.configModel (.node "Config" [.node (if cfg.ascii then "Ascii" else "Unicode") [],
      .nat cfg.cap,.nat cfg.timeout,.nat cfg.repeatBound,.bool cfg.dotNewline]) = some cfg :=
  BaseReport.configModel_value cfg

private def initialTiming (a : BaseReport.Input Backend) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0 (.nat 0)

private def finalTiming (a : BaseReport.Input Backend) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0
    (.nat (modelBase a).total)

private theorem refresh_exact {image : Array String} (cap : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true) (a : BaseReport.Input Backend) (widths : BaseReport.WordInputs a) :
    BaseReport.refreshValue image (initialTiming a) =
      if (modelBase a).total < TimingsLimit then some (finalTiming a) else none := by
  have sameSum : Refresh.total a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0 =
      (modelBase a).total := rfl
  have lowering : Refresh.admitted BaseReport.refreshCapture.text = true := typed
  simp only [BaseReport.refreshValue, cap, ite_true, Refresh.runTyped_eq lowering, initialTiming]
  change (Refresh.runBody simpleWorld (Refresh.entered BaseReport.scratch (initialTiming a))).map (· 17) = _
  by_cases fits : (modelBase a).total < TimingsLimit
  · have ran := Refresh.exact simpleWorld BaseReport.scratch a.parseElapsed a.buildElapsed a.outcome.analysis
      a.outcome.extraction 0 0 (.nat 0) (by simpa only [sameSum] using fits)
    have seen := congrArg (Option.map Prod.snd) ran
    simpa [Option.map_map, Function.comp_def, initialTiming, fits, finalTiming, sameSum] using seen
  · obtain ⟨parseFit, buildFit, analysisFit, extractFit⟩ := widths
    have ran := Refresh.overflow simpleWorld BaseReport.scratch a.parseElapsed a.buildElapsed a.outcome.analysis
      a.outcome.extraction 0 0 (.nat 0) parseFit buildFit analysisFit extractFit (by decide) (by decide)
      (by simpa only [sameSum] using Nat.le_of_not_gt fits)
    simp [ran, fits, initialTiming]

private theorem default_value {image : Array String} (ok : ReportHelpers.defaultBody.check image = true)
    (r : Runtime) :
    ReportHelpers.defaultBody.invoke image
      (ReportHelpers.defaultWorld (MatchRelA4BaseReport.standardRuntime r)) BaseReport.scratch =
      some (Refresh.timings 0 0 0 0 0 0 (.nat 0)) := by
  rw [ReportHelpers.default_exact ok, MatchRelA4BaseReport.default_timings_exact]
  rfl

private theorem semantics_value {image : Array String}
    (ok : ReportHelpers.semanticsBody.check image = true) (r : Runtime) (cfg : Settings) :
    ReportHelpers.semanticsBody.invoke image (ReportHelpers.semanticsWorld r)
      (ReportHelpers.semanticsInput BaseReport.scratch cfg) =
      some (.node "Semantics" [.str "full_string", .str r.witnessOrder, .str "ascii_defined",
        .bool cfg.dotNewline, .bool false]) := by
  rw [ReportHelpers.semantics_exact ok, MatchRelA4BaseReport.semantics_exact]
  rfl

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) :
    s.set n v m = s m := by
  simp [Store.set, other]

private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) {result : Option (Nat × Store)}
    (moved : advance w c s = result) :
    run w g (fuel + 1) pc s =
      result.bind fun (next, t) => run w g fuel next t := by
  rw [← moved]
  simp [run, found, live, advance, Option.bind_assoc]


local macro "baseStep" : tactic => `(tactic|
  (rewrite [runStep]
   case found => rfl
   case live => decide
   case moved =>
     simp [advance,code,frame,inputs,BaseReport.argumentValues,BaseReport.world,
       BaseReport.resolveConfig,BaseReport.configModel_value,configModel_fields,BaseReport.configValue,
       BaseReport.alphabetValue,receiver,BaseReport.backendToken,BaseReport.outcomeValue,
       Refresh.timings,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
       storeReadSame,storeReadOther,End.next,dropArgs,finishDrop, *] <;> rfl
   simp only [Option.bind_none,Option.bind_some,Option.map_none,Option.map_some]))

/-- BaseReport's exact result, replacing only the explicitly supplied query
field. This is a proof of the actual interpreter, not a synthetic patch
during execution. -/
theorem exactQuery {img : Array String} (gate : BaseReport.admitted img = true)
    (r : Runtime) (enc : Value → Val) (query : Val) (a : BaseReport.Input Backend)
    (widths : BaseReport.WordInputs a) :
    (BaseReport.invoke img r enc (frame query a)).map (· 0) =
      if (modelBase a).total < TimingsLimit then
        put query (BaseReport.encodeRecord r enc a.query a.rightStates (modelBase a)) [3]
      else none := by
  obtain ⟨bodyOk,defaultOk,semOk,refreshOk,refreshTyped⟩ := BaseReport.admitted_parts gate
  have defaulted := default_value defaultOk r
  have sem := semantics_value semOk r a.config
  have refreshed := refresh_exact refreshOk refreshTyped a widths
  simp only [initialTiming,Refresh.timings] at refreshed defaulted
  have length : code.length = 17 := rfl
  simp only [BaseReport.invoke,gate,ite_true,BaseReport.body.compiled bodyOk,← code_exact,
    Option.bind_some,length]
  by_cases fits : (modelBase a).total < TimingsLimit
  · simp only [fits,ite_true]
    iterate 16 baseStep
    simp [code,run,assignAll,load,store,locate,walk,sub,put,storeReadSame,storeReadOther,
      BaseReport.encodeRecord,modelBase,MatchReport.basePhases,finalTiming,Refresh.timings,Refresh.total,MatchJSON.sum,BaseReport.optionValue,BaseReport.alphabetValue]
  · simp only [fits,ite_false,Option.bind_none,Option.map_none]
    iterate 4 baseStep

theorem input_exact (a : BaseReport.Input Backend) (query : Val) (s : Store) (ref : Val)
    (config : receiver s ref = some (none,BaseReport.configValue a.config)) :
    BaseReport.enterArgs s (inputs query a ref) = some (frame query a) := by
  simp [BaseReport.enterArgs,inputs,frame,BaseReport.argumentValues,config]
  rfl

theorem config_kept (query : Val) (a : BaseReport.Input Backend) :
    ReportAssumptionsAdapter.Kept a.config 9 (frame query a) := ⟨rfl,rfl⟩

theorem actual_base_exact {img : Array String} (gate : BaseReport.admitted img = true)
    (assumptions : ReportAssumptions.gate img = true) (metadata : ReportBackendMetadata.Gates img)
    (r : Runtime) (enc : Value → Val) (metaFits : ReportBackendMetadata.Fits r enc)
    (q : RelationOutcome.Request)
    (fit : ReportAssumptions.WordFit q.config) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc q.config)
    (widths : BaseReport.WordInputs (RelationOutcome.baseInput q)) :
    RelationOutcome.baseResult img r enc q =
      if (modelBase (RelationOutcome.baseInput q)).total < TimingsLimit then
        put (RelationOutcome.queryValue q.task)
          (BaseReport.encodeRecord r enc .«match» (RelationOutcome.sizes q.task).2
             (modelBase (RelationOutcome.baseInput q))) [3]
      else none := by
  let a := RelationOutcome.baseInput q
  let s := BaseReport.scratch.set 62 (BaseReport.configValue a.config)
  have read : receiver s (.ref 62 []) = some (none,BaseReport.configValue a.config) := by simp [s,receiver,sub,Store.set]
  change ReportBackendMetadata.baseInvokeArgs img r enc s
    (inputs (RelationOutcome.queryValue q.task) a (.ref 62 [])) = _
  rw [ReportBackendMetadata.baseInvokeArgs_same metadata metaFits]
  simp only [ReportAssumptionsAdapter.baseInvokeArgs,input_exact a _ s _ read,Option.bind_some]
  rw [ReportAssumptionsAdapter.baseInvoke_same gate assumptions fit runtime (config_kept _ a)]
  exact exactQuery gate r enc (RelationOutcome.queryValue q.task) a widths

end RegexRel.OneReader.RelationBaseQuery
