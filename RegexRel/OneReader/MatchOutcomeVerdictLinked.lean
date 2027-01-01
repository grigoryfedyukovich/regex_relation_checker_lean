import RegexRel.OneReader.ReportVerdictFlow
import RegexRel.OneReader.MatchOutcomeLinked

/-! The existing final report model proves its verdict well-formed. The
actual comparison's report field survives the verified suffix; the
promoted No place survives every write. Hence a previously successful
actual report execution takes the checked verdict leaf on legitimate
tags, with the same report and the same direct drop journal. -/
namespace RegexRel.OneReader.MatchOutcomeVerdictLinked
open MatchRelA4BaseReport (Runtime Value)
open ReportVerdictLeaf ReportVerdictFlow ReportDropJournal
open MatchOutcomeCaller
open MatchSizeBuilderCalls ParserOuter
open RustNfaArena (Nfa NfaWF)
open MatchRelG3RawNfa (NativeConfig)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def comparison : End → Bool
  | .call _ name _ _ => name == "<Verdict as PartialEq>::eq"
  | _ => false

private theorem compare_pc {pc : Nat} {c : Code} (found : MatchOutcome.body.code[pc]? = some c)
    (hit : comparison c.last = true) : pc = 11 := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp found
  change pc < 17 at hi
  rw [← h] at hit
  have all : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 11 ∨ pc = 12 ∨ pc = 13 ∨ pc = 14 ∨ pc = 15 ∨ pc = 16 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction

theorem next_other {img r enc s e} (ok : ReportVerdictLeaf.gate img = true)
    (other : comparison e = false) :
    nextLogged (ReportVerdictLeaf.world img r enc) s e =
      nextLogged (ReportBackendMetadata.outcomeWorld img r enc) s e := by
  cases e with
  | call d name args n =>
    have h : name ≠ "<Verdict as PartialEq>::eq" := by simpa [comparison] using other
    simp only [nextLogged,End.next]
    rw [(strictExt ok).args_eval]
    simp only [ReportVerdictLeaf.world,if_neg h]
  | _ => rfl

def ValidReport (v : Val) : Prop := ∃ tag, validTag tag ∧ sub v [4] = some (.node tag [])

theorem encoded_valid (r : Runtime) (enc : Value → Val) (record : MatchReport.Record) :
    ValidReport (BaseReport.encodeRecord r enc .«match» none record) := by
  cases h : record.verdict
  all_goals simp [ValidReport,validTag,BaseReport.encodeRecord,BaseReport.verdictValue,sub,h]


theorem compare_same {img : Array String} {r : Runtime} {enc : Value → Val}
    {pc next fuel : Nat} {c : Code} {s mid u t : Store} {entries rest : Journal}
    (ok : ReportVerdictLeaf.gate img = true)
    (found : MatchOutcome.body.code[pc]? = some c) (hit : comparison c.last = true)
    (assigned : assignAll (ReportBackendMetadata.outcomeWorld img r enc) s c.body = some mid)
    (promo : mid 62 = .node "No" [])
    (moved : nextLogged (ReportBackendMetadata.outcomeWorld img r enc) mid c.last = some ((next,u),entries))
    (tail : runLogged (ReportBackendMetadata.outcomeWorld img r enc) MatchOutcome.body.code fuel next u = some (t,rest))
    (valid : ValidReport (t 0)) :
    nextLogged (ReportVerdictLeaf.world img r enc) mid c.last =
      nextLogged (ReportBackendMetadata.outcomeWorld img r enc) mid c.last := by
  have pc11 := compare_pc found hit
  subst pc
  have same : c = MatchOutcome.body.code[11] := Option.some.inj (found.symm.trans rfl)
  subst c
  have site : SafeEnd VerdictLoc 12 MatchOutcome.body.code[11].last := by
    apply SafeEnd.call
    · exact Or.inl ⟨by decide,rfl⟩
    · decide
  have hm := nextLogged_obs verdict_store site moved
  have htail := late_verdict hm.2 tail
  obtain ⟨tag,good,final⟩ := valid
  have leftRead : sub (mid 26) [4] = some (.node tag []) := (htail.trans hm.1).symm.trans final
  have refs : mid 32 = .ref 26 [4] ∧ mid 33 = .ref 62 [] := by
    change some ((s.set 32 (.ref 26 [4])).set 33 (.ref 62 [])) = some mid at assigned
    cases assigned
    simp [Store.set]
  have read : readPair mid [.ref 26 [4],.ref 62 []] = some (tag,"No") := by
    simp [readPair,receiver,leftRead,promo,sub]
  have callSame : (ReportVerdictLeaf.world img r enc).call "<Verdict as PartialEq>::eq"
      [.ref 26 [4],.ref 62 []] mid =
      (ReportBackendMetadata.outcomeWorld img r enc).call "<Verdict as PartialEq>::eq"
        [.ref 26 [4],.ref 62 []] mid := by
    change checkedCall img [.ref 26 [4],.ref 62 []] mid = _
    rw [oldCall_exact,checkedCall_eq ok read good (by decide)]
  change ((End.call ⟨31,[]⟩ "<Verdict as PartialEq>::eq" [.at ⟨32,[]⟩,.at ⟨33,[]⟩] 12).next
      (ReportVerdictLeaf.world img r enc) mid).map (·,[]) =
    ((End.call ⟨31,[]⟩ "<Verdict as PartialEq>::eq" [.at ⟨32,[]⟩,.at ⟨33,[]⟩] 12).next
      (ReportBackendMetadata.outcomeWorld img r enc) mid).map (·,[])
  simp only [End.next,Arg.eval,load,locate,List.foldlM_nil,bind,sub,Option.bind_some,
    List.mapM_cons,List.mapM_nil,refs.1,refs.2,pure,callSame]

/-- Exact preservation of each successful old report MIR execution,
including all events recorded by its report-local drop interpreter. -/
theorem run_success {img r enc fuel pc s t events} (ok : ReportVerdictLeaf.gate img = true)
    (promo : s 62 = .node "No" []) (valid : ValidReport (t 0))
    (ran : runLogged (ReportBackendMetadata.outcomeWorld img r enc)
      MatchOutcome.body.code fuel pc s = some (t,events)) :
    runLogged (ReportVerdictLeaf.world img r enc)
      MatchOutcome.body.code fuel pc s = some (t,events) := by
  induction fuel generalizing pc s events with
  | zero => contradiction
  | succ fuel ih =>
    let old := ReportBackendMetadata.outcomeWorld img r enc
    let new := ReportVerdictLeaf.world img r enc
    change (MatchOutcome.body.code[pc]?).bind (fun c => (assignAll old s c.body).bind fun mid =>
      if c.last = .ret then some (mid,[]) else
        (nextLogged old mid c.last).bind fun x =>
          (runLogged old MatchOutcome.body.code fuel x.1.1 x.1.2).bind fun y =>
            some (y.1,x.2 ++ y.2)) = some (t,events) at ran
    obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,assigned,ran⟩ := Option.bind_eq_some_iff.mp ran
    change (MatchOutcome.body.code[pc]?).bind (fun c => (assignAll new s c.body).bind fun mid =>
      if c.last = .ret then some (mid,[]) else
        (nextLogged new mid c.last).bind fun x =>
          (runLogged new MatchOutcome.body.code fuel x.1.1 x.1.2).bind fun y =>
            some (y.1,x.2 ++ y.2)) = some (t,events)
    rw [found,Option.bind_some,(strictExt ok).assigns s c.body,assigned,Option.bind_some]
    by_cases ret : c.last = .ret
    · simpa [ret] using ran
    · simp only [ret,ite_false] at ran ⊢
      obtain ⟨⟨⟨next,u⟩,entries⟩,moved,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨final,rest⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      have safe := promo_codes found
      have midPromo := (assignments_obs promo_store safe.assigns assigned).trans promo
      have afterPromo := (nextLogged_obs promo_store safe.site moved).1.trans midPromo
      have step :
          nextLogged new mid c.last = nextLogged old mid c.last := by
        cases h : comparison c.last with
        | false => exact next_other ok h
        | true => exact compare_same ok found h assigned midPromo moved tail valid
      rw [step,moved,Option.bind_some,ih afterPromo tail,Option.bind_some]

/-- A denied old report run cannot turn successful by adding the stricter
first-party verdict leaf, irrespective of tag validity or the final model. -/
theorem run_denied {img r enc fuel pc s} (ok : ReportVerdictLeaf.gate img = true)
    (denied : runLogged (ReportBackendMetadata.outcomeWorld img r enc)
      MatchOutcome.body.code fuel pc s = none) :
    runLogged (ReportVerdictLeaf.world img r enc) MatchOutcome.body.code fuel pc s = none := by
  cases ran : runLogged (ReportVerdictLeaf.world img r enc) MatchOutcome.body.code fuel pc s with
  | none => rfl
  | some out =>
    have new := run_value (ReportVerdictLeaf.world img r enc) MatchOutcome.body.code fuel pc s
    rw [ran] at new
    have old := (strictExt ok).run new.symm
    have projection := run_value (ReportBackendMetadata.outcomeWorld img r enc) MatchOutcome.body.code fuel pc s
    rw [denied,old] at projection
    contradiction

private theorem promotion_exact {img : Array String} (ok : Promotions.check img #[] .reportVerdict = true) :
    MatchOutcome.promotedVerdict img = some (.node "No" []) := by
  have ran := Promotions.checked_exact img #[] .reportVerdict BaseReport.scratch ok
  have payload := congrArg (Option.map Prod.fst) ran
  simpa [MatchOutcome.promotedVerdict,Promotions.observe,Promotions.Id.value,Option.map_map,Function.comp_def] using payload

/-- Both actual report services return exactly the same report and drop
journal under the original model's checked timing/metadata conditions.
This does not assume either actual invocation returns. -/
theorem invokeWorld_same {img r enc}
    (admitted : MatchOutcome.admitted img = true) (assumptions : ReportAssumptions.gate img = true)
    (metadata : ReportBackendMetadata.Gates img) (metaFits : ReportBackendMetadata.Fits r enc)
    (verdict : ReportVerdictLeaf.gate img = true) (q : MatchOutcome.Request)
    (fit : ReportAssumptions.WordFit q.config) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc q.config)
    (widths : BaseReport.WordInputs q.base) :
    invokeWorld img (ReportVerdictLeaf.world img r enc) q BaseReport.scratch =
      invokeWorld img (ReportBackendMetadata.outcomeWorld img r enc) q BaseReport.scratch := by
  obtain ⟨bodyOk,_,_,_,promoteOk⟩ := MatchOutcome.admitted_parts admitted
  have promo := promotion_exact promoteOk
  have projection := nested_model admitted assumptions r enc q fit runtime widths
  rw [← ReportBackendMetadata.outcomeWorld_same metadata metaFits] at projection
  simp only [invokeWorld,admitted,guard,ite_true,MatchOutcome.body.compiled bodyOk,promo,bind,pure,Option.bind_some] at projection ⊢
  let entry := MatchOutcome.entered q BaseReport.scratch (.node "No" [])
  cases ran : runLogged (ReportBackendMetadata.outcomeWorld img r enc) MatchOutcome.body.code
      MatchOutcome.body.code.length 0 entry with
  | none => rw [run_denied verdict ran]
  | some out =>
    rcases out with ⟨t,journal⟩
    have p : entry 62 = .node "No" [] := rfl
    have valid : ValidReport (t 0) := by
      change (runLogged (ReportBackendMetadata.outcomeWorld img r enc) MatchOutcome.body.code
        MatchOutcome.body.code.length 0 entry |>.bind fun a => some (a.1 0,a.2)).map Prod.fst = _ at projection
      rw [ran] at projection
      simp only [Option.bind_some,Option.map_some] at projection
      split at projection
      · exact (Option.some.inj projection) ▸ encoded_valid r enc _
      · contradiction
    have new := run_success verdict p valid ran
    rw [new]

end RegexRel.OneReader.MatchOutcomeVerdictLinked
