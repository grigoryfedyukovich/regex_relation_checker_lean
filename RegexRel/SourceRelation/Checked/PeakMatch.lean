module

public import RegexRel.SourceRelation.Checked.PeakMatchWorker
public import RegexRel.SourceRelation.Checked.PeakFrontend
public import RegexRel.SourceRelation.Checked.PeakBuilder

/-! Forward Match charges the live graph together with the worker's table
and keys, followed by report construction and validation replay. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open LiveBuild (Plan)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Services Report)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa NfaWF Resources)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def matchReportBytes (bytes states : Nat) : Nat := 40 * states + 48 * bytes + 4096

theorem matchReportBytes_mono {b b' n n' : Nat} (hb : b ≤ b') (hn : n ≤ n') :
    matchReportBytes b n ≤ matchReportBytes b' n' := by
  unfold matchReportBytes
  omega

theorem matchReportBytes_width {bytes states : Nat} (b : bytes ≤ 2 * 2^20)
    (n : states ≤ 2^20) : matchReportBytes bytes states < 2^63 :=
  (matchReportBytes_mono b n).trans_lt (by decide)

private theorem reference_bind {p : Plan Cut α} {f : α → Plan Cut β} :
    (p.bind f).reference = p.reference ++ (p.result.elim [] fun a => (f a).reference) := by
  induction p with
  | done out => cases out <;> rfl
  | issue c next ih => simp [Plan.bind, Plan.reference, Plan.result, ih]

private theorem reference_mapValue (p : Plan Cut α) (f : α → β) :
    (p.mapValue f).reference = p.reference := by
  induction p with
  | done out => rfl
  | issue c next ih => simp [Plan.mapValue, Plan.reference, ih]

section ReportBounds

open RunReport (Allocation Cut Site reserve textAllocation)

private def reportOwned (owners : List Allocation) : Nat := (owners.map Allocation.bytes).sum

@[simp] private theorem reportOwned_cons (a : Allocation) (l : List Allocation) :
    reportOwned (a :: l) = a.bytes + reportOwned l := rfl

@[simp] private theorem reportOwned_nil : reportOwned [] = 0 := rfl

@[simp] private theorem reportOwned_append (l r : List Allocation) :
    reportOwned (l ++ r) = reportOwned l + reportOwned r := by simp [reportOwned]

private theorem reportOwned_sublist {a b : List Allocation} (h : a.Sublist b) :
    reportOwned a ≤ reportOwned b :=
  (h.map Allocation.bytes).sum_le_sum (fun _ _ => Nat.zero_le _)

private theorem reportOwned_filter (owners : List Allocation) (keep : Allocation → Bool) :
    reportOwned (owners.filter keep) ≤ reportOwned owners :=
  reportOwned_sublist List.filter_sublist

private theorem reportOwned_subperm {a b : List Allocation} (h : a.Subperm b) :
    reportOwned a ≤ reportOwned b := by
  obtain ⟨p,perm,sub⟩ := List.subperm_iff.mp h
  exact (reportOwned_sublist sub).trans_eq ((perm.map Allocation.bytes).sum_eq)

private def ReportCuts (bound : Nat) (p : Plan Cut α) : Prop :=
  ∀ cut ∈ p.reference, cut.liveBytes ≤ bound

private theorem report_done (bound : Nat) (a : Option α) : ReportCuts bound (.done a) := by
  simp [ReportCuts, Plan.reference]

private theorem report_bind {p : Plan Cut α} {f : α → Plan Cut β} {bound : Nat}
    (start : ReportCuts bound p) (body : ∀ a, p.result = some a → ReportCuts bound (f a)) :
    ReportCuts bound (p.bind f) := by
  intro cut mem
  rw [reference_bind] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact start cut mem
  · cases v : p.result with
    | none => simp [v] at mem
    | some a => exact body a v cut (by simpa only [v, Option.elim_some] using mem)

private theorem fold_erase_sublist (drops owners : List Allocation) :
    (drops.foldl List.erase owners).Sublist owners := by
  induction drops generalizing owners with
  | nil => exact List.Sublist.refl _
  | cons drop drops step => exact (step (owners.erase drop)).trans (List.erase_sublist ..)

private theorem report_track {p : Plan Cut α} {bound : Nat} {owners : List Allocation}
    (start : reportOwned owners ≤ bound) (raw : ReportCuts bound p) :
    ReportCuts bound (RunReport.track owners p) := by
  induction p generalizing owners with
  | done a => exact report_done bound a
  | issue request resume ih =>
    let expired := request.owners.foldl List.erase owners
    let released := RunReport.releaseCut owners expired request.phase
    let rest := released.applyOwners owners
    let tracked := {request with owners := rest}
    have restEq : rest = owners.diff (owners.diff request.owners) := by
      simp [rest, released, RunReport.releaseCut, Cut.applyOwners, Cut.allocated, Cut.site,
        expired, List.diff_eq_foldl]
    have small : reportOwned rest ≤ reportOwned request.owners := by
      apply reportOwned_subperm
      apply List.subperm_ext_iff.mpr
      intro item _
      rw [restEq, List.count_diff, List.count_diff]
      omega
    have h₁ := raw request (List.mem_cons_self)
    have fit : tracked.liveBytes ≤ bound := by
      exact (Nat.add_le_add_right small request.bytes).trans h₁
    have cont : reportOwned (tracked.applyOwners rest) ≤ bound := by
      have keep := reportOwned_sublist (fold_erase_sublist tracked.released rest)
      have extra : reportOwned tracked.allocated ≤ tracked.bytes := by
        unfold Cut.allocated
        split <;> simp [Cut.bytes]
      change reportOwned rest + tracked.bytes ≤ bound at fit
      simp only [Cut.applyOwners, reportOwned_append]
      omega
    have next := ih () cont (fun cut mem => raw cut (List.mem_cons_of_mem _ mem))
    intro cut mem
    change cut ∈ (if expired.isEmpty then
      Plan.issue tracked (fun u => RunReport.track (tracked.applyOwners rest) (resume u))
      else Plan.issue released (fun _ =>
        Plan.issue tracked (fun u => RunReport.track (tracked.applyOwners rest) (resume u)))).reference at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact fit
      · exact next cut mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact (Nat.add_zero _).symm.le.trans start
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact fit
        · exact next cut mem

private theorem report_reserve {owners requests : List Allocation}
    {next : List Allocation → Plan Cut α} {bound : Nat}
    (budget : reportOwned owners + reportOwned requests ≤ bound)
    (later : ∀ finalOwners, reportOwned finalOwners ≤ reportOwned owners + reportOwned requests →
      ReportCuts bound (next finalOwners)) :
    ReportCuts bound (reserve owners requests next) := by
  induction requests generalizing owners with
  | nil => exact later owners (by simp)
  | cons request rest ih =>
    rw [reserve]
    split
    · exact ih (by simp only [reportOwned_cons] at budget; omega)
        (fun final h => later final (by simp only [reportOwned_cons]; omega))
    · intro cut mem
      rcases List.mem_cons.mp mem with rfl | mem
      · change reportOwned owners + request.bytes ≤ bound
        simp only [reportOwned_cons] at budget
        omega
      · apply ih (owners := request :: owners) _ _ cut mem
        · simp only [reportOwned_cons] at budget ⊢
          omega
        · intro final h
          exact later final (by simp only [reportOwned_cons] at h ⊢; omega)

private theorem report_reserve_result {owners requests : List Allocation}
    {next : List Allocation → Plan Cut α} {a : α}
    (ran : (reserve owners requests next).result = some a) :
    ∃ finalOwners, reportOwned finalOwners ≤ reportOwned owners + reportOwned requests ∧
      (next finalOwners).result = some a := by
  rw [RunReport.reserve_result] at ran
  refine ⟨_, ?_, ran⟩
  rw [reportOwned_append]
  simp only [reportOwned, List.map_reverse, List.sum_reverse]
  have h := reportOwned_filter requests (·.bytes != 0)
  unfold reportOwned at h
  omega

private theorem closure_owned (nfa : Nfa) : reportOwned (RunReport.closureScratch nfa) = 17 * nfa.states.length := by
  simp [RunReport.closureScratch]
  omega

private theorem step_owned (nfa : Nfa) : reportOwned (RunReport.stepScratch nfa) = 26 * nfa.states.length := by
  simp [RunReport.stepScratch, closure_owned]
  omega

private theorem report_loop (p : IterationRoute.Program) (m : Methods) (g : Nfa)
    (slots : Nat) (bytes : ByteArray) (owners : List Allocation)
    (fuel off visits : Nat) (ids : List Nat) :
    ReportCuts (reportOwned owners + 34 * g.states.length)
      (RunReport.replayLoop p m g slots bytes owners fuel off visits ids) := by
  induction fuel generalizing off visits ids with
  | zero => exact report_done _ _
  | succ fuel ih =>
    rw [RunReport.replayLoop]
    split
    · exact report_done _ _
    · rename_i poll _
      dsimp only
      split
      · exact report_done _ _
      · split
        · exact report_done _ _
        · apply report_reserve
          · rw [step_owned]
            split <;> simp <;> omega
          · intro _ _
            split
            · exact report_done _ _
            · split
              · exact ih _ _ _
              · exact report_done _ _
              · exact report_done _ _
      · exact report_done _ _

private theorem report_replay (p : IterationRoute.Program) (m : Methods) (g : Nfa)
    (slots : Nat) (input : String) (owners : List Allocation) :
    ReportCuts (reportOwned owners + 34 * g.states.length)
      (RunReport.replay p m g slots input owners) := by
  unfold RunReport.replay
  apply report_bind
  · unfold RunReport.replayResult
    apply report_reserve
    · rw [closure_owned]
      omega
    · intro _ _
      split
      · exact report_done _ _
      · exact report_loop p m g slots input.toUTF8 owners _ _ _ _
  · intro _ _
    exact report_done _ _

private theorem utf8_list_bound (cs : List Char) : String.utf8Len cs ≤ 4 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [String.utf8Len_cons, List.length_cons, Nat.mul_succ]
    have h := Char.utf8Size_le_four c
    omega

private theorem debug_char_bound (c : Char) : (MatchRelG3Diagnostic.debugChar c).length ≤ 10 := by
  have cp : c.toNat ≤ 0x10ffff := Nat.le_of_lt_succ (RustUtf8Order.char_toNat_lt c)
  have h := RustDebugRadix.encodeHex_length_le_six cp
  unfold MatchRelG3Diagnostic.debugChar
  split <;> try decide
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem debug_chars_bound (cs : List Char) :
    (cs.flatMap MatchRelG3Diagnostic.debugChar).length ≤ 10 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have h := debug_char_bound c
    omega

private theorem debug_bytes (input : String) :
    (MatchRelG3Diagnostic.debugString input).utf8ByteSize ≤ 40 * input.utf8ByteSize + 8 := by
  unfold MatchRelG3Diagnostic.debugString
  rw [String.utf8ByteSize_ofList]
  have h := utf8_list_bound ('"' :: (input.toList.flatMap MatchRelG3Diagnostic.debugChar ++ ['"']))
  have pieces := debug_chars_bound input.toList
  have chars : input.toList.length ≤ input.utf8ByteSize := by
    rw [String.length_toList]
    exact MatchRelB2MirSafety.scalar_count_input input
  simp only [List.length_cons, List.length_append, List.length_nil] at h
  omega

private theorem decimal_width {n : Nat} (h : n < 2^64) : (MatchJSON.dec n).length ≤ 20 := by
  apply (Nat.length_toDigits_le_iff (b := 10) (by decide) (by decide)).2
  exact h.trans_le (by decide)

private theorem assumptions_bytes (c : ForwardMatch.Certificate files) (cfg : NativeConfig) :
    reportOwned (⟨.assumptionTable,24 * (ReportText.assumptions c.text cfg.settings).length⟩ ::
      ((ReportText.assumptions c.text cfg.settings).zipIdx.map fun (value,i) =>
        textAllocation (.assumption i) value)) ≤ 1536 := by
  rw [ReportText.assumptions_exact, MatchRelA4BaseReport.pinned_assumptions_exact]
  unfold MatchRelA4BaseReport.assumptionStrings MatchRelA4BaseReport.assumptionTexts
  have cap := decimal_width cfg.cap.toNat_lt
  have timeout := decimal_width cfg.deadline.toNat_lt
  have repeatLimit := decimal_width cfg.repeatLimit.toNat_lt
  change (MatchJSON.dec cfg.settings.cap).length ≤ 20 at cap
  change (MatchJSON.dec cfg.settings.timeout).length ≤ 20 at timeout
  change (MatchJSON.dec cfg.settings.repeatBound).length ≤ 20 at repeatLimit
  generalize cfg.settings.ascii = ascii
  generalize cfg.settings.dotNewline = dots
  cases ascii <;> cases dots <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, List.zipIdx_cons, List.zipIdx_nil, reportOwned_cons,
      reportOwned_nil, textAllocation, String.utf8ByteSize_ofList]
  all_goals
    have h₁ := utf8_list_bound (MatchJSON.dec cfg.settings.cap)
    have h₂ := utf8_list_bound (MatchJSON.dec cfg.settings.timeout)
    have h₃ := utf8_list_bound (MatchJSON.dec cfg.settings.repeatBound)
    simp only [String.utf8Len_append]
    have b₀ : (toString false).utf8ByteSize ≤ 5 := by decide
    have b₁ : (toString true).utf8ByteSize ≤ 5 := by decide
    norm_num [MatchJSON.lit, Char.utf8Size]
    omega


private theorem initial_report_owned (actual : ForwardMatch.Worker) (input : String)
    (witness : actual.live.report.witness = none ∨ actual.live.report.witness = some input)
    (relation : actual.live.report.relation = none ∨ actual.live.report.relation = some "in_language") :
    reportOwned (RunReport.initialOwners actual) ≤ input.utf8ByteSize + 11 := by
  unfold RunReport.initialOwners
  change reportOwned ((actual.live.report.witness.toList.map (textAllocation .backendWitness)) ++
    (actual.live.report.relation.toList.map (textAllocation .backendRelation))) ≤ _
  have fixed : "in_language".utf8ByteSize = 11 := rfl
  rcases witness with h|h <;> rcases relation with j|j <;> rw [h,j] <;>
    simp [textAllocation, fixed]

private theorem witness_report_owned (actual : ForwardMatch.Worker) (input : String)
    (witness : actual.live.report.witness = none ∨ actual.live.report.witness = some input) :
    reportOwned (RunReport.witnessAllocations actual.live.report.raw) ≤ input.utf8ByteSize + 11 := by
  unfold RunReport.witnessAllocations
  dsimp only
  by_cases use : (MatchRelA4MatchReport.capturedReport.branch actual.live.report.raw.code).useWitness = true
  · rw [ite_eq_left use]
    change reportOwned (match actual.live.report.witness with
      | none => []
      | some value => [textAllocation .witnessValue value,
          textAllocation .witnessRelation "in_language"]) ≤ _
    rcases witness with h|h <;> rw [h]
    · simp
    · rfl
  · rw [ite_eq_right use]
    simp

private theorem base_report_owned (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (b : MatchRelC3Timed.BackendResult) :
    let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward
    let args := SourceMatch.Report.baseArgs cfg time.measured graph b
    reportOwned (RunReport.baseAllocations
      {runtime with assumptions := .strings (ReportText.assumptions c.text caller.settings)}
      args.id args.message) ≤ 1792 := by
  dsimp only
  have h := assumptions_bytes c caller
  have ⟨_,id,msg,_⟩ := SourceMatch.Report.base_diagnostic cfg time.measured graph b
  unfold RunReport.baseAllocations
  simp only [reportOwned_append, reportOwned_cons, reportOwned_nil]
  rw [id, msg]
  have fixed : (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward).name.utf8ByteSize +
      (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward).version.utf8ByteSize +
      (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward).orientation.utf8ByteSize +
      (MatchReport.ident b.raw.code).utf8ByteSize + (MatchReport.message b.raw.code).utf8ByteSize ≤ 256 := by
    let code := b.raw.code
    change "in_process_automata".utf8ByteSize + "0.1.2".utf8ByteSize + "forward".utf8ByteSize +
      (MatchReport.ident code).utf8ByteSize + (MatchReport.message code).utf8ByteSize ≤ 256
    cases code <;> decide
  simp only [reportOwned_cons, textAllocation] at h
  simp only [textAllocation, Nat.add_zero]
  omega

private def DraftFits (input : String) (p : Plan Cut RunReport.Draft) : Prop :=
  ReportCuts (3 * input.utf8ByteSize + 2048) p ∧
    ∀ d, p.result = some d → reportOwned d.owners ≤ 3 * input.utf8ByteSize + 2048

private theorem draft_done (input : String) : DraftFits input (.done none) :=
  ⟨report_done _ _, by intro d h; cases h⟩

private theorem draft_reserve (input : String) (owners requests : List Allocation)
    (next : List Allocation → Plan Cut RunReport.Draft)
    (now : reportOwned owners + reportOwned requests ≤ 3 * input.utf8ByteSize + 2048)
    (later : ∀ final, reportOwned final ≤ reportOwned owners + reportOwned requests → DraftFits input (next final)) :
    DraftFits input (reserve owners requests next) := by
  refine ⟨report_reserve now (fun final fit => (later final fit).1), ?_⟩
  intro d ran
  obtain ⟨final,le,ok⟩ := report_reserve_result ran
  exact (later final le).2 d ok

private theorem draft_attach (p : PublicMatchOwnership.Program) (input : String)
    (record : MatchReport.Record) (owners : List Allocation)
    (fit : reportOwned owners + input.utf8ByteSize ≤ 3 * input.utf8ByteSize + 2048) :
    DraftFits input (RunReport.attach p input record owners) := by
  unfold RunReport.attach
  have extra : reportOwned (if record.verdict = .no then [textAllocation .diagnosticInput input] else []) ≤
      input.utf8ByteSize := by split <;> simp [textAllocation]
  apply draft_reserve input _ _ _ (by omega)
  intro final fit'
  refine ⟨report_done _ _, ?_⟩
  intro d done
  change (PublicMatchOwnership.attach p input record).map _ = some d at done
  obtain ⟨⟨r,released⟩,_,h⟩ := Option.map_eq_some_iff.mp done
  cases h
  change reportOwned final ≤ _
  omega

private theorem report_draft (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (g : Nfa) (input : String) (actual : ForwardMatch.Worker)
    (witness : actual.live.report.witness = none ∨ actual.live.report.witness = some input)
    (relation : actual.live.report.relation = none ∨ actual.live.report.relation = some "in_language") :
    DraftFits input (RunReport.draft c time caller cfg g input actual) := by
  have owner := initial_report_owned actual input witness relation
  have copy := witness_report_owned actual input witness
  have base := base_report_owned c time caller cfg g actual.live.report
  unfold RunReport.draft
  dsimp only
  apply draft_reserve input _ _ _ (by omega)
  intro own fitOwn
  split
  · exact draft_done input
  · dsimp only [RunReport.resolvedRuntime]
    split
    · apply draft_reserve input _ _ _
      · dsimp only at base
        omega
      · intro now fitNow
        split
        · exact draft_done input
        · apply draft_attach
          have rem := reportOwned_filter now (fun o => !o.isBackend)
          dsimp only at base
          omega
    · exact draft_done input

private theorem report_validation (c : ForwardMatch.Certificate files) (rs : Resources)
    (time : Public.Time) (g : Nfa) (input : String) (d : RunReport.Draft)
    (owned : reportOwned d.owners ≤ 3 * input.utf8ByteSize + 2048) :
    ReportCuts (matchReportBytes input.utf8ByteSize g.states.length) (RunReport.validationPlan c rs time g input d) := by
  unfold RunReport.validationPlan RunReport.validateWith
  dsimp only
  split
  · exact report_done _ _
  · rename_i claimed known
    split
    · exact report_done _ _
    · apply report_bind
      · intro cut mem
        exact (report_replay _ _ _ _ _ _ cut mem).trans (by unfold matchReportBytes; omega)
      · intro actual _
        unfold RunReport.finishValidation
        dsimp only
        have exactEdit := (MatchCleanup.decode_witness_exact c.base.witnessChecked).2
        have requestCost : reportOwned
            (if actual = claimed then
              if (MatchRelA4ValidateRefine.ofRecord d.record).witness.isSome then
                [textAllocation .replacementRelation c.base.witness.relation] else []
            else [⟨.mismatchText, RunReport.mismatchBytes
              (MatchRelA4ValidateRefine.recordServices MatchRelG3Diagnostic.debugString time.measured.validationMs)
              input claimed actual⟩]) ≤ 40 * input.utf8ByteSize + 256 := by
          split
          · split
            · rw [exactEdit]
              change 11 ≤ _
              omega
            · simp
          · have debug := debug_bytes input
            let template := LeafWitnessValidation.canonical.message
            have fixed : template.beforeSubject.utf8ByteSize + template.beforeClaim.utf8ByteSize +
                (toString claimed).utf8ByteSize + template.beforeObserved.utf8ByteSize +
                (toString actual).utf8ByteSize ≤ 248 := by
              cases claimed <;> cases actual <;> decide
            change template.beforeSubject.utf8ByteSize + (MatchRelG3Diagnostic.debugString input).utf8ByteSize +
              template.beforeClaim.utf8ByteSize + (toString claimed).utf8ByteSize +
              template.beforeObserved.utf8ByteSize + (toString actual).utf8ByteSize + 0 ≤ _
            omega
        apply report_reserve
        · unfold matchReportBytes
          omega
        · intro _ _
          exact report_done _ _

/-- The report and the validator use the precise worker payload that leaves
search. Every replay step charges both the previous subset and call scratch. -/
theorem match_report_cuts (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (g : Nfa) (input : String) (wf : NfaWF rs g)
    {actual : ForwardMatch.Worker} (ran : (RunWorker.plan c rs time cfg g input).result = some actual) :
    ∀ cut (_visit : cut ∈ (RunReport.plan c rs time caller cfg g input actual).reference),
      cut.liveBytes ≤ matchReportBytes input.utf8ByteSize g.states.length := by
  have ⟨witness,relation⟩ := match_worker_payload c rs time cfg g input wf ran
  have initial := initial_report_owned actual input witness relation
  have draft := report_draft c time caller cfg g input actual witness relation
  apply report_track
  · unfold matchReportBytes
    omega
  · unfold RunReport.untracked
    apply report_bind
    · intro cut mem
      exact (draft.1 cut mem).trans (by unfold matchReportBytes; omega)
    · intro d done cut mem
      rw [reference_mapValue] at mem
      exact report_validation c rs time g input d (draft.2 _ done) cut mem

end ReportBounds


open RustParserRecursive (Parsed)
open Resource (retainedAstBytes)
open Resource.FrontendLifetime.Compiler (resident)
open LiveBuild (Built)

def matchFinishedBytes (bytes states cap : Nat) : Nat :=
  astBound bytes + graphBytes states + max (matchWorkerBytes bytes states cap) (matchReportBytes bytes states)

def matchReserve (bytes states cap : Nat) : Nat :=
  max (frontendBound bytes) (max (builderBytes bytes states 0) (matchFinishedBytes bytes states cap))

theorem matchFinishedBytes_mono {b b' n n' k k' : Nat}
    (hb : b ≤ b') (hn : n ≤ n') (hk : k ≤ k') :
    matchFinishedBytes b n k ≤ matchFinishedBytes b' n' k' := by
  have graph : graphBytes n ≤ graphBytes n' := by
    simp only [graphBytes_eq]
    omega
  exact Nat.add_le_add (Nat.add_le_add (astBound_mono hb) graph)
    (max_le_max (matchWorkerBytes_mono hb hn hk) (matchReportBytes_mono hb hn))

theorem matchReserve_width {bytes states cap : Nat} (b : bytes ≤ 2 * 2^20)
    (n : states ≤ 2^20) (k : cap ≤ 2^20) : matchReserve bytes states cap < 2^60 := by
  apply max_lt (frontendBound_width b)
  apply max_lt (builderBytes_width b n (by decide))
  exact (matchFinishedBytes_mono b n k).trans_lt (by decide)

private theorem match_reserve_frontend (bytes states cap : Nat) :
    frontendBound bytes ≤ matchReserve bytes states cap := le_max_left _ _

private theorem match_reserve_builder (bytes states cap : Nat) :
    builderBytes bytes states 0 ≤ matchReserve bytes states cap :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem match_reserve_finished (bytes states cap : Nat) :
    matchFinishedBytes bytes states cap ≤ matchReserve bytes states cap :=
  (le_max_right _ _).trans (le_max_right _ _)

def matchOwnerBytes (b : Built) : Nat := retainedAstBytes b.tree.expr + resident b.graph.states

/-- Charge the arena and syntax tree retained by the caller, plus temporary
storage at the actual Match42 cut. Size and arena-open cuts still hold the
syntax tree; their byte allowance is its source-size upper bound. -/
def matchCutBytes (text : String) (cut : Match42.Cut) : Nat :=
  match cut with
  | .prepare (.parse cut) => parserMomentLive text (some cut)
  | .prepare (.tree tree) => retainedAstBytes tree.expr
  | .prepare (.size ..) | .prepare .openArena => astBound text.utf8ByteSize
  | .prepare (.build tree cut) => retainedAstBytes tree.expr + builderCutBytes ⟨Size.arena 0,0,0⟩ cut
  | .search built cut => matchOwnerBytes built + cut.liveBytes + 34 * built.graph.states.length
  | .report built _ cut => matchOwnerBytes built + cut.liveBytes
  | .notice held bytes => astBound text.utf8ByteSize + held + bytes

private theorem match_mapCuts {tag : Cut → Next} {p : Plan Cut α}
    {live : Next → Nat} {bound : Nat} (ok : ∀ cut ∈ p.reference, live (tag cut) ≤ bound) :
    ∀ cut ∈ (p.mapCuts tag).reference, live cut ≤ bound := by
  intro cut mem
  rw [Plan.reference_mapCuts] at mem
  obtain ⟨source,h,rfl⟩ := List.mem_map.mp mem
  exact ok _ h

private theorem match_build_result {rs : Resources} (s : CompilerPrefix.Script rs α) :
    (LiveBuild.plan s).result = s.all := by
  induction s with
  | done out => rfl
  | attempt cut next ih =>
    rw [LiveBuild.plan, Plan.result_walk, CompilerPrefix.Script.all]
    exact ih ()

private theorem frontPlan_reference {p : Plan LiveBuild.Event Live.Constructed} :
    (Match42.frontPlan p).reference.Sublist p.reference := by
  induction p with
  | done out => exact List.Sublist.refl _
  | issue cut next ih =>
    rw [Match42.frontPlan, Plan.reference, Plan.reference]
    apply List.Sublist.cons_cons
    cases bad : Match42.sizeFault cut with
    | some reason => exact List.nil_sublist _
    | none => exact ih ()

private theorem frontPlan_result {p : Plan LiveBuild.Event Live.Constructed}
    (admissible : ∀ cut ∈ p.reference, Match42.sizeFault cut = none) :
    (Match42.frontPlan p).result = p.result.map Match42.Front.ofValue := by
  induction p with
  | done out => rfl
  | issue cut next ih =>
    rw [Match42.frontPlan, Plan.result, admissible cut List.mem_cons_self]
    exact ih () (fun c h => admissible c (List.mem_cons_of_mem _ h))

private theorem admitted_builder {cfg : NativeConfig} {text : String} {tree : Parsed} {n : Nat}
    (parsed : Parse.run cfg text = .ok tree) (counted : Size.required tree.expr cfg.cap.toNat = .ok n)
    (small : cfg.cap.toNat ≤ 2^20) :
    ∃ f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree),
      ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f ∧
      NfaWF (ArenaPlan.reserve tree) f.graph ∧ f.graph.states.length = n ∧
      resident f.graph.states ≤ graphBytes n ∧
      (∀ cut ∈ (LiveBuild.plan (CompilerPrefix.forTree tree)).reference,
        builderCutBytes ⟨Size.arena 0,0,0⟩ cut ≤ moveBytes n) := by
  have is : ArenaPlan.space (ArenaPlan.reserve tree) tree = true := by
    have space := Size.space (tree := tree) counted small
    exact (ArenaPlan.space_iff ..).mpr ⟨rfl,⟨le_rfl,space.1.2.1,le_rfl⟩,space.2⟩
  obtain ⟨machine,within⟩ := (ArenaPlan.space_iff ..).mp is
  obtain ⟨f,collect,built,res,peak⟩ := Resource.FrontendLifetime.Compiler.planned_cuts parsed is
  obtain ⟨g,ran,wf,_,_,ev⟩ := from_expr_source_graph machine ((Parse.run_ok _ _ _).mp parsed) within
  have eq := Option.some.inj (built.symm.trans ran)
  rw [← eq] at wf ev
  have count := graphSize_eq_required machine ev counted
  refine ⟨f,collect,wf,count,res.trans (plannedBytes_le (ev.states.symm.trans count).le),?_⟩
  intro cut mem
  rw [LiveBuild.plan_reference,CompilerPrefix.for_tree_schedule tree collect] at mem
  obtain ⟨a,present,expanded⟩ := List.mem_flatMap.mp mem
  have same : a = cut.attempt := by
    obtain ⟨c,_,same⟩ := List.mem_map.mp (show cut ∈ LiveBuild.checks.map (⟨a,·⟩) from expanded)
    exact congrArg LiveBuild.BuildCut.attempt same
  have localBound : builderCutBytes ⟨Size.arena 0,0,0⟩ cut ≤ 0 + Build.peakBytes (ArenaPlan.reserve tree) tree :=
    builder_cut_planned (cut := cut) ⟨Size.arena 0,0,0⟩ (same ▸ present) peak
  rw [Nat.zero_add] at localBound
  exact localBound.trans (peakBytes_le (rs := ArenaPlan.reserve tree) (tree := tree) (ev.states.symm.trans count).le)

private theorem match_analyze_cuts (c : Live.Certificate files) (time : Public.Time)
    {cfg w : NativeConfig} (input text : String) (b : Built) {bytes n : Nat}
    (size : input.utf8ByteSize ≤ bytes) (pattern : text.utf8ByteSize ≤ bytes)
    (parsed : Parse.run cfg text = .ok b.tree)
    (cap : w.cap = cfg.cap)
    (wf : NfaWF (ArenaPlan.reserve b.tree) b.graph)
    (count : b.graph.states.length = n) (held : resident b.graph.states ≤ graphBytes n) :
    ∀ cut ∈ (Match42.analyze c time cfg w input b).reference,
      matchCutBytes text cut ≤ matchFinishedBytes bytes n cfg.cap.toNat := by
  have owners : matchOwnerBytes b ≤ astBound bytes + graphBytes n :=
    Nat.add_le_add ((retained_ast_le parsed).trans (astBound_mono pattern)) held
  intro cut mem
  rw [Match42.analyze, reference_bind] at mem
  rcases List.mem_append.mp mem with worker | report
  · refine match_mapCuts (p := Match42.search c time w input b) ?_ _ worker
    intro cut seen
    have request := match_worker_cuts c.parser.frame.base (ArenaPlan.reserve b.tree) time w b.graph input wf cut seen
    rw [count, cap] at request
    have bound := request.trans (matchWorkerBytes_mono size (Nat.le_refl n) (Nat.le_refl cfg.cap.toNat))
    have fit := bound.trans (le_max_left _ (matchReportBytes bytes n))
    change matchOwnerBytes b + cut.liveBytes + 34 * b.graph.states.length ≤ _
    unfold matchFinishedBytes
    rw [count]
    omega
  · rw [Plan.result_mapCuts] at report
    cases got : (Match42.search c time w input b).result with
    | none => simp [got] at report
    | some actual =>
      simp only [got, Option.elim_some] at report
      refine match_mapCuts (p := Match42.checkReport c time cfg w input b actual) ?_ _ report
      intro cut seen
      have request := match_report_cuts c.parser.frame.base (ArenaPlan.reserve b.tree) time cfg w b.graph input wf got cut seen
      rw [count] at request
      have bound := request.trans (matchReportBytes_mono size (Nat.le_refl n))
      have fit := bound.trans (le_max_right (matchWorkerBytes bytes n cfg.cap.toNat) _)
      change matchOwnerBytes b + cut.liveBytes ≤ _
      exact Nat.add_le_add owners fit


private theorem match_after_cuts (c : Live.Certificate files) (time : Public.Time) (cfg : NativeConfig)
    (input text : String) (b : Built) {bytes n : Nat}
    (size : input.utf8ByteSize ≤ bytes) (pattern : text.utf8ByteSize ≤ bytes)
    (parsed : Parse.run cfg text = .ok b.tree)
    (wf : NfaWF (ArenaPlan.reserve b.tree) b.graph)
    (count : b.graph.states.length = n) (held : resident b.graph.states ≤ graphBytes n) :
    ∀ cut ∈ (Match42.after c time cfg input (.ready n b)).reference,
      matchCutBytes text cut ≤ matchFinishedBytes bytes n cfg.cap.toNat := by
  rw [Match42.after, BuildGuard.Program.remaining_eq]
  cases left : Guarded.remaining cfg time.measured.buildMs with
  | none =>
    intro cut seen
    simp only [Match42.notifyBuild, Plan.reference, List.mem_singleton] at seen
    subst cut
    have cost : ((c.guards.build.report ⟨.regex,.timeout,⟨n,none⟩⟩).code.utf8ByteSize +
        "regex".utf8ByteSize) ≤ matchReportBytes bytes n := by
      rw [BuildGuard.Program.report_eq]
      change 21 ≤ _
      unfold matchReportBytes
      omega
    exact Nat.add_le_add (Nat.add_le_add (astBound_mono pattern) held) (cost.trans (le_max_right _ _))
  | some w =>
    rw [reference_mapValue]
    exact match_analyze_cuts c time input text b size pattern parsed (Guarded.remaining_some left).2.2.1
      wf count held

private theorem match_parsed (c : Live.Certificate files) {cfg : NativeConfig} {text : String} {tree : Parsed}
    (parsed : Guarded.parse cfg text = .ok tree) :
    c.guards.scan.run text = .ok () ∧ Parse.run cfg text = .ok tree := by
  have h := (c.guards.parse_eq cfg text).trans parsed
  rw [GuardProgram.parse_split] at h
  cases s : c.guards.scan.run text with
  | error cause => simp [s] at h
  | ok u => cases u; exact ⟨rfl, by simpa only [s] using h⟩

private theorem match_front_reference (c : Live.Certificate files) (cfg : NativeConfig)
    (text : String) (bytes : Nat) (width : text.utf8ByteSize < 2^64)
    (tree : Parsed) (count : Nat) (r : NestedFrames.Receipt)
    (scan : c.guards.scan.run text = .ok ())
    (entered : NestedMatch.entry c.parser.frame cfg text = some r)
    (output : r.visible.result.output = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok count) :
    (Live.referencePlan c.parser c.guards bytes cfg text width).reference =
      (SiteMatch.reference c.parser bytes cfg text width).map LiveBuild.Event.parse ++
        .tree tree :: .size cfg.cap.toNat (.ok count) :: .openArena ::
          (LiveBuild.plan (CompilerPrefix.forTree tree)).reference.map (.build tree) := by
  rw [Live.referencePlan, scan, Plan.reference_walk, entered, Live.afterParser, output]
  simp only [Plan.reference, c.guards.size.run_eq, sized, LiveBuild.sizePlan,
    reference_mapValue, Plan.reference_mapCuts]

private theorem match_front_result (c : Live.Certificate files) (cfg : NativeConfig)
    (text : String) (bytes : Nat) (width : text.utf8ByteSize < 2^64)
    (tree : Parsed) (count : Nat) (r : NestedFrames.Receipt)
    (scan : c.guards.scan.run text = .ok ())
    (entered : NestedMatch.entry c.parser.frame cfg text = some r)
    (output : r.visible.result.output = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok count)
    {f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)}
    (built : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f) :
    (Match42.frontSpec c bytes cfg text width).result = some (.ready count ⟨tree,f⟩) := by
  rw [Match42.frontSpec, frontPlan_result]
  · rw [Live.referencePlan, scan, Plan.result_walk, entered, Live.afterParser, output]
    simp only [Plan.result, c.guards.size.run_eq, sized, LiveBuild.sizePlan, Plan.result_mapValue, Plan.result_mapCuts,
      match_build_result, CompilerPrefix.for_tree_all, built, Option.map_some]
    rfl
  · intro cut mem
    rw [match_front_reference c cfg text bytes width tree count r scan entered output sized] at mem
    rcases List.mem_append.mp mem with parser | later
    · obtain ⟨prior,_,rfl⟩ := List.mem_map.mp parser
      rfl
    · simp only [List.mem_cons] at later
      rcases later with rfl | rfl | rfl | builder
      · rfl
      · rfl
      · rfl
      · obtain ⟨prior,_,rfl⟩ := List.mem_map.mp builder
        rfl

private theorem match_prepare_cuts (c : Live.Certificate files) (cfg : NativeConfig)
    (text : String) (quota : Nat) (width : text.utf8ByteSize < 2^64)
    (tree : Parsed) (count : Nat) (r : NestedFrames.Receipt) {bytes : Nat}
    (pattern : text.utf8ByteSize ≤ bytes)
    (scan : c.guards.scan.run text = .ok ())
    (entered : NestedMatch.entry c.parser.frame cfg text = some r)
    (output : r.visible.result.output = .ok tree)
    (parsed : Parse.run cfg text = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok count)
    (builder : ∀ cut ∈ (LiveBuild.plan (CompilerPrefix.forTree tree)).reference,
      builderCutBytes ⟨Size.arena 0,0,0⟩ cut ≤ moveBytes count) :
    ∀ cut ∈ ((Match42.frontSpec c quota cfg text width).mapCuts Match42.Cut.prepare).reference,
      matchCutBytes text cut ≤ matchReserve bytes count cfg.cap.toNat := by
  apply match_mapCuts
  intro cut mem
  have h := frontPlan_reference.subset mem
  rw [match_front_reference c cfg text quota width tree count r scan entered output sized] at h
  have ast : astBound text.utf8ByteSize ≤ matchReserve bytes count cfg.cap.toNat := by
    exact ((astBound_mono pattern).trans (Nat.le_add_right _ _)).trans (match_reserve_frontend ..)
  rcases List.mem_append.mp h with parser | later
  · obtain ⟨prior,found,rfl⟩ := List.mem_map.mp parser
    have cost := referenceCutBytes_le c.parser cfg text width quota prior found
    have full : parserMomentLive text (some prior) ≤ parserBound text.utf8ByteSize :=
      Nat.add_le_add_left cost _
    exact ((full.trans (parserBound_mono pattern)).trans (Nat.le_add_left _ _)).trans
      (match_reserve_frontend ..)
  · simp only [List.mem_cons] at later
    rcases later with rfl | rfl | rfl | build
    · exact (retained_ast_le parsed).trans ast
    · exact ast
    · exact ast
    · obtain ⟨prior,found,rfl⟩ := List.mem_map.mp build
      exact ((Nat.add_le_add_left (builder prior found) _).trans
        (builder_left_fit ((builder_tree_bytes parsed).trans (by simp only [builderTreesBytes_eq]; omega)))).trans
        (match_reserve_builder ..)

/-- The actual allocation journal is bounded from request bytes and the
computed G2 state count. It includes both successful completion and an
early build-time notice when the time budget has been consumed. -/
theorem match_reference (c : Live.Certificate files) (quota : Nat) (time : Public.Time)
    {cfg : NativeConfig} {text input : String} {tree : Parsed} {count : Nat}
    (scope : Scope.Canonical cfg [text,input]) (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count) :
    ∀ cut (_visit : cut ∈ Match42.reference c quota time cfg text input),
      matchCutBytes text cut ≤ matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat := by
  have width := (scope.bytes text (by simp)).trans_lt (show 2^20 < 2^64 by decide)
  have pattern := Nat.le_add_right text.utf8ByteSize input.utf8ByteSize
  have subject := Nat.le_add_left input.utf8ByteSize text.utf8ByteSize
  obtain ⟨scan,read⟩ := match_parsed c parsed
  obtain ⟨r,entered,returned⟩ := NestedMatch.entered c.parser.frame cfg text width
  have output : r.visible.result.output = .ok tree := returned.trans read
  obtain ⟨f,built,wf,n,held,build⟩ := admitted_builder read counted scope.cap.2
  intro cut mem
  rw [Match42.reference, dite_eq_left width, Match42.schedule, reference_bind, Plan.result_mapCuts,
    match_front_result c cfg text quota width tree count r scan entered output counted built] at mem
  rcases List.mem_append.mp mem with early | later
  · exact match_prepare_cuts c cfg text quota width tree count r pattern scan entered output read counted build cut early
  · exact (match_after_cuts c time cfg input text ⟨tree,f⟩ subject pattern read wf n held cut later).trans
      (match_reserve_finished ..)


/-- Paid requests and the first refused request inherit the bound for the
reference journal, for any site-specific limits or byte quota. -/
theorem match_paid_and_denied (c : Live.Certificate files) (limits : Match42.Site → Nat)
    (quota : Nat) (time : Public.Time) {cfg : NativeConfig} {text input : String} {tree : Parsed} {count : Nat}
    (scope : Scope.Canonical cfg [text,input]) (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count) :
    let ran := Match42.run c limits quota time cfg text input
    let bound := matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat
    (∀ cut ∈ ran.paid, matchCutBytes text cut ≤ bound) ∧
      (∀ cut, ran.output = .error (.denied cut) → matchCutBytes text cut ≤ bound) := by
  have width := (scope.bytes text (by simp)).trans_lt (show 2^20 < 2^64 by decide)
  let schedule := Match42.schedule c quota time cfg text input width
  let denied := Match42.denied cfg limits quota
  have fits := match_reference c quota time scope parsed counted
  rw [Match42.reference, dite_eq_left width] at fits
  change (∀ cut ∈ (Match42.run c limits quota time cfg text input).paid, _) ∧
    (∀ cut, (Match42.run c limits quota time cfg text input).output = .error (.denied cut) → _)
  rw [Match42.run_exact c limits quota time cfg text input width]
  change (∀ cut ∈ (schedule.run denied).paid, _) ∧ (∀ cut, (schedule.run denied).output = .error (.denied cut) → _)
  rcases schedule.run_result denied with ⟨paid, refused, stopped, ⟨⟨rest, ref⟩, _, _⟩⟩ | ⟨completed, _⟩
  · change schedule.reference = paid ++ refused :: rest at ref
    change ∀ cut ∈ schedule.reference, _ at fits
    rw [ref] at fits
    rw [stopped]
    constructor
    · intro cut mem
      exact fits cut (List.mem_append.mpr (.inl mem))
    · intro cut cause
      cases cause
      exact fits refused (List.mem_append.mpr (.inr List.mem_cons_self))
  · rw [completed]
    constructor
    · exact fits
    · intro cut cause
      cases h : schedule.result <;> simp [h] at cause


private theorem match_after_no_prepare (c : Live.Certificate files) (time : Public.Time)
    (cfg : NativeConfig) (input : String) (front : Match42.Front) (ev : LiveBuild.Event) :
    Match42.Cut.prepare ev ∉ (Match42.after c time cfg input front).reference := by
  cases front with
  | syntaxResult err => simp [Match42.after, Plan.reference]
  | sizeResult err => simp [Match42.after, Match42.notifyBuild, Plan.reference]
  | ready n b =>
    rw [Match42.after]
    split
    · simp [Match42.notifyBuild, Plan.reference]
    · rename_i w remaining
      rw [reference_mapValue, Match42.analyze, reference_bind, Plan.reference_mapCuts, Plan.result_mapCuts]
      intro mem
      rcases List.mem_append.mp mem with search | report
      · obtain ⟨cut,_,bad⟩ := List.mem_map.mp search
        cases bad
      · cases h : (Match42.search c time w input b).result with
        | none => simp only [h, Option.elim_none, List.not_mem_nil] at report
        | some actual =>
          simp only [h, Option.elim_some, Plan.reference_mapCuts] at report
          obtain ⟨cut,_,bad⟩ := List.mem_map.mp report
          cases bad

/-- A frontend cut in the Match42 reference comes from the certified parser,
the returned tree and size check, or the original primitive build schedule. -/
theorem match_prepare_reference (c : Live.Certificate files) (time : Public.Time)
    {cfg : NativeConfig} {text input : String} {tree : Parsed} {count quota : Nat}
    (width : text.utf8ByteSize < 2^64) (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count)
    {ev : LiveBuild.Event} (seen : Match42.Cut.prepare ev ∈ Match42.reference c quota time cfg text input) :
    ev ∈ (SiteMatch.reference c.parser quota cfg text width).map LiveBuild.Event.parse ++
      .tree tree :: .size cfg.cap.toNat (.ok count) :: .openArena ::
        (LiveBuild.plan (CompilerPrefix.forTree tree)).reference.map (.build tree) := by
  obtain ⟨scan,read⟩ := match_parsed c parsed
  obtain ⟨r,entered,returned⟩ := NestedMatch.entered c.parser.frame cfg text width
  have output : r.visible.result.output = .ok tree := returned.trans read
  rw [Match42.reference, dite_eq_left width, Match42.schedule, reference_bind,
    Plan.reference_mapCuts, Plan.result_mapCuts] at seen
  rcases List.mem_append.mp seen with prepare | after
  · obtain ⟨prior,inFront,same⟩ := List.mem_map.mp prepare
    cases same
    have mem := frontPlan_reference.subset inFront
    rw [match_front_reference c cfg text quota width tree count r scan entered output counted] at mem
    exact mem
  · cases h : (Match42.frontSpec c quota cfg text width).result with
    | none => simp [h] at after
    | some front => exact (match_after_no_prepare c time cfg input front ev (by simpa only [h, Option.elim_some] using after)).elim

end RegexRel.SourceRelation.Checked.Peak
