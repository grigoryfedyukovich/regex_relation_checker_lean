import RegexRel.OneReader.RefusalFitRoot
import RegexRel.OneReader.RefusalFitReportOps
import RegexRel.OneReader.RefusalFitBuildBody
import RegexRel.OneReader.RefusalFitJournal

/-! Actual root caller packets for the refusal constructors. The return
uses the ordinary stack pop and, for construction refusals, the checked
private drop journal with the caller's publication destination. -/
namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open MatchJSON (Settings)
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

private theorem base_enter (k : Nat) (wide : 200 < k) (s : Store) (q : String) (owner : Nat)
    (backend : Val) (a : BuildRefusal.Input) :
    let args := buildBasePacket (.node q []) (.ref owner []) backend a
    let initial := ClosedStack.enter k args s
    baseEntered initial (.node q []) (.ref (owner+k) []) (ClosedStack.push k backend) a = initial := by
  dsimp only
  let args := buildBasePacket (.node q []) (.ref owner []) backend a
  let initial := ClosedStack.enter k args s
  have get (i : Nat) {v : Val} (bound : i < 12) (packet : args[i]? = some v) :
      initial (i+1) = ClosedStack.push k v :=
    ClosedStack.argument s (by omega) packet
  have write (i j : Nat) {v result : Val} (bound : i < 12) (atSlot : i+1 = j)
      (packet : args[i]? = some v) (pushed : ClosedStack.push k v = result) :
      initial.set j result = initial := by
    apply update_same
    rw [← atSlot]
    exact (get i bound packet).trans pushed
  change baseEntered initial (.node q []) (.ref (owner+k) []) (ClosedStack.push k backend) a = initial
  have h1 : initial.set 1 (.node q []) = initial := write 0 1 (by decide) rfl rfl (rfl)
  have h2 : initial.set 2 (.node "Unknown" []) = initial := write 1 2 (by decide) rfl rfl (rfl)
  have h3 : initial.set 3 (.node "None" []) = initial := write 2 3 (by decide) rfl rfl (rfl)
  have h4 : initial.set 4 (.str (BuildRefusal.idOf a.kind)) = initial := write 3 4 (by decide) rfl rfl (rfl)
  have h5 : initial.set 5 (.str (BuilderErrorMessage.message a.kind)) = initial := write 4 5 (by decide) rfl rfl (rfl)
  have h6 : initial.set 6 (.nat a.left) = initial := write 5 6 (by decide) rfl rfl (rfl)
  have h7 : initial.set 7 (BaseReport.optionValue .nat a.right) = initial := write 6 7 (by decide) rfl rfl (push_natOption k a.right)
  have h8 : initial.set 8 (BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome) = initial := write 7 8 (by decide) rfl rfl (push_refusal_outcome k a)
  have h9 : initial.set 9 (.ref (owner+k) []) = initial := write 8 9 (by decide) rfl rfl (rfl)
  have h10 : initial.set 10 (.nat a.parseElapsed) = initial := write 9 10 (by decide) rfl rfl (rfl)
  have h11 : initial.set 11 (.nat a.buildElapsed) = initial := write 10 11 (by decide) rfl rfl (rfl)
  have h12 : initial.set 12 (ClosedStack.push k backend) = initial := write 11 12 (by decide) rfl rfl (rfl)
  rw [baseEntered,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem base_call (cfg : Setup) (obs : Bool) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (alloc : AllocationFit address)
    (gates : ReportGates cfg) (r : Runtime) (enc : Value → Val) (metadataFit : ReportBackendMetadata.Fits r enc)
    (a : BuildRefusal.Input) (q : String) (owner : Nat) (tail : List Val) (backend : Val) (s : Store)
    (held : s owner = reportConfig a.config tail) (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (fit : a.parseElapsed+a.buildElapsed < 2^128) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc a.config)
    (words : ReportAssumptions.WordFit a.config) :
    (inside cfg obs (d+3) "build_refusal_report").call "base_report"
      (buildBasePacket (.node q []) (.ref owner []) backend a) s =
      some (refusalReportValue r enc (.node q []) a (.node "None" []) (enc r.selection),s) := by
  let args := buildBasePacket (.node q []) (.ref owner []) backend a
  apply child_eval cfg obs "build_refusal_report" .base (descendants_ready cfg gates.children .base)
    (by decide) (by decide) (d+2) args s rfl
  intro width wide
  let initial := ClosedStack.enter width args s
  have hcfg : initial (owner+width) = reportConfig a.config tail := by
    simp only [initial,enter_parent_slot,held,push_reportConfig _ _ _ (tailInert width)]
  have ops := base_ops cfg obs d ext alloc gates r enc metadataFit a (owner+width) tail (ClosedStack.push width backend)
    tailInert fit runtime words
  have gas : 17 ≤ cfg.fuel := by have := gates.fuel; omega
  obtain ⟨out,ran,res,preserved⟩ := base_body_exact (q := .node q []) ops initial gas (by omega)
    (by omega : width ≤ owner+width) hcfg
  rw [base_enter width wide s q owner backend a] at ran
  change (run (inside cfg obs (d+2) "base_report") BaseReport.body.code cfg.fuel 0 initial).bind
    (ClosedStack.finish width) = _
  rw [ran]
  apply finish_plain rfl preserved
  rw [res]
  exact pop_inert (refusalReport_inert r enc q a runtime width rfl (by rw [metadataFit.selection]; rfl))

private theorem unsupported_enter (k : Nat) (wide : 200 < k) (s : Store) (q label : String) (e : FrontendError)
    (owner : Nat) (backend : Val) (parse : Nat) :
    let initial := ClosedStack.enter k (unsupportedArgs q label e owner backend parse) s
    unsupportedEntered initial (.node q []) label e (owner+k) (ClosedStack.push k backend) parse = initial := by
  dsimp only
  let args := unsupportedArgs q label e owner backend parse
  let initial := ClosedStack.enter k args s
  have get (i : Nat) {v : Val} (bound : i < 6) (packet : args[i]? = some v) :
      initial (i+1) = ClosedStack.push k v :=
    ClosedStack.argument s (by omega) packet
  have write (i j : Nat) {v result : Val} (bound : i < 6) (atSlot : i+1 = j)
      (packet : args[i]? = some v) (pushed : ClosedStack.push k v = result) :
      initial.set j result = initial := by
    apply update_same
    rw [← atSlot]
    exact (get i bound packet).trans pushed
  change unsupportedEntered initial (.node q []) label e (owner+k) (ClosedStack.push k backend) parse = initial
  have h1 : initial.set 1 (.node q []) = initial := write 0 1 (by decide) rfl rfl (rfl)
  have h2 : initial.set 2 (.str label) = initial := write 1 2 (by decide) rfl rfl (rfl)
  have h3 : initial.set 3 (UnsupportedReport.failureValue e) = initial := write 2 3 (by decide) rfl rfl (push_error k e)
  have h4 : initial.set 4 (.ref (owner+k) []) = initial := write 3 4 (by decide) rfl rfl (rfl)
  have h5 : initial.set 5 (.nat parse) = initial := write 4 5 (by decide) rfl rfl (rfl)
  have h6 : initial.set 6 (ClosedStack.push k backend) = initial := write 5 6 (by decide) rfl rfl (rfl)
  rw [unsupportedEntered,h1,h2,h3,h4,h5,h6]

theorem unsupported_call (cfg : Setup) (obs : Bool) (p : Portal) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (alloc : AllocationFit address)
    (gates : ReportGates cfg) (sel : refusalGate cfg.pin cfg.img = true)
    (r : Runtime) (enc : Value → Val) (metadataFit : ReportBackendMetadata.Fits r enc)
    (c : Settings) (q label : String) (e : FrontendError) (owner : Nat) (tail : List Val) (backend : Val) (s : Store)
    (held : s owner = reportConfig c tail) (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (parse : Nat) (fit : parse < 2^128) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc c)
    (words : ReportAssumptions.WordFit c) :
    ((machineFor cfg obs).eval (d+3) p.core).call "unsupported_report"
      (unsupportedArgs q label e owner backend parse) s =
      some (UnsupportedReport.expected r enc (.node q []) label e c parse,s) := by
  let args := unsupportedArgs q label e owner backend parse
  apply root_refusal_eval cfg obs p .unsupported (refusal_ready cfg sel .unsupported) (d+2) args s rfl
  intro width wide
  let initial := ClosedStack.enter width args s
  have hcfg : initial (owner+width) = reportConfig c tail := by
    simp only [initial,enter_parent_slot,held,push_reportConfig _ _ _ (tailInert width)]
  have ops := unsupported_ops cfg obs d ext alloc gates r enc metadataFit c (owner+width) tail (ClosedStack.push width backend)
    parse tailInert fit runtime words
  have gas : 15 ≤ cfg.fuel := by have := gates.fuel; omega
  obtain ⟨out,ran,res,kept⟩ := unsupported_body_exact ops initial (.node q []) label e gas
    (by omega : 38 < width) (by omega) hcfg
  rw [unsupported_enter width wide s q label e owner backend parse] at ran
  change (run (inside cfg obs (d+2) "unsupported_report") UnsupportedReport.code cfg.fuel 0 initial).bind
    (ClosedStack.finish width) = _
  rw [ran]
  exact finish_plain rfl kept (by rw [res]; exact pop_inert (unsupportedReport_inert r enc q label e c parse width runtime))

private theorem build_enter (k : Nat) (wide : 200 < k) (s : Store) (q : String) (a : BuildRefusal.Input)
    (owner : Nat) (backend : Val) :
    let initial := ClosedStack.enter k (buildArgs q a owner backend) s
    buildEntered initial (.node q []) (.ref (owner+k) []) (ClosedStack.push k backend) a =
      initial.set privateRefusalLog (.node "Drops" []) := by
  dsimp only
  let args := buildArgs q a owner backend
  let initial := ClosedStack.enter k args s
  have get (i : Nat) {v : Val} (bound : i < 7) (packet : args[i]? = some v) :
      initial (i+1) = ClosedStack.push k v :=
    ClosedStack.argument s (by omega) packet
  have write (i j : Nat) {v result : Val} (bound : i < 7) (atSlot : i+1 = j)
      (packet : args[i]? = some v) (pushed : ClosedStack.push k v = result) :
      initial.set j result = initial := by
    apply update_same
    rw [← atSlot]
    exact (get i bound packet).trans pushed
  change buildEntered initial (.node q []) (.ref (owner+k) []) (ClosedStack.push k backend) a = _
  have kind : ClosedStack.push k (BuilderErrorMessage.tag a.kind) = BuilderErrorMessage.tag a.kind := by
    cases a.kind <;> rfl
  have sizes : ClosedStack.push k (.node "" [.nat a.left,BaseReport.optionValue .nat a.right]) =
      .node "" [.nat a.left,BaseReport.optionValue .nat a.right] := by simp [push_node,push_nat,push_natOption]
  have h1 : initial.set 1 (.node q []) = initial := write 0 1 (by decide) rfl rfl (rfl)
  have h2 : initial.set 2 (.str a.label) = initial := write 1 2 (by decide) rfl rfl (rfl)
  have h3 : initial.set 3 (BuilderErrorMessage.tag a.kind) = initial := write 2 3 (by decide) rfl rfl (kind)
  have h4 : initial.set 4 (.node "" [.nat a.left,BaseReport.optionValue .nat a.right]) = initial := write 3 4 (by decide) rfl rfl (sizes)
  have h5 : initial.set 5 (.ref (owner+k) []) = initial := write 4 5 (by decide) rfl rfl (rfl)
  have h6 : initial.set 6 (.node "" [.nat a.parseElapsed,.nat a.buildElapsed]) = initial := write 5 6 (by decide) rfl rfl (rfl)
  have h7 : initial.set 7 (ClosedStack.push k backend) = initial := write 6 7 (by decide) rfl rfl (rfl)
  rw [buildEntered,h1,h2,h3,h4,h5,h6,h7]
  rfl

theorem build_call (cfg : Setup) (obs : Bool) (p : Portal) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (alloc : AllocationFit address)
    (gates : ReportGates cfg) (sel : refusalGate cfg.pin cfg.img = true)
    (r : Runtime) (enc : Value → Val) (metadataFit : ReportBackendMetadata.Fits r enc)
    (a : BuildRefusal.Input) (q : String) (owner : Nat) (tail : List Val) (backend : Val) (s : Store)
    (held : s owner = reportConfig a.config tail) (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (fit : a.parseElapsed+a.buildElapsed < 2^128) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc a.config)
    (words : ReportAssumptions.WordFit a.config) :
    ((machineFor cfg obs).eval (d+4) p.core).call "build_refusal_report" (buildArgs q a owner backend) s =
      some (refusalReportValue r enc (.node q []) a (.node "Some" [.str a.label]) (.node "None" []),
        s.set (refusalDestination p) (BuildRefusal.expectedLog r enc)) := by
  let args := buildArgs q a owner backend
  apply root_refusal_eval cfg obs p .build (refusal_ready cfg sel .build) (d+3) args s rfl
  intro width wide
  let initial := ClosedStack.enter width args s
  have hcfg : initial (owner+width) = reportConfig a.config tail := by
    simp only [initial,enter_parent_slot,held,push_reportConfig _ _ _ (tailInert width)]
  have ops : BuildBodyOps (inside cfg obs (d+3) "build_refusal_report") r enc (.node q [])
      (owner+width) tail (ClosedStack.push width backend) a := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [inside_tags _ _ _ _ (by decide) (by decide) (by decide)]
      exact ext.messageTag _ _ (.inr rfl)
    · exact fun t => message_call cfg obs "build_refusal_report" (descendants_ready cfg gates.children .message)
        (by decide) (by decide) ext (d+2) (by have := gates.fuel; omega) t a.kind
    · exact fun t config => base_call cfg obs d ext alloc gates r enc metadataFit a q (owner+width) tail
        (ClosedStack.push width backend) t config tailInert fit runtime words
    · exact fun t => toOwned_call cfg obs (d+3) ext (.inr (.inl rfl)) t a.label
    · exact refusal_drop_call cfg obs (d+3) ext
  have widthFit : privateRefusalLog < width := by unfold privateRefusalLog; omega
  have gas : 8 ≤ cfg.fuel := by have := gates.fuel; omega
  obtain ⟨out,ran,res,log,kept⟩ := build_body_exact ops initial gas widthFit (by omega) hcfg
  rw [build_enter width wide s q a owner backend] at ran
  change run (inside cfg obs (d+3) "build_refusal_report") BuildRefusalCapture.refusalCode cfg.fuel 0
    ((ClosedStack.enter width args s).set privateRefusalLog (.node "Drops" [])) = some out at ran
  have finished : ClosedStack.pop width (out 0) =
      some (refusalReportValue r enc (.node q []) a (.node "Some" [.str a.label]) (.node "None" [])) := by
    rw [res]
    exact pop_inert (refusalReport_inert r enc q a runtime width rfl rfl)
  have finish := finish_plain (args := args) (s := s) rfl kept finished
  cases p
  · simp [observedFrame,SyncReport.instrumentFrame,SyncReport.recorded,SyncReport.publish,SyncReport.callerSlot,
      RefusalKind.nameOf,RefusalKind.codeOf,Frame.invoke,refusalDestination,
      ← show privateRefusalLog = SyncReport.localSlot from rfl,ran,finish,log]
  all_goals
    exact relation_refusal_journal.mpr ⟨out,s,ran,finish,by change _ = s.set 992 (out privateRefusalLog); rw [log]; rfl⟩

end RegexRel.OneReader.RefusalFit
