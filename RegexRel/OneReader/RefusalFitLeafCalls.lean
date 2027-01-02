import RegexRel.OneReader.RefusalFitCallees
import RegexRel.OneReader.RefusalFitTiming
import RegexRel.OneReader.RefusalFitUnsupportedBody

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory BuilderErrorMessage
open MatchJSON (Settings)
open private ReportHelpers.callee ReportHelpers.arg ReportHelpers.slot from RegexRel.OneReader.ReportHelpers
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem push_reportConfig (k : Nat) (cfg : Settings) (tail : List Val)
    (kept : tail.map (ClosedStack.push k) = tail) :
    ClosedStack.push k (reportConfig cfg tail) = reportConfig cfg tail := by
  simp [reportConfig,push_node,push_nat,push_bool,BaseReport.alphabetValue,kept]

theorem external_unobserved (cfg : Setup) (observed : Bool) (d : Nat) {caller n : String}
    (base : LiveRelationJournal.kind caller = none) (allow : nested.outside n = true)
    (notWorker : caller ≠ SyncWorker.workerName) (notValidator : caller ≠ SyncValidation.validatorName)
    (notReport : SyncReport.recorded caller = false)
    (ascii : caller ≠ scalarSymbol .ascii) (unicode : caller ≠ scalarSymbol .unicode) (args : List Val) (s : Store) :
    (inside cfg observed d caller).call n args s =
      (cfg.services.world (.direct caller)).call n args s := by
  rw [ordinary_external cfg observed caller allow base]
  simp [Setup.base_direct_other _ ascii unicode,Sync.directWorld,SyncWorker.instrumentWorld,SyncReport.instrumentWorld,SyncValidation.instrumentWorld,
    notWorker,notValidator,notReport]

theorem default_timing_call (cfg : Setup) (observed : Bool) (caller : String)
    (ready : BodyReady cfg ReportChild.default.nameOf ReportChild.default.codeOf ReportChild.default.arity)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    {address journal} (ext : ReportE3 cfg address journal)
    (d : Nat) (funded : 8 ≤ cfg.fuel) (s : Store) :
    (inside cfg observed (d+1) caller).call ReportChild.default.nameOf [] s = some (timingInit 0,s) := by
  apply child_eval cfg observed caller .default ready notBackend notWorker d [] s rfl
  intro k wide
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le funded
  have one (t : Store) : (inside cfg observed d ReportChild.default.nameOf).call
      "<u128 as Default>::default" [] t = some (.nat 0,t) := by
    rw [external_unobserved cfg observed d (caller := ReportChild.default.nameOf) (n := "<u128 as Default>::default")
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.zero t
  obtain ⟨out,ran,result,kept⟩ :=
    default_timing_body (ClosedStack.enter k [] s) extra (by omega : 7 < k) one
  change (run (inside cfg observed d ReportChild.default.nameOf) ReportHelpers.defaultBody.code
    cfg.fuel 0 (ClosedStack.enter k [] s)).bind (ClosedStack.finish k) = _
  rw [eq,Nat.add_comm 8,ran]
  exact finish_plain rfl kept (by rw [result]; exact pop_inert rfl)

theorem refresh_call (cfg : Setup) (observed : Bool) (caller : String)
    (ready : BodyReady cfg ReportChild.refresh.nameOf ReportChild.refresh.codeOf ReportChild.refresh.arity)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    (d : Nat) (funded : 6 ≤ cfg.fuel) (s : Store) (root a b c e f g : Nat) (prior : Val)
    (held : s root = Refresh.timings a b c e f g prior)
    (inert : ∀ k, ClosedStack.push k prior = prior) (fit : a+b+c+e+f+g < 2^128) :
    (inside cfg observed (d+1) caller).call ReportChild.refresh.nameOf [.ref root []] s =
      some (.released,s.set root (Refresh.timings a b c e f g (.nat (a+b+c+e+f+g)))) := by
  apply child_eval cfg observed caller .refresh ready notBackend notWorker d [.ref root []] s rfl
  intro k wide
  let initial := ClosedStack.enter k [.ref root []] s
  have arg : initial 1 = .ref (root+k) [] :=
    ClosedStack.argument (args := [.ref root []]) (v := .ref root []) s (by omega : 0+1 < k) rfl
  have before : initial (root+k) = Refresh.timings a b c e f g prior := by
    simp only [initial,enter_parent_slot,held]
    simp [Refresh.timings,push_node,push_nat,inert]
  have cleared : initial 0 = .released := enter_unchanged_at_zero (by omega) ..
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le funded
  obtain ⟨out,ran,returned,kept⟩ :=
    refresh_body (w := inside cfg observed d ReportChild.refresh.nameOf) a b c e f g extra
      (by omega : 16 < k) arg before (by omega) fit
  change (run (inside cfg observed d ReportChild.refresh.nameOf) Refresh.code cfg.fuel 0 initial).bind
      (ClosedStack.finish k) = _
  rw [eq,Nat.add_comm 6,ran]
  apply finish_write
  · simpa [Refresh.timings,push_node,push_nat] using kept
  · rw [returned,cleared]
    rfl

theorem message_call (cfg : Setup) (observed : Bool) (caller : String)
    (ready : BodyReady cfg ReportChild.message.nameOf ReportChild.message.codeOf ReportChild.message.arity)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    {address journal} (ext : ReportE3 cfg address journal)
    (d : Nat) (funded : 3 ≤ cfg.fuel) (s : Store) (kind : Kind) :
    (inside cfg observed (d+1) caller).call ReportChild.message.nameOf [BuilderErrorMessage.tag kind] s = some (.str (message kind),s) := by
  apply child_eval cfg observed caller .message ready notBackend notWorker d [BuilderErrorMessage.tag kind] s rfl
  intro k wide
  let initial := ClosedStack.enter k [BuilderErrorMessage.tag kind] s
  have pushed : initial 1 = ClosedStack.push k (BuilderErrorMessage.tag kind) :=
    ClosedStack.argument (args := [BuilderErrorMessage.tag kind]) (i := 0)
      (v := BuilderErrorMessage.tag kind) s (by omega : 0+1 < k) rfl
  have read : initial 1 = BuilderErrorMessage.tag kind := by cases kind <;> exact pushed
  have number : (inside cfg observed d ReportChild.message.nameOf).tagNumber
      (buildKindName kind) =
        BuildRefusal.errorNumber kind := by
    rw [inside_tags _ _ _ _ (by decide) (by decide) (by decide)]
    exact ext.messageTag "NfaBuildError::message" kind (.inl rfl)
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le funded
  obtain ⟨out,ran,result,kept⟩ := message_body_exact _ _ kind extra read number (by omega : 2 < k)
  change (run (inside cfg observed d ReportChild.message.nameOf) BuilderErrorMessage.code cfg.fuel 0 initial).bind
      (ClosedStack.finish k) = _
  rw [eq,Nat.add_comm 3,ran]
  exact finish_plain rfl kept (by rw [result]; rfl)

theorem semantics_body (w : World) (s : Store) (owner : Nat) (cfg : Settings) (tail : List Val)
    (backend : Val) (order : String) (fuel : Nat) {k : Nat}
    (outside : k ≤ owner) (wide : 4 < k)
    (configRef : s 1 = .ref owner []) (recv : s 2 = backend)
    (held : s owner = reportConfig cfg tail)
    (leaf : ∀ s', w.call "<dyn RelationBackend as RelationBackend>::witness_order" [backend] s' = some (.str order,s')) :
    ∃ out, run w ReportHelpers.semanticsBody.code (fuel+2) 0 s = some out ∧
      out 0 = reportSemantics order cfg.dotNewline ∧ privateUpdate k s out := by
  let t := (((s.set 3 (.str order)).set 4 (.bool cfg.dotNewline)).set 0 (reportSemantics order cfg.dotNewline))
  refine ⟨t,?_,rfl,private_set (private_set (private_set (private_refl _ _) (by omega) _) wide _) (by omega) _⟩
  simp [run,ReportHelpers.semanticsBody,ReportHelpers.callee,ReportHelpers.arg,ReportHelpers.slot,assignAll,Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,
    End.next,Store.set,recv,configRef,held,leaf,show owner ≠ 3 by omega,reportConfig,reportSemantics,t]

theorem semantics_call (cfg : Setup) (observed : Bool) (caller : String)
    (gate : descendantsGate cfg.pin cfg.img = true)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    (d : Nat) (funded : 2 ≤ cfg.fuel) (s : Store) (owner : Nat) (c : Settings) (tail : List Val)
    (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (backend : Val) (held : s owner = reportConfig c tail) :
    (inside cfg observed (d+2) caller).call ReportChild.semantics.nameOf [.ref owner [],backend] s =
      some (reportSemantics "shortest_codepoint_length_then_lowest_scalar_value" c.dotNewline,s) := by
  apply child_eval cfg observed caller .semantics (descendants_ready cfg gate .semantics)
    notBackend notWorker (d+1) [.ref owner [],backend] s rfl
  intro k wide
  let initial := ClosedStack.enter k [.ref owner [],backend] s
  have arg : initial 1 = .ref (owner+k) [] :=
    ClosedStack.argument (args := [.ref owner [],backend]) (v := .ref owner []) s (by omega : 0+1 < k) rfl
  have recv : initial 2 = ClosedStack.push k backend :=
    ClosedStack.argument (args := [.ref owner [],backend]) (v := backend) s (by omega : 1+1 < k) rfl
  have hcfg : initial (owner+k) = reportConfig c tail := by
    simp only [initial,enter_parent_slot,held,push_reportConfig _ _ _ (tailInert k)]
  have leaf := const_leaf_call cfg observed ReportChild.semantics.nameOf .order
    (descendants_ready cfg gate .order) (by decide) (by decide) d (by omega) (ClosedStack.push k backend)
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le funded
  obtain ⟨out,ran,result,preserved⟩ :=
    semantics_body (inside cfg observed (d+1) ReportChild.semantics.nameOf) initial (owner+k) c tail _
      "shortest_codepoint_length_then_lowest_scalar_value" extra (by omega : k ≤ owner+k) (by omega : 4 < k) arg recv hcfg leaf
  change (run _ ReportHelpers.semanticsBody.code cfg.fuel 0 initial).bind (ClosedStack.finish k) = _
  rw [eq,Nat.add_comm 2,ran]
  exact finish_plain rfl preserved (by rw [result]; exact pop_inert (by simp [reportSemantics,push_node,push_bool,push_string]))

end RegexRel.OneReader.RefusalFit
