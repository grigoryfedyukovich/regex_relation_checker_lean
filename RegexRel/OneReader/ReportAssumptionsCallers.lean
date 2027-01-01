import RegexRel.OneReader.ReportAssumptionsSites

namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchJSON (Settings)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def plainb (local_ : Nat) (p : Loc) : Bool :=
  p.path.isEmpty && (p.base != local_) && (p.base != 45)

private theorem assignsAudit {local_} {xs : List (Loc × Rhs)} (h : xs.all (fun (x : Loc × Rhs) => plainb local_ x.1) = true) :
    ∀ pair ∈ xs, Plain local_ pair.1 := by
  intro pair mem
  have ok := List.all_eq_true.mp h pair mem
  simpa [plainb,Plain,List.isEmpty_iff, Bool.and_eq_true, and_assoc] using ok

private theorem baseAudit (i : Nat) (hi : i < 17) :
    CodeSafe 9 (BaseReport.body.code[i]'(by change i < 17; exact hi)) := by
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals first
    | (apply assignsAudit; rfl)
    | (unfold Plain; decide)
    | (exact Site.ret)
    | (apply Site.drop; unfold Plain; decide)
    | (apply Site.assumptions; unfold Plain; decide)
    | (refine Site.refresh _ 22 13 _ ?_ (by decide) rfl; unfold Plain; decide)
    | (apply Site.ordinary <;> first | (unfold Plain; decide) | decide)

private theorem unsupportedAudit (i : Nat) (hi : i < 15) :
    CodeSafe 4 (UnsupportedReport.code[i]'(by change i < 15; exact hi)) := by
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals first
    | (apply assignsAudit; rfl)
    | (unfold Plain; decide)
    | (exact Site.ret)
    | (apply Site.drop; unfold Plain; decide)
    | (apply Site.assumptions; unfold Plain; decide)
    | (refine Site.refresh _ 37 32 _ ?_ (by decide) rfl; unfold Plain; decide)
    | (apply Site.ordinary <;> first | (unfold Plain; decide) | decide)

theorem base_codes (c : Code) (m : c ∈ BaseReport.body.code) : CodeSafe 9 c := by
  obtain ⟨i,h,eq⟩ := List.getElem_of_mem m
  rw [← eq]
  exact baseAudit i (by change i < BaseReport.body.code.length; exact h)

theorem unsupported_codes (c : Code) (m : c ∈ UnsupportedReport.code) : CodeSafe 4 c := by
  obtain ⟨i,h,eq⟩ := List.getElem_of_mem m
  rw [← eq]
  exact unsupportedAudit i (by change i < UnsupportedReport.code.length; exact h)

theorem base_kept (r : Store) (a : BaseReport.Input Backend) : Kept a.config 9 (BaseReport.entered r a) := ⟨rfl,rfl⟩

theorem unsupported_kept (query : Val) (input : String) (err : MatchRelA4Unsupported.FrontendError) (cfg : Settings) (parse : Nat) :
    Kept cfg 4 (UnsupportedReport.frame query input err cfg parse) := ⟨rfl,rfl⟩

/-- Reuse the exact same pin gate, code and fuel, replacing only the
assumptions call. A checked nested call is made when bb13 reaches it. -/
def baseInvoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) : Option Store :=
  if BaseReport.admitted img then
    (compile BaseReport.body.capture.text).bind fun code =>
      run (replace img (BaseReport.world img r enc)) code code.length 0 s
  else none

theorem baseInvoke_same {img r enc cfg s} (base : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (held : Kept cfg 9 s) :
    baseInvoke img r enc s = BaseReport.invoke img r enc s := by
  obtain ⟨bodyOk,_,_,_,_⟩ := BaseReport.admitted_parts base
  simp only [baseInvoke,BaseReport.invoke,base,ite_true,BaseReport.body.compiled bodyOk,Option.bind_some]
  exact run_same (base_safe img r enc 9) (base_agreement cap fit runtime) base_codes held _ _

theorem baseInvoke_exact {img r enc} (base : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (a : BaseReport.Input Backend) (s : Store)
    (fit : ReportAssumptions.WordFit a.config) (runtime : RuntimeFits r enc a.config)
    (widths : BaseReport.WordInputs a) :
    (baseInvoke img r enc (BaseReport.entered s a)).map (fun t => (t 0,t 8)) =
      ((MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase r a).bind (BaseReport.packReport enc)).map (·,.released) := by
  rw [baseInvoke_same base cap fit runtime (base_kept s a)]
  exact BaseReport.exact base r enc a s widths

def baseInvokeArgs (img : Array String) (r : Runtime) (enc : Value → Val) (caller : Store) (args : List Val) : Option Val :=
  (BaseReport.enterArgs caller args).bind fun nested => (baseInvoke img r enc nested).map (· 0)

theorem baseInvokeArgs_same {img r enc} (base : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (a : BaseReport.Input Backend) (caller : Store) (configRef : Val)
    (fit : ReportAssumptions.WordFit a.config) (runtime : RuntimeFits r enc a.config)
    (configRead : receiver caller configRef = some (none,BaseReport.configValue a.config)) :
    baseInvokeArgs img r enc caller (BaseReport.argumentValues a configRef) =
      BaseReport.invokeArgs img r enc caller (BaseReport.argumentValues a configRef) := by
  have args : BaseReport.enterArgs caller (BaseReport.argumentValues a configRef) = some (BaseReport.entered BaseReport.scratch a) := by
    simp [BaseReport.enterArgs,BaseReport.argumentValues,BaseReport.entered,configRead]
  simp only [baseInvokeArgs,BaseReport.invokeArgs,args,Option.bind_some]
  rw [baseInvoke_same base cap fit runtime (base_kept BaseReport.scratch a)]

theorem baseInvokeArgs_exact {img r enc} (base : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (a : BaseReport.Input Backend) (caller : Store) (configRef : Val)
    (fit : ReportAssumptions.WordFit a.config) (runtime : RuntimeFits r enc a.config)
    (configRead : receiver caller configRef = some (none,BaseReport.configValue a.config)) (widths : BaseReport.WordInputs a) :
    baseInvokeArgs img r enc caller (BaseReport.argumentValues a configRef) =
      if (modelBase a).total < 340282366920938463463374607431768211456 then
        some (BaseReport.encodeRecord r enc a.query a.rightStates (modelBase a))
      else none := by
  rw [baseInvokeArgs_same base cap a caller configRef fit runtime configRead]
  exact BaseReport.invokeArgs_exact base r enc a caller configRef configRead widths

/-- Unsupported-report service substitution executes the nested assumptions
body only at bb9, and otherwise retains every original service. -/
def unsupportedInvoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) : Option Val :=
  if UnsupportedReport.check img then
    (run (replace img (UnsupportedReport.world img r enc)) UnsupportedReport.code 15 0 s).map (· 0)
  else none

theorem unsupportedInvoke_same {img r enc cfg s} (base : UnsupportedReport.check img = true)
    (cap : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (held : Kept cfg 4 s) :
    unsupportedInvoke img r enc s = UnsupportedReport.invoke img r enc s := by
  simp only [unsupportedInvoke,UnsupportedReport.invoke,base,ite_true]
  rw [run_same (unsupported_safe img r enc 4) (unsupported_agreement cap fit runtime) unsupported_codes held 15 0]

theorem unsupportedInvoke_model {img r enc cfg} (base : UnsupportedReport.check img = true)
    (cap : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (input : String) (e : MatchRelA4Unsupported.FrontendError)
    (parse : Nat) (parseFit : parse < 2^128) :
    unsupportedInvoke img r enc (UnsupportedReport.frame (.node "Match" []) input e cfg parse) =
      (MatchRelA4Unsupported.runUnsupported MatchRelA4Unsupported.pinnedUnsupported r input e cfg parse).bind
        (UnsupportedReport.packOld enc) := by
  rw [unsupportedInvoke_same base cap fit runtime (unsupported_kept _ _ _ _ _)]
  exact UnsupportedReport.model_exact img base r enc input e cfg parse parseFit

end RegexRel.OneReader.ReportAssumptionsAdapter
