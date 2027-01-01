import RegexRel.OneReader.RankEval
import RegexRel.OneReader.ClosedCanonicalMatch

/-! Recover four exact calls of the canonical Match world. The operand
budget comes from the plan produced by the pinned source theorem. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 32000
set_option maxHeartbeats 11000000

def Ranked.ready (img : Array String) := Ranked.gate img && Budget.gate img

def matchPlan (cfg : NativeConfig) (form : ConfigForm) (budget : PublicVMPlan) : OperandPlan :=
  ⟨fun i => if i = 6 then some budget.sizeFuel else none,cfg,form⟩

theorem match_ranked (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (time : SourceMatch.Public.Time) (budget : PublicVMPlan) (gate : Ranked.ready img = true) :
    Ranked.Reference img false (matchPlan cfg form budget) (matchReference img cfg form time budget) := by
  have ok := (Bool.and_eq_true_iff.mp gate).1
  have top := (Bool.and_eq_true_iff.mp gate).2
  have leaves := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have counter := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have entry := (Bool.and_eq_true_iff.mp ok).2
  let w := matchReference img cfg form time budget
  constructor
  · intro args s
    change (installBudget w img cfg form).call "remaining_budget" args s =
      (Budget.select img cfg form false args s).bind (Budget.execute img)
    simp only [installBudget,beq_self_eq_true,↓reduceIte,Budget.select,Bool.false_eq_true]
    split
    · exact (Budget.exact_frame _ _ _ _ _ _ top).symm
    · split <;> first | rfl | grind
  · intro e args s
    rw [← ErrorLeaf.realizes leaves,← ErrorLeaf.match_call img w]
    cases e <;> rfl
  · intro args s out t ran
    change (install w img budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth
      budget.entryFuel).call "required_states" args s = some (out,t) at ran
    simp only [install,beq_self_eq_true,↓reduceIte] at ran
    split at ran
    · obtain ⟨f,sel,answer⟩ := requiredRaw_answered counter entry ran
      exact ⟨budget.sizeFuel,f,by simp [Ranked.selectSize,matchPlan,sel,Bind.bind],answer⟩
    · contradiction

def Invocation.withRoom (a : Invocation) (ranks : SizeBudgets) (w : World) :=
  {a with depth := Ranked.needed ranks (a.reached w) + 1 + a.depth}

theorem Invocation.withRoom_enough (a : Invocation) (ranks : SizeBudgets) (w : World) :
    Ranked.needed ranks ((a.withRoom ranks w).reached w) < (a.withRoom ranks w).depth := by
  change Ranked.needed ranks (a.reached w) < Ranked.needed ranks (a.reached w) + 1 + a.depth
  omega

theorem ranked_match {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (time : SourceMatch.Public.Time)
    (extra : Nat) (width : ∀ i, time.measured.parsingMs + time.measured.buildMs +
      clock time.worker i + time.measured.validationMs < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img time.worker cfg (nativeRuntime cfg) nativeOpaque time.measured.parsingMs
        time.measured.buildMs time.measured.validationMs s pattern input obs ∧
      ValueMatchDecision cfg pattern input time obs ∧
      ∀ (k d : Nat) (services : Services),
        let operands := matchPlan cfg form budget
        let base := Invocation.membership ⟨pin,img,fuel+k,services,some operands⟩ d s pattern input (form.packet cfg)
        let w := matchReference img cfg form time budget
        let a := base.withRoom operands.ranks w
        a.accept cli candidate = true ∧
        (a.remaining w → a.Agrees w MatchCheckedEntry.observe obs) := by
  obtain ⟨budget,fuel,obs,spec,ran⟩ := nativeStrictCanonicalMatch gate texts scope pattern input
    member subjectMember form s time.worker extra time.measured.parsingMs time.measured.buildMs
    time.measured.validationMs width
  have full := fullMatchGates_of_check (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  refine ⟨budget,fuel,obs,spec,publicVM_oldAnswer time scope.cap.2 width spec,?_⟩
  intro k d services
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,typed⟩,?_⟩
  intro rest
  let operands := matchPlan cfg form budget
  let base := Invocation.membership ⟨pin,img,fuel+k,services,some operands⟩ d s pattern input (form.packet cfg)
  let rootWorld := matchReference img cfg form time budget
  let call := base.withRoom operands.ranks rootWorld
  have packet := match_ranked img cfg form time budget ready
  have children := call.complete_of_remaining rootWorld (Bool.and_eq_true_iff.mp ready).1
    (plan := operands) rfl packet (base.withRoom_enough operands.ranks rootWorld) rest
  have success := ran k
  unfold runNativeStrictPlan at success
  rw [gate] at success
  exact Invocation.match_public (matchReference img cfg form time budget)
    ⟨pin,img,fuel+k,services,some operands⟩ call.depth s (form.packet cfg) pattern input
    full.caller full.promoted typed children success

end RegexRel.OneReader.ClosedRegistry
