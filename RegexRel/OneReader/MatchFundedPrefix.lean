import RegexRel.OneReader.MatchFrontendBudgetJoined
import RegexRel.OneReader.MatchGraphWorkerEdge

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

/-- Installing a service used at the boundary PC is allowed to change the
boundary transition, which has not yet been executed. Agreement is required
only for blocks before the final PC. This is useful for composing actual
caller paths without sequentially replacing or injecting services. -/
theorem follow_congr_before {w v : World} {code : List Code} (pcs : List Nat) (stop : Nat) (s : Store)
    (same : ∀ p ∈ pcs, ∀ c, code[p]? = some c → ∀ t, advance w c t = advance v c t) :
    follow w code (pcs ++ [stop]) s = follow v code (pcs ++ [stop]) s := by
  induction pcs generalizing s with
  | nil => simp [follow_last]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.cons_append,List.nil_append]
      rw [follow,follow]
      cases hc : code[p]? with
      | none => rfl
      | some c =>
        have step := same p (by simp) c hc s
        cases ha : advance w c s with
        | none => simp [hc,ha,← step]
        | some result =>
          obtain ⟨next,t⟩ := result
          simp [hc,ha,← step,guard,follow_last]
    | cons q rest =>
      simp only [List.cons_append]
      rw [follow,follow]
      cases hc : code[p]? with
      | none => rfl
      | some c =>
        have step := same p (by simp) c hc s
        cases ha : advance w c s with
        | none => simp [hc,ha,← step]
        | some result =>
          obtain ⟨next,t⟩ := result
          by_cases h : next = q
          · simp [hc,ha,← step,guard,h]
            exact ih t (fun r hr => same r (by simp [hr]))
          · simp [hc,ha,← step,guard,h]

def fundedBefore (e : MatchRoute.Calls) (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern input : String) (tree : Parsed) (n ms : Nat) (g : Nfa) : Store :=
  afterBudget (builderAfter (builtBefore e s cfg form pattern input graphWorkerReceiver tree n)
    (BuilderEntry.encodeNfa g)) cfg form ms

/-- These are the live fields at the actual worker boundary, computed from
the earlier caller frames (not passed to the evaluator as separate values).
The dynamic owner's live slot is not changed by the frontend. -/
theorem fundedBefore_fields {e : MatchRoute.Calls} {s : Store} {cfg : NativeConfig}
    {form : ConfigForm} {pattern input : String} {tree : Parsed} {n ms : Nat} {g : Nfa}
    {worker : NativeConfig} (funded : SourceMatch.Guarded.remaining cfg ms = some worker) :
    let t := fundedBefore e s cfg form pattern input tree n ms g
    t 49 = MatchRoute.packRemaining (some (form.packet worker)) ∧
    t 4 = graphWorkerReceiver ∧ t 71 = s 71 ∧ t 2 = .str input ∧
    t 37 = BuilderEntry.encodeNfa g ∧ t 70 = form.packet cfg ∧
    t 6 = ParserGroup.modelValue tree.expr ∧ t 22 = e.parseTime ∧ t 39 = .nat ms ∧
    t 73 = s 73 ∧ t 94 = s 94 := by
  simp [fundedBefore,afterBudget,budgetBranchStore,budgetAfter,buildElapsedAfter,buildElapsedFrame,
    funded,builderAfter,builderFrame,builtBefore,afterSize,requiredAfter,requiredFrame,beforeSize,
    sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial]

/-- The worker service may be installed before the actual caller starts.
Only bb22 invokes it; none of the earlier blocks sees a changed service. -/
theorem worker_independent_prefix (w : World) (img : Array String) (samples : Samples)
    (s : Store) :
    follow (installGraphWorker w img samples) MatchRoute.coreCode
      [0,1,2,5,12,13,15,17,18,19,21,22] s =
    follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22] s := by
  change follow _ _ ([0,1,2,5,12,13,15,17,18,19,21] ++ [22]) _ =
    follow _ _ ([0,1,2,5,12,13,15,17,18,19,21] ++ [22]) _
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> rfl

def fundedCallerWorld (e : MatchRoute.Calls) (img : Array String) (samples : Samples)
    (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat) : World :=
  installGraphWorker (installBudget (frontendWorld e img pb cfg form sf B R d bf) img cfg form) img samples

def fundedPrefixRun (img : Array String) (e : MatchRoute.Calls) (samples : Samples)
    (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat)
    (s : Store) (pattern input : String) (pcs : List Nat) : Option Store := do
  guard (MatchRoute.check img)
  let code ← compile MatchRoute.coreText
  follow (fundedCallerWorld e img samples pb cfg form sf B R d bf) code pcs
    (callerInitial s cfg form pattern input graphWorkerReceiver)

/-- A checked caller executes every prefix block from the first clock to
bb24 in a single World. The builder packet and decoded narrowed config
actually feed bb22; the old opaque worker callback is not used. The model
graph is present only on the right-hand side of the equality. -/
theorem canonicalFundedPrefix {img : Array String} {cfg worker : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (samples : Samples)
    (extra ms : Nat) (buildClock : e.buildTime = .nat ms) (width : ms < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg ms = some worker)
    (owner : s 71 = graphWorkerBackend) :
    ∃ pb, fundedPrefixRun img e samples pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1
      (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)
      s pattern input [0,1,2,5,12,13,15,17,18,19,21,22,24] =
      (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).bind (fun g =>
        (executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat worker.deadline.toNat
          input samples).map (fun out => graphWorkerAfter (fundedBefore e s cfg form pattern input tree n ms g)
            (form.packet worker) out)) := by
  obtain ⟨pb,hp⟩ := canonicalBudgetPrefix callerGate parserGate sizeGate entryGate builderGate budgetGate
    texts scope member parsed sized e form s input graphWorkerReceiver extra ms buildClock width
  refine ⟨pb,?_⟩
  let w := installBudget (frontendWorld e img pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1
    (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)) img cfg form
  let v := installGraphWorker w img samples
  let t := callerInitial s cfg form pattern input graphWorkerReceiver
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold budgetPrefixRun at hp
  rw [callerGate,compiled.2.1] at hp
  simp only [funded, Option.isSome_some, ite_true] at hp
  change follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22] t = _ at hp
  unfold fundedPrefixRun
  rw [callerGate,compiled.2.1]
  change follow v MatchRoute.coreCode ([0,1,2,5,12,13,15,17,18,19,21] ++ 22::[24]) t = _
  rw [follow_splice]
  simp only [List.cons_append,List.nil_append]
  change (follow (installGraphWorker w img samples) MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22] t).bind _ = _
  rw [worker_independent_prefix,hp]
  cases built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree with
  | none => rfl
  | some g =>
    let u := fundedBefore e s cfg form pattern input tree n ms g
    obtain ⟨answer,receiv,own,subj,raw,_⟩ := fundedBefore_fields (e:=e) (s:=s) (form:=form)
      (pattern:=pattern) (input:=input) (tree:=tree) (n:=n) (g:=g) funded
    have edge := graphWorker_edge_exact (w:=w) (img:=img) (s:=u) samples worker form input
      answer receiv (own.trans owner) subj
    change u 37 = BuilderEntry.encodeNfa g at raw
    rw [raw] at edge
    change follow v MatchRoute.coreCode [22,24] u =
      (executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat worker.deadline.toNat input samples).map _
    cases out : executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat worker.deadline.toNat input samples with
    | none =>
      have bad : advance v MatchRoute.coreCode[22] u = none := by simpa [v,out] using edge
      rw [follow]
      change (advance v MatchRoute.coreCode[22] u).bind _ = none
      rw [bad]; rfl
    | some o =>
      have good : advance v MatchRoute.coreCode[22] u = some (24,graphWorkerAfter u (form.packet worker) o) := by
        simpa [v,out] using edge
      rw [follow_step (by rfl) good [],follow_last]
      rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
