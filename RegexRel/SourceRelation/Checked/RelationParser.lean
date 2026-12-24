module

public import RegexRel.SourceMatch.Trust.LiveParser

/-! Finite slot and byte ceilings for the relation caller's single live parser. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open MatchRelB2MirEndpoint (defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed Sequence)
open RegexSourceLanguage (Policy)
open ParserClassTimeline (Cut denied)
open RecursiveCleanup (Run)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def parserSlots (text : String) (_ : ParserAllocation.Site) : Nat :=
  6 * (text.utf8ByteSize + 1) + 1

def classBytes : Nat := 2^64 - 1

private def bounded (n : Nat) (events : List RecursiveCleanup.Event) : Prop :=
  ∀ ev ∈ events, ∀ cut, ParserAllocation.cutOf ev = some cut → cut.slots ≤ n

private theorem bounded.mono (le : n ≤ m) (h : bounded n es) : bounded m es :=
  fun e mem cut eq => (h e mem cut eq).trans le

@[simp] private theorem bounded_nil (n : Nat) : bounded n [] := by simp [bounded]

@[simp] private theorem bounded_append (n : Nat) (xs ys : List RecursiveCleanup.Event) :
    bounded n (xs ++ ys) ↔ bounded n xs ∧ bounded n ys := by
  simp only [bounded,List.mem_append,or_imp,forall_and]

@[simp] private theorem bounded_one (n : Nat) (e : RecursiveCleanup.Event) :
    bounded n [e] ↔ ∀ cut, ParserAllocation.cutOf e = some cut → cut.slots ≤ n := by
  simp [bounded]

@[simp] private theorem bounded_map (n : Nat) (f : α → β) (r : Run α) :
    bounded n (r.map f).events ↔ bounded n r.events := Iff.rfl

@[simp] private theorem bounded_prepend (n : Nat) (es : List RecursiveCleanup.Event) (r : Run α) :
    bounded n (r.prepend es).events ↔ bounded n es ∧ bounded n r.events :=
  bounded_append n es r.events

private theorem release_bound (n : Nat) (p : RecursiveCleanup.Exit) (atEnd : Nat)
    (o : Option RecursiveCleanup.Owner) :
    bounded n ((RecursiveCleanup.release p atEnd o).map Prod.snd |>.getD []) := by
  cases o with
  | none => simp [RecursiveCleanup.release]
  | some owner =>
    unfold RecursiveCleanup.release
    by_cases checked : (p.slot == owner.kind.slot && p.target == atEnd) = true
    · simp [guard,checked,Bind.bind,Pure.pure,ParserAllocation.cutOf]
    · simp [guard,checked,Bind.bind]

private theorem leave_bound (n : Nat) (p : RecursiveCleanup.Cleanup) (atEnd : Nat)
    (o : Option RecursiveCleanup.Owner) :
    bounded n ((RecursiveCleanup.leave p atEnd o).getD []) := by
  unfold RecursiveCleanup.leave
  by_cases checked : (p.clear == atEnd) = true
  · cases o with
    | none => simp [guard,checked,Bind.bind,Pure.pure]
    | some owner =>
      simp only [guard,checked,ite_true,Pure.pure,Bind.bind,Option.bind_some]
      have adm := release_bound n p.live atEnd (some owner)
      cases h : RecursiveCleanup.release p.live atEnd (some owner) with
      | none => simp
      | some z =>
        obtain ⟨after,es⟩ := z
        cases after with
        | none => simpa [h,Option.bind,guard,Pure.pure] using adm
        | some after => simp [Option.bind]
  · simp [guard,checked,Bind.bind]

private theorem returning_bound (n : Nat) (text : String) (i : Nat)
    (out : ParserSites.Result α) (es : Option (List RecursiveCleanup.Event)) (h : bounded n (es.getD [])) :
    bounded n (RecursiveCleanup.returning text i out es).events := by
  cases es <;> exact h

@[simp] private theorem failed_bound (n : Nat) (p : RecursiveCleanup.Exit) (atEnd : Nat)
    (o : RecursiveCleanup.Owner) (text : String) (i : Nat) (e : ParserSites.Fault) :
    bounded n (RecursiveCleanup.failed (α := α) p atEnd o text i e).events :=
  returning_bound n text i _ _ (release_bound n p atEnd (some o))

private theorem chain_bound (n : Nat) (p : ClassCleanup.Program) (atEnd pc : Nat)
    (owners : List RecursiveCleanup.Owner) :
    bounded n ((ClassCleanup.releaseChain p atEnd pc owners).getD []) := by
  induction owners generalizing pc with
  | nil =>
    unfold ClassCleanup.releaseChain
    split <;> simp
  | cons owned rest ih =>
    unfold ClassCleanup.releaseChain
    cases h : p.exits.find? (·.block == pc) with
    | none => simp [Bind.bind]
    | some step =>
      simp only [Bind.bind,Option.bind_some]
      have first := release_bound n step step.target (some owned)
      cases released : RecursiveCleanup.release step step.target (some owned) with
      | none => simp
      | some pair =>
        obtain ⟨after,es⟩ := pair
        cases after with
        | some a => simp [guard]
        | none =>
          simp only [Option.isNone_none,guard,ite_true,Pure.pure,Option.bind_some]
          have later := ih step.target
          cases remaining : ClassCleanup.releaseChain p atEnd step.target rest with
          | none => simp
          | some more =>
            simp only [Option.bind_some,Option.getD_some,bounded_append]
            exact ⟨by simpa [released] using first,by simpa [remaining] using later⟩

@[simp] private theorem reject_bound (n : Nat) (p : ClassCleanup.Program) (text : String)
    (i count : Nat) (owned : List RecursiveCleanup.Owner) (e : ParserSites.Fault) :
    bounded n (ClassCleanup.rejectClass (α := α) p text i count owned e).events :=
  returning_bound n text i _ _ (chain_bound n p 76 _ _)

private theorem walk_bound (B : Nat) (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start fuel : Nat) (seen : Bool) (i count : Nat) :
    bounded B (ClassCleanup.walk ClassCleanup.canonical im policy s start fuel seen i count).events := by
  induction fuel generalizing seen i count with
  | zero => exact bounded_nil _
  | succ n ih =>
    rw [ClassCleanup.walk]
    dsimp only
    split
    · split
      · exact reject_bound _ _ _ _ _ _ _
      · split
        · split <;> exact bounded_nil _
        · exact bounded_nil _
      · split
        · exact reject_bound _ _ _ _ _ _ _
        · rename_i tok k read
          split
          · exact reject_bound _ _ _ _ _ _ _
          · cases tok with
            | unit a =>
              rw [ClassCleanup.commit_unit]
              rw [bounded_prepend,bounded_map]
              exact ⟨by simp [bounded,ParserAllocation.cutOf],ih true k (count+1)⟩
            | range a b =>
              rw [ClassCleanup.commit_range]
              rw [bounded_prepend,bounded_map]
              exact ⟨by simp [bounded,ParserAllocation.cutOf],ih true k (count+1)⟩
      · exact bounded_nil _
    · exact bounded_nil _

private theorem class_bound (B : Nat) (im : ClassCleanup.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    bounded B (ClassCleanup.classNode im defaultAddress policy s i).events := by
  unfold ClassCleanup.classNode ClassCleanup.ranges
  dsimp only
  rw [bounded_prepend]
  constructor
  · unfold ClassCleanup.entries
    split
    · exact bounded_nil _
    · rw [bounded_map,(ClassCleanup.decode_exact im.checked).2.1]
      exact walk_bound _ _ _ _ _ _ _ _ _
  · split
    · exact bounded_nil _
    · split
      · rw [bounded_prepend]
        refine ⟨by simp [ParserAllocation.cutOf],?_⟩
        exact returning_bound B _ _ _ _ (chain_bound B _ _ _ _)
      · exact bounded_nil _

private theorem owned_return (B : Nat) (text : String) (i : Nat) (out : ParserSites.Result α)
    (p : RecursiveCleanup.Cleanup) (atEnd : Nat) (o : Option RecursiveCleanup.Owner) :
    bounded B (RecursiveCleanup.returning text i out (RecursiveCleanup.leave p atEnd o)).events :=
  returning_bound B text i _ _ (leave_bound B p atEnd o)

private theorem repeat_bound (B : Nat) (positive : 0 < B) (p : RecursiveCleanup.Program)
    (q : Repetition.Program) (policy : Policy) (text : String) (i : Nat) (atom : Run Parsed)
    (prior : bounded B atom.events) :
    bounded B (RecursiveCleanup.repeatValue p q policy text i atom).events := by
  unfold RecursiveCleanup.repeatValue
  rw [bounded_prepend]
  refine ⟨prior,?_⟩
  split
  · exact bounded_nil _
  · split
    · exact owned_return _ _ _ _ _ _ _
    · rw [bounded_prepend]
      refine ⟨?_,owned_return _ _ _ _ _ _ _⟩
      split <;> simp [ParserAllocation.cutOf]
    · split
      · exact owned_return _ _ _ _ _ _ _
      · simp [ParserAllocation.cutOf,Nat.succ_le_of_lt positive]

private theorem cat_end_bound (B : Nat) (p : RecursiveCleanup.Program) (text : String) (i count : Nat) :
    bounded B (RecursiveCleanup.catFinish p text i count).events := by
  cases count with
  | zero => exact owned_return _ _ _ _ _ _ _
  | succ n =>
    cases n
    · rw [RecursiveCleanup.catFinish,bounded_prepend]
      exact ⟨by simp [ParserAllocation.cutOf],owned_return _ _ _ _ _ _ _⟩
    · rw [RecursiveCleanup.catFinish,bounded_prepend]
      exact ⟨by simp [ParserAllocation.cutOf],owned_return _ _ _ _ _ _ _⟩

private theorem alt_end_bound (B : Nat) (p : RecursiveCleanup.Program) (text : String) (i count : Nat) :
    bounded B (RecursiveCleanup.altFinish p text i count).events := by
  unfold RecursiveCleanup.altFinish
  split
  · rw [bounded_prepend]
    exact ⟨by simp [ParserAllocation.cutOf],owned_return _ _ _ _ _ _ _⟩
  · split
    · rw [bounded_prepend]
      exact ⟨by simp [ParserAllocation.cutOf],owned_return _ _ _ _ _ _ _⟩
    · exact bounded_nil _

private theorem group_bound (B : Nat) (p : RecursiveCleanup.Program) (atom : Atom.Program)
    (text : String) (alt : Nat → Run Parsed) (i : Nat) (ih : ∀ j, bounded B (alt j).events) :
    bounded B (RecursiveCleanup.group p atom text alt i).events := by
  unfold RecursiveCleanup.group
  split
  · rw [bounded_prepend]
    refine ⟨ih _,?_⟩
    split
    · split <;> exact bounded_nil _
    · split
      · split
        · exact failed_bound _ _ _ _ _ _ _
        · simp [ParserAllocation.cutOf]
      · exact bounded_nil _
  · exact bounded_nil _

private theorem atom_bound (B : Nat) (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (policy : Policy) (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat)
    (ih : ∀ j, bounded B (alt j).events) :
    bounded B (ParserClassTimeline.atom p im defaultAddress policy s alt i).events := by
  have fallback : bounded B (RecursiveCleanup.leafWith p im.base.base.norm.classes.sh.esc.cls.cursor s.state
      (CharsetMatch.atom im.base.base defaultAddress policy s) alt i).events := by
    unfold RecursiveCleanup.leafWith
    dsimp only
    split
    · split
      · exact group_bound _ _ _ _ _ _ ih
      · exact bounded_nil _
    · exact bounded_nil _
  have ordinary : bounded B (ClassCleanup.atom p im.base defaultAddress policy s alt i).events := by
    unfold ClassCleanup.atom
    dsimp only
    split
    · split
      · exact class_bound _ _ _ _ _
      · exact fallback
    · exact fallback
  unfold ParserClassTimeline.atom
  dsimp only
  split
  · split
    · exact (bounded_prepend ..).mpr ⟨by simp [ParserClassTimeline.classCall,ParserAllocation.cutOf],ordinary⟩
    · exact ordinary
  · exact ordinary

private theorem layer_bound (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (policy : Policy) (s : ClassRoute.Ready) (n : Nat) :
    let layer := ParserClassTimeline.layer p im defaultAddress policy s n
    (∀ i, bounded (n+1) (layer.leaf i).events) ∧
    (∀ i count, bounded (n+count+1) (layer.cat i count).events) ∧
    (∀ i count, bounded (n+count+1) (layer.branches i count).events) ∧
    (∀ i, bounded (n+1) (layer.alt i).events) := by
  induction n with
  | zero => exact ⟨fun _ => bounded_nil _,fun _ _ => bounded_nil _,
      fun _ _ => bounded_nil _,fun _ => bounded_nil _⟩
  | succ n ih =>
    obtain ⟨leaf,cat,branches,alt⟩ := ih
    dsimp only [ParserClassTimeline.layer]
    refine ⟨fun i => atom_bound _ _ _ _ _ _ i (fun j => (alt j).mono (by omega)),?_,?_,?_⟩
    · intro i count
      unfold ParserAllocation.sequence RecursiveCleanup.sequence
      dsimp only
      split
      · exact cat_end_bound _ _ _ _ _
      · rw [bounded_prepend]
        refine ⟨repeat_bound _ (by omega) _ _ _ _ _ _ ((leaf i).mono (by omega)),?_⟩
        split
        · split
          · exact failed_bound _ _ _ _ _ _ _
          · exact bounded_nil _
        · split
          · rw [bounded_map,bounded_prepend]
            refine ⟨?_,(cat _ (count+1)).mono (by omega)⟩
            simp [ParserAllocation.cutOf,ParserAllocation.Site.block]
          · exact bounded_nil _
      · exact bounded_nil _
    · intro i count
      unfold ParserAllocation.branches RecursiveCleanup.branches
      dsimp only
      split
      · exact alt_end_bound _ _ _ _ _
      · split
        · rename_i e start blocks moved
          rw [bounded_prepend]
          refine ⟨(cat start 0).mono (by omega),?_⟩
          split
          · split
            · exact failed_bound _ _ _ _ _ _ _
            · exact bounded_nil _
          · split
            · rw [bounded_map,bounded_prepend]
              refine ⟨?_,(branches _ (count+1)).mono (by omega)⟩
              simp [ParserAllocation.cutOf,ParserAllocation.Site.block]
            · exact bounded_nil _
        · exact bounded_nil _
      · exact bounded_nil _
    · intro i
      unfold ParserAllocation.alternate RecursiveCleanup.alternate
      dsimp only
      rw [bounded_prepend]
      refine ⟨?_,?_⟩
      · split
        · simp [ParserAllocation.cutOf,ParserAllocation.Site.block]
        · exact bounded_nil _
      · split
        · exact bounded_nil _
        · rw [bounded_prepend]
          refine ⟨(cat i 0).mono (by omega),?_⟩
          split
          · split
            · exact failed_bound _ _ _ _ _ _ _
            · exact bounded_nil _
          · split
            · rw [bounded_prepend,bounded_map]
              exact ⟨by simp [ParserAllocation.cutOf],(branches _ 1).mono (by omega)⟩
            · exact bounded_nil _

private theorem consumed_bound (bytes : Nat) (final : ClassUnionStorage.Buffer)
    (frames : List ClassUnionBudget.Frame) (h : ∀ f ∈ frames, f.liveBytes ≤ bytes) :
    ClassLiveSiteCuts.limitMeter bytes final frames = ⟨frames,final,.ok ()⟩ := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
    rw [ClassLiveSiteCuts.limitMeter,ite_eq_right (Nat.not_lt.mpr (h f List.mem_cons_self)),
      ih (fun e mem => h e (List.mem_cons_of_mem _ mem))]

private theorem class_fit (limits : ParserAllocation.Site → Nat) (im : ClassAllocation.Image mir)
    (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ∀ cut ∈ ParserClassTimeline.classCuts
      (ClassPublicationTimeline.run im defaultAddress policy classBytes s i) i,
      denied limits classBytes cut = false := by
  let small := ClassLive.reference im policy s i
  let big := ClassUnionBudget.run im defaultAddress policy classBytes s i
  have smallGood : ∀ f ∈ small.meter.accepted, f.liveBytes ≤ NestedParserStorage.ceiling-1 ∧
      f.after.valid ∧ f.after.bytes < 2^63 :=
    (ClassUnionBudget.run_invariant im defaultAddress policy (NestedParserStorage.ceiling-1) s i).2.2.1
  obtain ⟨_,_,_,_,_,_,ok,_⟩ := ClassLive.reference_scan im policy s i
  change small.meter.result = .ok () at ok
  have shape : small.meter = ⟨small.meter.accepted,small.meter.retained,.ok ()⟩ := by
    cases seen : small.meter with
    | mk paid retained status =>
      rw [seen] at ok
      cases ok
      rfl
  have boundedFrames : ∀ f ∈ small.meter.accepted, f.liveBytes ≤ classBytes := by
    intro f present
    have le := (smallGood f present).1
    exact le.trans (by decide)
  have meter : big.meter = small.meter := by
    have scaled := ClassLiveSiteCuts.meter_at im policy (NestedParserStorage.ceiling-1) classBytes
      ClassUnionStorage.Buffer.empty _ small.meter.accepted small.meter.retained shape
    change big.meter = _ at scaled
    rw [scaled,consumed_bound _ _ _ boundedFrames]
    exact shape.symm
  have bigOk : big.meter.result = .ok () := by rw [meter,ok]
  have raw : small.meter.retained.capacity ≤ 2^60 := by
    have last := ClassUnionBudget.retained_last (ClassUnionBudget.step im defaultAddress policy
      (NestedParserStorage.ceiling-1)) ClassUnionStorage.Buffer.empty
      (ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members
    change small.meter.retained =
      (small.meter.accepted.getLast?.map ClassUnionBudget.Frame.after).getD ClassUnionStorage.Buffer.empty at last
    cases endFrame : small.meter.accepted.getLast? with
    | none => rw [endFrame] at last; rw [last]; decide
    | some f =>
      have mem := List.mem_of_getLast? endFrame
      have fit := (smallGood f mem).2.2
      rw [endFrame] at last
      rw [last]
      change f.after.capacity ≤ 2^60
      change 8 * f.after.capacity < 2^63 at fit
      omega
  have allUnion : ∀ e ∈ big.meter.accepted.map (ParserClassTimeline.unionCut i),
      denied limits classBytes e = false := by
    intro e seen
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp seen
    rw [meter] at mem
    exact decide_eq_false (Nat.not_lt.mpr (boundedFrames f mem))
  unfold ClassPublicationTimeline.run
  dsimp only
  rw [show ClassUnionBudget.run im defaultAddress policy classBytes s i = big from rfl]
  cases result : big.output with
  | error e =>
    have completed := ClassUnionBudget.run_success_projects im defaultAddress policy classBytes s i bigOk
    obtain ⟨r,good,_,_⟩ := completed
    change big.output = .ok r at good
    rw [result] at good
    contradiction
  | ok output =>
    cases output with
    | error e =>
      simpa [ParserClassTimeline.classCuts] using allUnion
    | ok pair =>
      obtain ⟨rows,stop⟩ := pair
      have ready := (ClassUnionBudget.run_published im defaultAddress policy classBytes s i stop rows result).1
      have length := MatchRelA3Charset.normalized_interval_count rows ready.1 ready.2
      have cover (cut : ClassPublicationTimeline.Cut)
          (mem : cut ∈ ClassPublicationTimeline.cuts policy.alphabet big.meter.retained rows) :
          cut.bytes ≤ classBytes := by
        have upper := ClassPublicationTimeline.cut_bound _ _ _ _ mem
        rw [meter] at upper
        have domain : ClassPublicationTimeline.domainSlots policy.alphabet ≤ 2 := by
          cases policy.alphabet <;> decide
        unfold classBytes
        omega
      dsimp only
      rw [ClassPublicationTimeline.admitted_iff.mpr cover]
      intro cut mem
      simp only [ParserClassTimeline.classCuts,List.mem_append] at mem
      rcases mem with fromUnion | closing
      · exact allUnion cut fromUnion
      · obtain ⟨op,present,rfl⟩ := List.mem_map.mp closing
        exact decide_eq_false (Nat.not_lt.mpr (cover op present))

private theorem reference_admitted (c : SiteMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    (SiteMatch.reference c classBytes cfg text width).find?
      (denied (parserSlots text) classBytes) = none := by
  let im := ParserClassAllocation.classImage c.parser.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  have input : s.state.input = text := by
    unfold s
    rw [ClassRoute.boot_exact]
    rfl
  have scalarBytes := MatchRelB2MirSafety.scalar_count_input text
  have head : s.state.entries.length ≤ parserSlots text .cursorCollect := by
    rw [s.entries,Parse.count,input]
    unfold parserSlots
    omega
  have eventBound : bounded (parserSlots text .cursorCollect)
      (ParserClassTimeline.grammar c.frame.base.base.recursive im defaultAddress cfg.policy s).events := by
    unfold ParserClassTimeline.grammar
    rw [input]
    exact ((layer_bound c.frame.base.base.recursive im cfg.policy s _).2.2.2 _).mono (by
      unfold parserSlots
      omega)
  apply List.find?_eq_none.mpr
  intro op mem
  apply Bool.eq_false_iff.mp
  have reach : op ∈ ParserClassTimeline.cuts im cfg s classBytes
      (ParserClassTimeline.grammar c.frame.base.base.recursive im defaultAddress cfg.policy s) := mem
  rw [ParserClassTimeline.cuts,List.mem_cons] at reach
  rcases reach with rfl | after
  · exact decide_eq_false (Nat.not_lt.mpr head)
  · obtain ⟨ev,root,cut⟩ := List.mem_flatMap.mp after
    unfold ParserClassTimeline.eventCuts at cut
    split at cut
    · exact class_fit _ im cfg.policy s _ op cut
    · obtain ⟨q,eq,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp cut)
      exact decide_eq_false (Nat.not_lt.mpr (eventBound ev root q eq))

theorem parser_returned (c : SiteMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    ∃ out, (Live.enter c (parserSlots text) classBytes cfg text).journal =
      ⟨SiteMatch.reference c classBytes cfg text width,.ok (some out)⟩ ∧
      out.visible.result.output = Parse.run cfg text := by
  have admitted := reference_admitted c cfg text width
  have erasure := Live.enter_exact c (parserSlots text) classBytes cfg text width
  rw [JournalMatch.observed,ClassLiveReceipt.follow_admission _ _ admitted] at erasure
  obtain ⟨out,parsed,exactOutput⟩ := NestedMatch.entered c.frame cfg text width
  rw [parsed] at erasure
  refine ⟨out,Journal.Receipt.accepted _ _ _ ?_,exactOutput⟩
  simpa [Live.Step.erase,ClassLiveReceipt.Receipt.pure,ClassLiveReceipt.Receipt.prepend] using erasure

end RegexRel.SourceRelation.Checked.Relation42
