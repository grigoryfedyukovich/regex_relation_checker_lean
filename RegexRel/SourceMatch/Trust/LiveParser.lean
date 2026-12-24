module
public import RegexRel.SourceMatch.Trust.LiveCatFlow
public import RegexRel.SourceMatch.Trust.LiveAltFlow
public import RegexRel.SourceMatch.Trust.JournalMatch

/-! One traversal carries the actual atom, vector and quantifier returns
from the input cursor to the Match caller. The comparison traversal and
all timeline functions occur only in the specification and proofs. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open SiteMatch (Certificate reference)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (Result)
open ParserClassTimeline (Cut denied)
open ParserAllocation (Site)
open FrameMatch (image)
variable {mir : String} {files : PublicPin.Files}

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

structure Layer where
  leaf : Leaf
  cat : Cat
  branches : More
  alt : Leaf

def layer (c : ScopedFrames.Context mir) : Nat → Layer
  | 0 =>
    let base := NestedFrames.initial c.s
    ⟨fun _ i => .pure (base.leaf i), fun _ call i parts => .pure (base.cat call i parts),
      fun _ call i x parts => .pure (base.branches call i x parts), fun _ i => .pure (base.alt i)⟩
  | n+1 =>
    let prev := layer c n
    ⟨atom c prev.alt,cat c prev.leaf prev.cat,branches c prev.cat prev.branches,
      alternate c prev.cat prev.branches⟩

theorem layer_exact (c : ScopedFrames.Context mir) (n : Nat) :
    LeafOK c n (layer c n).leaf ∧ CatOK c n (layer c n).cat ∧
    MoreOK c n (layer c n).branches ∧ AltOK c n (layer c n).alt := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨leaf,seq,more,alt⟩ := ih
    exact ⟨atom_exact c n _ alt,cat_exact c n _ _ leaf seq,branches_exact c n _ _ seq more,
      alternate_exact c n _ _ seq more⟩

theorem layer_flow (c : ScopedFrames.Context mir) (n : Nat) :
    LeafFlow (layer c n).leaf ∧ CatFlow (layer c n).cat ∧
    MoreFlow (layer c n).branches ∧ LeafFlow (layer c n).alt := by
  induction n with
  | zero =>
    have failed (i : Nat) : Flow i (Step.pure ((NestedFrames.initial c.s).leaf i)) := by
      apply Flow.pure
      intro t log got
      change (some (.error _,_) : NestedFrames.Attempt) = some (.ok t,log) at got
      cases got
    exact ⟨fun _ i => failed i, fun _ _ i _ => failed i,fun _ _ i _ _ => failed i,fun _ i => failed i⟩
  | succ n ih =>
    obtain ⟨leaf,seq,more,alt⟩ := ih
    exact ⟨atom_flow c n _ alt (layer_exact c (n+1)).1,
      cat_flow c n _ _ (layer_exact c n).1 leaf seq,branches_flow c _ _ seq more,
      alternate_flow c _ _ seq more⟩

def grammar (c : ScopedFrames.Context mir) : Step NestedFrames.Attempt :=
  (layer c (RecursiveFrames.fuel c.s.state.input)).alt [] c.s.state.pos

theorem grammar_exact (c : ScopedFrames.Context mir) (start : c.s.state.pos = 0) :
    (grammar c).erase = ScopedFrames.grammar ScopedFrames.empty c := by
  have cls : NestedFrames.BracketSpec c.im.base c.p
      (NestedFuel.bracket c.program c.image c.im.base c.p) := by
    rw [NestedFuel.bracket_exact]
    exact ClassFrames.erase_run c.program c.decoded c.im.base
      MatchRelB2MirEndpoint.defaultAddress c.p
  rw [ScopedFrames.grammar_exact _ c start,
    NestedFuel.grammar_exact _ c.decoded _ _ c.same _ _ cls _ start]
  exact (layer_exact c (RecursiveFrames.fuel c.s.state.input)).2.2.2 [] c.s.state.pos

def enter (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) : Step (Option NestedFrames.Receipt) :=
  if width : text.utf8ByteSize < 2^64 then
    Step.issue (denied limits bytes) [] (.parser ⟨.cursorCollect,text.length⟩) fun _ =>
      let s := ClassRoute.boot (image c.frame).base.charset.norm.classes.sh.esc.cls text width
      (grammar (ScopedMatch.context c limits bytes cfg s)).bind fun out =>
        .pure (ScopedMatch.finish c s out)
  else .pure none

theorem enter_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    (enter c limits bytes cfg text).erase = (JournalMatch.enter c limits bytes cfg text width).erase := by
  let s := ClassRoute.boot (image c.frame).base.charset.norm.classes.sh.esc.cls text width
  let ctx := ScopedMatch.context c limits bytes cfg s
  have start : ctx.s.state.pos = 0 := by
    change s.state.pos = 0
    unfold s
    rw [ClassRoute.boot_exact]
    rfl
  rw [JournalMatch.enter_exact,ScopedMatch.enter,enter,dite_eq_left width,Step.erase_issue]
  have agreement := grammar_exact ctx start
  unfold ctx s at agreement
  simp only [Step.erase_bind,Step.erase_pure,agreement]

def classReads (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) : List Nat := (enter c limits bytes cfg text).reads

private theorem finish_reads (r : Step α) (f : α → β) :
    (r.bind fun x => .pure (f x)).reads = r.reads := by
  unfold Step.bind
  split
  · rfl
  · exact List.append_nil _

theorem class_order (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) : (classReads c limits bytes cfg text).Pairwise (· < ·) := by
  unfold classReads enter
  split
  · rename_i width
    let s := ClassRoute.boot (image c.frame).base.charset.norm.classes.sh.esc.cls text width
    let ctx := ScopedMatch.context c limits bytes cfg s
    unfold Step.issue
    split
    · exact .nil
    · change ((grammar ctx).bind fun out => Step.pure (ScopedMatch.finish c s out)).reads.Pairwise _
      rw [finish_reads]
      exact ((layer_flow ctx (RecursiveFrames.fuel ctx.s.state.input)).2.2.2 [] ctx.s.state.pos).order
  · exact .nil

theorem class_once (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) : (classReads c limits bytes cfg text).Nodup :=
  (class_order c limits bytes cfg text).imp (fun lt => Nat.ne_of_lt lt)

/-- Erasing the extra parent calls reconstructs the journal used by the
preflight. Its class requests have just the enclosing member frame. -/
def legacyParents : Cut → Stack
  | .parser _ => []
  | .union i .. | .close i _ | .unusableOperand i => [.member i]

def legacy (r : ClassLiveReceipt.Receipt α) : Journal.Receipt α :=
  ⟨r.admitted,r.output.mapError fun cut => ⟨cut,Journal.context cut :: legacyParents cut⟩⟩

private theorem legacy_prepend (r : Journal.Receipt α) (paid : List Cut)
    (h : legacy r.erase = r) : legacy (r.prepend paid).erase = r.prepend paid := by
  have prefixed := congrArg (Journal.Receipt.prepend paid) h
  exact prefixed

private theorem legacy_walk (fails : Cut → Bool) (parents : Stack) (ops : List Cut)
    (k : Unit → Journal.Receipt α) (last : legacy (k ()).erase = k ())
    (good : ∀ op ∈ ops, legacyParents op = parents) :
    legacy (Journal.walk fails parents ops k).erase = Journal.walk fails parents ops k := by
  induction ops with
  | nil => exact last
  | cons op ops ih =>
    rw [Journal.walk,Journal.issue]
    split
    · change Journal.Receipt.mk [] (.error ⟨op,Journal.context op :: legacyParents op⟩ : Except _ α) = _
      rw [good op (by simp)]
    · exact legacy_prepend _ _ (ih fun x hx => good x (List.mem_cons_of_mem _ hx))

private theorem legacy_class (r : ClassPublicationTimeline.Receipt) (i : Nat) :
    ∀ cut ∈ ParserClassTimeline.classCuts r i, legacyParents cut = [.member i] := by
  intro cut mem
  unfold ParserClassTimeline.classCuts at mem
  rcases List.mem_append.mp mem with mapped | closing
  · obtain ⟨frame,_,rfl⟩ := List.mem_map.mp mapped
    rfl
  · split at closing
    · obtain rfl := List.mem_singleton.mp closing
      rfl
    · obtain rfl := List.mem_singleton.mp closing
      rfl
    · obtain ⟨op,_,rfl⟩ := List.mem_map.mp closing
      rfl

private theorem legacy_collect (c : SiteSteps.Env mir) (events : List RecursiveCleanup.Event)
    (k : Unit → Journal.Receipt α) (last : legacy (k ()).erase = k ()) :
    legacy (JournalLayer.collect c [] events k).erase = JournalLayer.collect c [] events k := by
  induction events with
  | nil => exact last
  | cons e es ih =>
    rw [JournalLayer.collect]
    unfold JournalAtom.charge
    split
    · apply legacy_walk _ _ _ _ ih
      exact legacy_class _ _
    · rename_i notClass
      apply legacy_walk _ _ _ _ ih
      intro op mem
      unfold SiteSteps.Env.cost ParserClassTimeline.eventCuts at mem
      split at mem
      · exact (notClass _ rfl).elim
      · obtain ⟨charge,_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
        rfl

private theorem legacy_entry (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    legacy (JournalMatch.enter c limits bytes cfg text width).erase =
      JournalMatch.enter c limits bytes cfg text width := by
  rw [JournalMatch.enter,JournalLayer.dispatch,Journal.issue]
  split
  · rfl
  · exact legacy_prepend _ _ (legacy_collect _ _ _ rfl)

structure MatchStep extends Step (Option Result)

def MatchStep.erase (r : MatchStep) : Journal.Receipt (Option Result) := legacy r.toStep.erase

def run (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) : MatchStep :=
  ⟨(enter c limits bytes cfg text).bind fun reading =>
    .pure (NestedMatch.finish c.frame rs time cfg text input (NestedMatch.prepareUsing c.frame rs reading))⟩

theorem run_erased (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    (run c limits bytes rs time cfg text input).toStep.erase =
      (JournalMatch.run c limits bytes rs time cfg text input width).erase := by
  simp only [run,Step.erase_bind,Step.erase_pure,enter_exact c limits bytes cfg text width,
    JournalMatch.run,Journal.Receipt.erase_bind,Journal.Receipt.erase_pure]

theorem live_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    (run c limits bytes rs time cfg text input).erase =
      JournalMatch.run c limits bytes rs time cfg text input width := by
  rw [MatchStep.erase,run_erased _ _ _ _ _ _ _ _ width,JournalMatch.run]
  have get {α β : Type} (r : Journal.Receipt α) (k : α → β) (h : legacy r.erase = r) :
      legacy (r.bind fun x => Journal.Receipt.pure (k x)).erase =
        r.bind fun x => Journal.Receipt.pure (k x) := by
    rcases r with ⟨paid,f | x⟩
    · have same : (⟨f.cut,Journal.context f.cut :: legacyParents f.cut⟩ : Journal.Halt) = f :=
        Except.error.inj (congrArg Journal.Receipt.output h)
      exact congrArg (fun e => (⟨paid,.error e⟩ : Journal.Receipt β)) same
    · rfl
  exact get _ _ (legacy_entry c limits bytes cfg text width)

theorem run_reads (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) :
    (run c limits bytes rs time cfg text input).reads = classReads c limits bytes cfg text :=
  finish_reads (enter c limits bytes cfg text) _

/-- Transfer both outcomes. On denial keep the stack produced by this traversal. -/
theorem outcome (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (domain : Public.Domain rs time cfg text input) :
    ∃ width : text.utf8ByteSize < 2^64,
      (∃ r result, (enter c limits bytes cfg text).journal =
          ⟨reference c bytes cfg text width,.ok (some r)⟩ ∧
        r.frame.outer.output = Parse.run cfg text ∧ NestedOwnership.Cleanup r ∧
        (run c limits bytes rs time cfg text input).journal =
          ⟨reference c bytes cfg text width,.ok (some result)⟩ ∧
        some result.output = Public.analyze files rs time cfg text input ∧
        Public.Result files.nfa rs time cfg text input (some result.output)) ∨
      (∃ paid f rest, (enter c limits bytes cfg text).journal = ⟨paid,.error f⟩ ∧
        reference c bytes cfg text width = paid ++ f.cut :: rest ∧
        (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧
        denied limits bytes f.cut = true ∧
        ∀ other clock word, (run c limits bytes other clock cfg text word).journal =
          ⟨paid,.error f⟩) := by
  obtain ⟨width,yes|no⟩ := JournalMatch.outcome c limits bytes domain
  · obtain ⟨r,v,reading,eq,cleanup,ran,agree,results⟩ := yes
    have read := enter_exact c limits bytes cfg text width
    have matchRun := run_erased c limits bytes rs time cfg text input width
    rw [reading] at read
    rw [ran] at matchRun
    exact ⟨width,.inl ⟨r,v,Journal.Receipt.accepted _ _ _ read,eq,cleanup,
      Journal.Receipt.accepted _ _ _ matchRun,agree,results⟩⟩
  · obtain ⟨paid,f,rest,stopped,split,admitted,bad,_⟩ := no
    unfold JournalMatch.Stopped at stopped
    have read := enter_exact c limits bytes cfg text width
    rw [stopped] at read
    obtain ⟨halt,failed,same⟩ := Journal.Receipt.declined _ paid f.cut read
    refine ⟨width,.inr ⟨paid,halt,rest,failed,by rw [same,split],admitted,by rw [same]; exact bad,?_⟩⟩
    intro other clock word
    rw [run,Step.bind,failed]

end RegexRel.SourceMatch.Trust.Live
