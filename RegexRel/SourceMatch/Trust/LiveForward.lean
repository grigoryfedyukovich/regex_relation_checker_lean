module
public import RegexRel.SourceMatch.Trust.LiveParser
public import RegexRel.SourceMatch.Trust.LiveBuildMatch
public import RegexRel.SourceMatch.Trust.GuardProgram

/-! From the checked nesting scan through the last builder write. Only
the specification constructs the reference parser and the full schedule.
The executable passes the actual tree to the size and construction code. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open LiveBuild (Plan Receipt FirstDenial Built)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open CompilerRefusal (Policy)
open ParserAllocation (Site)
open ParserClassTimeline (Cut denied)
open RustParserRecursive (Parsed)
variable {files : PublicPin.Files} {rows : List String}

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

abbrev Constructed :=
  Except FrontendError (Nat × Built) × List (Nat × Nat) × List RecursiveCleanup.Event

def forward (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig) (text : String) :
    Receipt LiveBuild.Event Constructed :=
  match guards.scan.run text with
  | .error fault => ⟨[],.ok (.error fault,[],[])⟩
  | .ok () => LiveBuild.consumeSized guards.size cfg.cap.toNat (fun _ => p)
      (enter c limits bytes cfg text).journal

def afterParser (size : SizeCheck.Program rows) (cap : Nat) :
    Option NestedFrames.Receipt → Plan LiveBuild.Event Constructed
  | none => .done none
  | some r =>
    match r.visible.result.output with
    | .error fault => .done (some (.error fault,r.visible.result.drops,r.visible.events))
    | .ok tree => .issue (.tree tree) fun _ =>
      (LiveBuild.sizePlan cap tree (size.run tree.expr cap)).mapValue fun (n,f) =>
        (.ok (n,⟨tree,f⟩),r.visible.result.drops,r.visible.events)

def referencePlan (c : SiteMatch.Certificate files) (guards : GuardProgram rows) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    Plan LiveBuild.Event Constructed :=
  match guards.scan.run text with
  | .error fault => .done (some (.error fault,[],[]))
  | .ok () => Plan.walk ((SiteMatch.reference c bytes cfg text width).map LiveBuild.Event.parse) fun _ =>
      afterParser guards.size cfg.cap.toNat (NestedMatch.entry c.frame cfg text)

private def project (next : α → Receipt LiveBuild.Event β) (r : ClassLiveReceipt.Receipt α) : Receipt LiveBuild.Event β :=
  match r.output with
  | .error cut => ⟨r.admitted.map LiveBuild.Event.parse,.error (.denied (.parse cut))⟩
  | .ok value => (next value).prepend (r.admitted.map LiveBuild.Event.parse)

private theorem project_follow (limits : Site → Nat) (bytes : Nat) (p : Policy)
    (cuts : List Cut) (x : α) (k : α → Plan LiveBuild.Event β) :
    project (fun r => (k r).run (LiveBuild.Event.denied limits bytes p))
        (ClassLiveReceipt.follow (denied limits bytes) cuts (.pure x)) =
      (Plan.walk (cuts.map LiveBuild.Event.parse) fun _ => k x).run (LiveBuild.Event.denied limits bytes p) := by
  induction cuts with
  | nil => rfl
  | cons cut cuts ih =>
    rw [ClassLiveReceipt.follow,ClassLiveReceipt.issue,List.map_cons,Plan.walk,Plan.run]
    cases hit : denied limits bytes cut with
    | true => simp only [LiveBuild.Event.denied,hit,ite_true]; rfl
    | false =>
      simp only [LiveBuild.Event.denied,hit,Bool.false_eq_true,ite_false]
      rw [← ih]
      rcases ClassLiveReceipt.follow (denied limits bytes) cuts (.pure x) with ⟨paid,e | y⟩ <;> rfl

private theorem project_consume (size : SizeCheck.Program rows) (cap : Nat)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (r : Journal.Receipt (Option NestedFrames.Receipt)) :
    LiveBuild.consumeSized size cap (fun _ => p) r =
      project (fun x => (afterParser size cap x).run (LiveBuild.Event.denied limits bytes p)) r.erase := by
  rcases r with ⟨paid,halt | (_ | result)⟩
  · rfl
  · simp [LiveBuild.consumeSized,LiveBuild.consumeUsing,project,Journal.Receipt.erase,
      Except.mapError,afterParser,Plan.run,Receipt.prepend]
  · cases returned : result.visible.result.output with
    | error fault =>
      simp [LiveBuild.consumeSized,LiveBuild.consumeUsing,project,Journal.Receipt.erase,
        Except.mapError,afterParser,Plan.run,returned,Receipt.prepend]
    | ok tree =>
      rw [LiveBuild.consume_sized_tree _ _ _ _ _ returned]
      simp only [project,Journal.Receipt.erase,Except.mapError,afterParser,returned,
        Plan.run,LiveBuild.Event.denied,Bool.false_eq_true,ite_false,Plan.run_mapValue,
        LiveBuild.size_plan_limits limits bytes p,LiveBuild.continueSized,
        Receipt.map,Receipt.prepend,List.append_assoc,List.singleton_append]

theorem forward_exact (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    forward c guards limits bytes p cfg text =
      (referencePlan c guards bytes cfg text width).run (LiveBuild.Event.denied limits bytes p) := by
  unfold forward referencePlan
  cases guards.scan.run text with
  | error fault => rfl
  | ok u =>
    cases u
    dsimp only
    rw [project_consume _ _ limits bytes]
    change project _ (enter c limits bytes cfg text).erase = _
    rw [enter_exact _ _ _ _ _ width,JournalMatch.observed]
    exact project_follow limits bytes p _ _ (afterParser guards.size cfg.cap.toNat)

theorem first_denial (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (paid : List LiveBuild.Event) (cut : LiveBuild.Event) :
    forward c guards limits bytes p cfg text = ⟨paid,.error (.denied cut)⟩ ↔
      FirstDenial (LiveBuild.Event.denied limits bytes p)
        (referencePlan c guards bytes cfg text width).reference paid cut := by
  rw [forward_exact _ _ _ _ _ _ _ width]
  exact Plan.first_denial _ _ _ _

theorem paid_all (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (paid : List LiveBuild.Event) (result : Constructed)
    (finished : forward c guards limits bytes p cfg text = ⟨paid,.ok result⟩) :
    paid = (referencePlan c guards bytes cfg text width).reference ∧
      ∀ e ∈ paid, LiveBuild.Event.denied limits bytes p e = false := by
  rw [forward_exact _ _ _ _ _ _ _ width] at finished
  exact Plan.run_success finished

/-- Parser stops carry their actual call stack, before any tree is handed
over. At the size and build boundaries the inventory includes the returned
tree, the last published arena and any uncommitted transition argument. -/
def Accounted (p : Policy) (cfg : NativeConfig) (guards : GuardProgram rows) (text : String)
    (parser : Journal.Receipt (Option NestedFrames.Receipt)) (r : Receipt LiveBuild.Event Constructed) : Prop :=
  match r.output with
  | .error (.denied (.parse cut)) =>
    ∃ paid f, parser = ⟨paid,.error f⟩ ∧ f.cut = cut ∧ r.paid = paid.map LiveBuild.Event.parse
  | .error (.denied (.size cap (.error reason))) =>
    ∃ tree, guards.parse cfg text = .ok tree ∧ cap = cfg.cap.toNat ∧
      Size.required tree.expr cap = .error reason ∧
      r.paid.foldl (LiveBuild.Event.applyOwners p) [] = [LiveBuild.treeOwner p tree]
  | .error (.denied (.build tree cut)) =>
    guards.parse cfg text = .ok tree ∧ (∃ n, Size.required tree.expr cfg.cap.toNat = .ok n) ∧
      cut.attempt.Valid ∧ cut.attempt.blocked p = some (cut.reason p) ∧
      r.paid.foldl (LiveBuild.Event.applyOwners p) [] = cut.owners p tree
  | .error _ => False
  | .ok (.error fault,_,_) => guards.parse cfg text = .error fault
  | .ok (.ok (n,built),_,_) =>
    guards.parse cfg text = .ok built.tree ∧ Size.required built.tree.expr cfg.cap.toNat = .ok n ∧
      Build.run (ArenaPlan.reserve built.tree) built.tree = some built.graph

private theorem completed_parser (c : SiteMatch.Certificate files)
    (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (paid : List Cut) (reading : Option NestedFrames.Receipt)
    (returned : (enter c limits bytes cfg text).journal = ⟨paid,.ok reading⟩) :
    ∃ r, reading = some r ∧ r.visible.result.output = Parse.run cfg text := by
  have answer : (enter c limits bytes cfg text).erase.output = .ok reading := by
    unfold Step.erase
    rw [returned]
    rfl
  rw [enter_exact _ _ _ _ _ width,JournalMatch.observed,ClassLiveReceipt.follow_find] at answer
  obtain ⟨r,got,parsed⟩ := NestedMatch.entered c.frame cfg text width
  split at answer
  · contradiction
  · exact ⟨r,(Except.ok.inj answer).symm.trans got,parsed⟩

private theorem accounted_tree (p : Policy) (cfg : NativeConfig) (guards : GuardProgram rows)
    (text : String) (cuts : List Cut) (r : NestedFrames.Receipt) (tree : Parsed)
    (fromReceipt : r.visible.result.output = .ok tree)
    (actual : Parse.run cfg text = .ok tree) (guarded : guards.parse cfg text = .ok tree) :
    Accounted p cfg guards text ⟨cuts,.ok (some r)⟩
      (LiveBuild.consumeSized guards.size cfg.cap.toNat (fun _ => p) ⟨cuts,.ok (some r)⟩) := by
  rw [LiveBuild.consume_sized_tree _ _ _ _ _ fromReceipt]
  cases size : Size.required tree.expr cfg.cap.toNat with
  | error reason =>
    have own := LiveBuild.size_live_owners guards.size _ p cuts tree size
    rw [LiveBuild.size_refused _ _ _ _ _ size] at own ⊢
    exact ⟨tree,guarded,rfl,size,own⟩
  | ok n =>
    have fits : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax := by
      obtain ⟨cost,bound⟩ := Size.required_sound size
      have room : cfg.cap.toNat ≤ 2^64 - 1 := by
        have small := cfg.cap.toNat_lt
        omega
      rw [cost] at bound
      exact Nat.le_trans bound room
    rw [LiveBuild.size_admitted _ _ _ _ _ size]
    cases execution : LiveBuild.build p tree with
    | mk paid out =>
      have result := congrArg LiveBuild.Receipt.output execution
      cases out with
      | ok fragment =>
        exact ⟨guarded,size,LiveBuild.built_graph result⟩
      | error fault =>
        cases fault with
        | invalidDomain => exact (LiveBuild.build_progress actual fits p result).elim
        | denied cut =>
          obtain ⟨valid,_,_,reason,_⟩ := LiveBuild.refused_attempt result
          let priorPaid := (cuts.map LiveBuild.Event.parse ++ [.tree tree,.size cfg.cap.toNat (.ok n),.openArena]) ++
            paid.map (LiveBuild.Event.build tree)
          have refused : LiveBuild.continueSized guards.size cfg.cap.toNat p cuts tree =
              ⟨priorPaid,.error (.denied (.build tree cut))⟩ := by
            rw [LiveBuild.size_admitted _ _ _ _ _ size,execution]
            rfl
          exact ⟨guarded,⟨n,size⟩,valid,reason,
            LiveBuild.sized_live_owners guards.size _ p cuts tree refused⟩

/-- All branches are covered, including malformed patterns and parser
denials. Neither a preselected tree nor an arena capacity proof is needed. -/
theorem live_owners (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    Accounted p cfg guards text (enter c limits bytes cfg text).journal
      (forward c guards limits bytes p cfg text) := by
  unfold forward
  cases scan : guards.scan.run text with
  | error e =>
    change guards.parse cfg text = .error e
    rw [GuardProgram.parse_split,scan]
  | ok u =>
    cases u
    have checked : guards.parse cfg text = Parse.run cfg text := by rw [GuardProgram.parse_split,scan]
    cases ran : (enter c limits bytes cfg text).journal with
    | mk paid out =>
      cases out with
      | error f => exact ⟨paid,f,rfl,rfl,rfl⟩
      | ok reading =>
        obtain ⟨r,rfl,returned⟩ := completed_parser c limits bytes cfg text width paid reading ran
        cases parsed : r.visible.result.output with
        | error fault =>
          simp only [LiveBuild.consumeSized,LiveBuild.consumeUsing,parsed,Accounted]
          exact checked.trans (returned.symm.trans parsed)
        | ok tree =>
          have actual := returned.symm.trans parsed
          exact accounted_tree p cfg guards text paid r tree parsed actual (checked.trans actual)

/-- Successful construction supplies the very graph accepted by the
ordinary NFA builder and the count returned by the depth and size guard. -/
theorem constructed (c : SiteMatch.Certificate files) (guards : GuardProgram rows)
    (limits : Site → Nat) (bytes : Nat) (p : Policy) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) {n : Nat} {built : Built} {drops events}
    (done : (forward c guards limits bytes p cfg text).output = .ok (.ok (n,built),drops,events)) :
    guards.parse cfg text = .ok built.tree ∧ Size.required built.tree.expr cfg.cap.toNat = .ok n ∧
      Build.run (ArenaPlan.reserve built.tree) built.tree = some built.graph := by
  have h := live_owners c guards limits bytes p cfg text width
  rw [Accounted,done] at h
  exact h

/-- A single compiler image supplies the allocation, parser, sizing and
construction checks used at the public boundary. -/
structure Certificate (files : PublicPin.Files) where
  parser : SiteMatch.Certificate files
  guards : GuardProgram (Artifact.rows (PublicMatchExecution.ImageText parser.frame.base.base.charset))

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let parser ← SiteMatch.certify files
  let rows := Artifact.rows (PublicMatchExecution.ImageText parser.frame.base.base.charset)
  return ⟨parser,⟨← NestingScan.decode rows,← SizeCheck.decode rows,← BuildGuard.decode rows⟩⟩

def prepare (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (p : Policy)
    (cfg : NativeConfig) (text : String) : Receipt LiveBuild.Event Constructed :=
  forward c.parser c.guards limits bytes p cfg text

def Returned (c : Certificate files) (cfg : NativeConfig) (text : String) (r : Constructed) : Prop :=
  match r.1 with
  | .error e => Guarded.parse cfg text = .error e
  | .ok (n,built) =>
    Guarded.parse cfg text = .ok built.tree ∧ Size.required built.tree.expr cfg.cap.toNat = .ok n ∧
      Compiler.fromExpr (ParserClassTimeline.compiler c.parser.parser) (ArenaPlan.reserve built.tree)
        (RustParserAnchors.eraseAnchors built.tree.expr) = some built.graph

private theorem returns (c : Certificate files) (p : Policy) (cfg : NativeConfig) (text : String)
    (parser : Journal.Receipt (Option NestedFrames.Receipt)) (paid : List LiveBuild.Event) (v : Constructed)
    (checked : Accounted p cfg c.guards text parser ⟨paid,.ok v⟩) :
    Returned c cfg text v := by
  rcases v with ⟨e | ⟨n,built⟩,drops,events⟩
  · exact (c.guards.parse_eq cfg text).symm.trans checked
  · change c.guards.parse cfg text = .ok built.tree ∧
      Size.required built.tree.expr cfg.cap.toNat = .ok n ∧
      Build.run (ArenaPlan.reserve built.tree) built.tree = some built.graph at checked
    obtain ⟨parsed,size,graph⟩ := checked
    refine ⟨(c.guards.parse_eq cfg text).symm.trans parsed,size,?_⟩
    have compiler := c.parser.parser.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
    rw [Build.run_eq] at graph
    unfold ParserClassTimeline.compiler
    rw [Compiler.from_expr_exact compiler]
    exact graph

/-- The stage 04 boundary stops at construction. No worker, model answer,
word-size proof, admission hypothesis or precomputed tree is supplied. -/
theorem prepare_outcome (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (p : Policy) {cfg : NativeConfig} {text input : String}
    (scope : Scope.Canonical cfg [text,input]) :
    ∃ width : text.utf8ByteSize < 2^64,
      let reference := (referencePlan c.parser c.guards bytes cfg text width).reference
      let result := prepare c limits bytes p cfg text
      Accounted p cfg c.guards text (enter c.parser limits bytes cfg text).journal result ∧
      ((∃ paid cut, result = ⟨paid,.error (.denied cut)⟩ ∧
          FirstDenial (LiveBuild.Event.denied limits bytes p) reference paid cut) ∨
       (∃ value, result = ⟨reference,.ok value⟩ ∧ Returned c cfg text value ∧
          ∀ e ∈ reference, LiveBuild.Event.denied limits bytes p e = false)) := by
  have width : text.utf8ByteSize < 2^64 :=
    Nat.lt_of_le_of_lt (scope.bytes text (by simp)) (by decide)
  have checked := live_owners c.parser c.guards limits bytes p cfg text width
  refine ⟨width,checked,?_⟩
  dsimp only [prepare]
  cases ran : forward c.parser c.guards limits bytes p cfg text with
  | mk paid out =>
    cases out with
    | ok v =>
      have all := paid_all _ _ _ _ _ _ _ width paid v ran
      rw [ran] at checked
      exact .inr ⟨v,by rw [all.1],returns c p cfg text _ paid v checked,all.1 ▸ all.2⟩
    | error fault =>
      cases fault with
      | invalidDomain =>
        rw [ran] at checked
        exact False.elim checked
      | denied cut =>
        exact .inl ⟨paid,cut,rfl,(first_denial _ _ _ _ _ _ _ width _ _).mp ran⟩

end RegexRel.SourceMatch.Trust.Live
