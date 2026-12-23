module

public import RegexRel.SourceMatch.Trust.ClassFrames
public import RegexRel.SourceMatch.Trust.OnlinePublication

/-! Capping the class scan preserves each accepted replacement exactly.
The first denied union retains its pending operands and returns before
either the decoded union or its frame replacement executes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveWalk

open ClassFramesCore (Pending Scan Ending Resumption walk pending merge replace)
open ClassLoopFrames (always)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open OnlineCuts (Scope Request Ledger inspect prepend)
open NestedParserStorage (exceeds)
open LiveBudget (follow)

inductive Prefix (gate : Pending → Bool) :
    List Resumption → Ending → List Resumption → Ending → Prop where
  | done (ending : Ending) : Prefix gate [] ending [] ending
  | admit (req : Pending) (row : Resumption) (prior later : List Resumption)
      (paid : gate req = true) (charged : req.request = row.frame.request ∧ req.liveBytes = row.frame.liveBytes)
      {full bounded : Ending} (rest : Prefix gate prior full later bounded) :
      Prefix gate (row :: prior) full (row :: later) bounded
  | deny (req : Pending) (row : Resumption) (prior : List Resumption) (full : Ending)
      (blocked : gate req = false) (charged : req.request = row.frame.request ∧ req.liveBytes = row.frame.liveBytes) :
      Prefix gate (row :: prior) full [] (.refused req)

theorem merge_capacity (im : CharsetMatch.Image mir) (req : Pending) (tok : RegexSourceLanguage.ClassItem)
    (merged : Buffer) (ran : merge im req tok = some merged) :
    merged.capacity = req.request.slots := by
  unfold merge at ran
  dsimp only at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases rows : im.norm.classes.program.union.run req.before.rows req.operand.rows with
  | error e => rw [rows] at ran; contradiction
  | ok values =>
    rw [rows] at ran
    exact congrArg Buffer.capacity (Option.some.inj ran).symm

theorem replace_buffer (prog : ParserReleases.Program) (start count : Nat) (req : Pending)
    (member : ClassEntry.Member) (merged next : Buffer) (history : NestedFrames.Trace)
    (ran : replace prog start count req member merged = some (next,history)) : next = merged := by
  unfold replace at ran
  dsimp only at ran
  split at ran <;> simp only [Bind.bind,Option.bind_some,Option.bind_none] at ran
  all_goals try contradiction
  all_goals
    obtain ⟨out,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · obtain ⟨events,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      exact (Prod.mk.inj (Option.some.inj ran)).1.symm
    · contradiction

theorem limit_prefix (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (start fuel : Nat)
    (seen : Bool) (i count : Nat) (acc : Buffer) (full : Scan)
    (ran : walk ParserReleases.canonical im a policy s always start fuel seen i count acc = some full) :
    ∃ bounded, walk ParserReleases.canonical im a policy s gate start fuel seen i count acc = some bounded ∧
      Prefix gate full.unions full.ending bounded.unions bounded.ending := by
  let esc := im.norm.classes.sh.esc
  induction fuel generalizing seen i count acc full with
  | zero =>
    rw [walk] at ran ⊢
    cases Option.some.inj ran
    exact ⟨_,rfl,.done _⟩
  | succ n ih =>
    rw [walk] at ran ⊢
    dsimp only at ran ⊢
    have head : im.norm.classes.sh.esc.cls.program.headPeek = 15 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    have bump : im.norm.classes.sh.esc.cls.program.closeBump = 20 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    simp only [head,ite_true,ClassRoute.controls_exact,ClassRoute.peek_exact] at ran ⊢
    cases seenHere : RustParserStream.peek s.state.input i with
    | none =>
      rw [seenHere] at ran
      have failed := ClassFramesInventory.failure start 14 count acc
        (ClassEntry.observed (ClassFramesCore.unclosedAt s start i)) .empty _ .eof
      rw [failed] at ran ⊢
      cases Option.some.inj ran
      exact ⟨_,rfl,.done _⟩
    | some point =>
      rw [seenHere] at ran
      rw [ClassLoop.head_present] at ran ⊢
      by_cases closed : (seen && point.character == ']') = true
      · simp only [closed,ite_true,ClassRoute.take_exact,seenHere,Option.map_some,bump] at ran ⊢
        cases Option.some.inj ran
        exact ⟨_,rfl,.done _⟩
      · rw [ite_eq_right closed] at ran ⊢
        have reached := ClassEntry.select_reached esc policy s seen i
        cases selected : ClassEntry.select esc policy s seen i with
        | error pc issue owned =>
          rw [selected] at ran reached
          dsimp only at ran ⊢
          obtain ⟨drops,failure⟩ := ClassFramesInventory.failure_reached issue pc owned reached
          rw [ClassFramesInventory.failure _ _ _ _ _ _ _ failure] at ran ⊢
          cases Option.some.inj ran
          exact ⟨_,rfl,.done _⟩
        | commit member =>
          rw [selected] at ran
          dsimp only at ran ⊢
          cases lower : ClassAllocationPrefix.lower im a policy member.entry with
          | error _ => rw [lower] at ran; contradiction
          | ok pair =>
            obtain ⟨tok,rows⟩ := pair
            rw [lower] at ran
            dsimp only at ran ⊢
            let req := pending i tok acc rows
            simp only [always,ite_true] at ran
            obtain ⟨joined,merged,ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨⟨next,history⟩,replaced,ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨original,walked,found⟩ := Option.bind_eq_some_iff.mp ran
            cases Option.some.inj found
            have same : req.liveBytes = (req.record next).liveBytes := by
              rw [replace_buffer _ _ _ _ _ _ _ _ replaced]
              unfold Pending.liveBytes Pending.proposed Pending.record ClassUnionBudget.Frame.liveBytes
                Buffer.bytes
              rw [merge_capacity _ _ _ _ merged]
            by_cases paid : gate req = true
            · obtain ⟨later,limited,rest⟩ := ih true member.next (count+1) next original walked
              refine ⟨later.prepend member.entry ⟨i,member.next,req.record next⟩ history,?_,
                .admit req _ _ _ paid ⟨rfl,same⟩ rest⟩
              change (if gate req then _ else _) = _
              simp only [paid,ite_true,merged,replaced,limited,Bind.bind,Option.bind_some,Pure.pure]
              rfl
            · have blocked : gate req = false := Bool.eq_false_iff.mpr paid
              refine ⟨Scan.empty (.refused req),?_,.deny req _ _ _ blocked ⟨rfl,same⟩⟩
              exact ite_eq_right paid

def admits (scope : Scope) (req : Pending) : Bool :=
  !(exceeds scope.room (scope.held + req.liveBytes))

def proposal (scope : Scope) (_ : Nat) (req : Pending) : Request :=
  ⟨scope,.classUnion req.proposed,req.cursor,req.liveBytes⟩

def raised (scope : Scope) (row : Resumption) : Nat :=
  scope.held + row.frame.liveBytes

def ending (scope : Scope) (finish : Ending → Ledger α) (i : Nat) : Ending → Ledger α
  | .refused req => ⟨[],.error (proposal scope i req)⟩
  | result => finish result

def receipts (scope : Scope) (finish : Ending → Ledger α) (i : Nat) :
    List Resumption → Ending → Ledger α
  | [], result => ending scope finish i result
  | row :: tail, result =>
    prepend [⟨scope,.classUnion row.frame,row.cursor,row.frame.liveBytes⟩] (receipts scope finish i tail result)

def ofScan (scope : Scope) (finish : Ending → Ledger α) (i : Nat) (scan : Scan) : Ledger α :=
  receipts scope finish i scan.unions scan.ending

theorem prefix_view (scope : Scope) (finish : Ending → Ledger α) (i : Nat)
    {full limited : List Resumption} {complete bounded : Ending}
    (prefixed : Prefix (admits scope) full complete limited bounded) :
    inspect (receipts scope finish i limited bounded) =
      follow scope.room (full.map (raised scope)) (inspect (ending scope finish i complete)) := by
  induction prefixed with
  | done => rfl
  | admit req row prior later paid charged rest ih =>
    have fit : exceeds scope.room (raised scope row) = false := by
      simpa [admits,raised,charged.2] using paid
    change (inspect (prepend [⟨scope,.classUnion row.frame,row.cursor,row.frame.liveBytes⟩]
      (receipts scope finish i later _))) = LiveBudget.step scope.room (raised scope row) _
    rw [LiveBudget.step,fit]
    change (raised scope row :: (inspect (receipts scope finish i later _)).1,
      (inspect (receipts scope finish i later _)).2) = _
    rw [ih]
    rfl
  | deny req row prior full blocked charged =>
    have denied : exceeds scope.room (raised scope row) = true := by
      simpa [admits,raised,charged.2] using blocked
    change ([],.error (scope.held + req.liveBytes)) =
      LiveBudget.step scope.room (raised scope row) _
    rw [LiveBudget.step,denied,charged.2]
    rfl

theorem limit_walk (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (scope : Scope) (finish : Ending → Ledger α) (start fuel : Nat)
    (seen : Bool) (i count origin : Nat) (acc : Buffer) (full : Scan)
    (ran : walk ParserReleases.canonical im a policy s always start fuel seen i count acc = some full) :
    ∃ bounded, walk ParserReleases.canonical im a policy s (admits scope) start fuel seen i count acc = some bounded ∧
      inspect (ofScan scope finish origin bounded) = follow scope.room (full.unions.map (raised scope))
        (inspect (ending scope finish origin full.ending)) := by
  obtain ⟨bounded,ran,prefixed⟩ := limit_prefix im a policy s (admits scope) start fuel seen i count acc full ran
  exact ⟨bounded,ran,prefix_view scope finish origin prefixed⟩

end RegexRel.SourceMatch.Trust.ClassLiveWalk
