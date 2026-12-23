module

public import RegexRel.SourceMatch.Trust.ClassFrames

/-! Each successful member advances the scalar index and consumes one
iteration. If a union is refused, the live tail stops at that member. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLoopProgress

open ClassFramesCore (Pending Scan Resumption Ending walk pending)
open ClassUnionStorage (Buffer ready)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

def errorSites : List Nat := [14,32,50,55,64]

def terminals (trace : NestedFrames.Trace) : List ParserFrames.Event :=
  trace.returns.filter fun event =>
    event.routine == .characterClass && ClassFrames.exitSites.contains event.pc

def lastCursor (cursor : Nat) : List Resumption → Nat
  | [] => cursor
  | row :: rest => lastCursor row.next rest

inductive Progress (bound : Nat) : Nat → Nat → List Resumption → Prop where
  | last (i fuel : Nat) : Progress bound i fuel []
  | next (row : Resumption) (fuel : Nat) (tail : List Resumption)
      (advanced : row.cursor < row.next) (fits : row.next ≤ bound)
      (later : Progress bound row.next fuel tail) :
      Progress bound row.cursor (fuel+1) (row :: tail)

inductive Terminal (input : String) (start cursor : Nat) (gate : Pending → Bool) :
    Ending → List ParserFrames.Event → Prop where
  | refused (req : Pending) (reached : req.cursor = cursor) (stopped : gate req = false) :
      Terminal input start cursor gate (.refused req) []
  | failed (error : MatchRelA4Unsupported.FrontendError) (source : Unit → ParserSites.Fault)
      (pc : Nat) (drops : List (Nat × Nat)) (site : pc ∈ errorSites)
      (native : error = ClassFramesCore.ofFault (source ())) :
      Terminal input start cursor gate (.error error source) [⟨.characterClass,start,pc,drops⟩]
  | closed (stop count : Nat) (acc : Buffer) (advance : cursor < stop)
      (bracket : RustParserRecursive.nextChar input cursor = some ']')
      (bound : stop ≤ input.toList.length) (shape : ready acc.rows) :
      Terminal input start cursor gate (.closed stop count acc) []

structure Follows (input : String) (start cursor fuel : Nat) (gate : Pending → Bool)
    (out : Scan) : Prop where
  forward : Progress input.toList.length cursor fuel out.unions
  ending : Terminal input start (lastCursor cursor out.unions) gate out.ending (terminals out.trace)

private theorem replacement_silent (trace : NestedFrames.Trace)
    (replacement : trace.returns.all (fun event => event.pc == 66 || event.pc == 70) = true) :
    terminals trace = [] := by
  unfold terminals
  apply List.filter_eq_nil_iff.mpr
  intro event present
  have visit := List.all_eq_true.mp replacement event present
  simp only [Bool.or_eq_true,beq_iff_eq] at visit
  rcases visit with pc | pc <;> simp [pc,ClassFrames.exitSites,ClassFramesCore.exitSites]

private theorem prepend_terminal (prior tail : NestedFrames.Trace)
    (quiet : terminals prior = []) : terminals (prior.join tail) = terminals tail := by
  unfold terminals NestedFrames.Trace.join at *
  rw [List.filter_append,quiet,List.nil_append]

theorem walk_follows (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (start fuel : Nat)
    (seen : Bool) (i count : Nat) (acc : Buffer) (out : Scan)
    (valid : i ≤ s.state.input.toList.length) (room : s.state.input.toList.length < i + fuel)
    (shape : ready acc.rows)
    (ran : walk ParserReleases.canonical im a policy s gate start fuel seen i count acc = some out) :
    Follows s.state.input start i fuel gate out := by
  let esc := im.norm.classes.sh.esc
  induction fuel generalizing seen i count acc out with
  | zero => omega
  | succ n ih =>
    rw [walk] at ran
    dsimp only at ran
    have head : im.norm.classes.sh.esc.cls.program.headPeek = 15 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    have bump : im.norm.classes.sh.esc.cls.program.closeBump = 20 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    simp only [head,ite_true,ClassRoute.controls_exact,ClassRoute.peek_exact] at ran
    cases current : RustParserStream.peek s.state.input i with
    | none =>
      rw [current] at ran
      have fails := ClassFramesInventory.failure start 14 count acc
        (ClassEntry.observed (ClassFramesCore.unclosedAt s start i)) .empty _ .eof
      rw [fails] at ran
      cases Option.some.inj ran
      exact ⟨.last _ _, .failed _ _ 14 _ (by simp [errorSites]) rfl⟩
    | some e =>
      rw [current,ClassLoop.head_present] at ran
      by_cases closed : (seen && e.character == ']') = true
      · rw [ite_eq_left closed,ClassRoute.take_exact,current] at ran
        simp only [bump,ite_true] at ran
        cases Option.some.inj ran
        have checks := closed
        simp only [Bool.and_eq_true] at checks
        have bracket : e.character = ']' := eq_of_beq checks.2
        have bound := (RustParserStream.bump_success s.state.input i e current).2.1
        exact ⟨.last _ _, .closed _ _ _ (Nat.lt_succ_self _)
          (by
            change RustParserRecursive.nextChar s.state.input i = some ']'
            rw [RustParserRecursive.nextChar,current]
            exact congrArg some bracket) bound shape⟩
      · rw [ite_eq_right closed] at ran
        have site := ClassEntry.select_reached esc policy s seen i
        cases selected : ClassEntry.select esc policy s seen i with
        | error pc issue owned =>
          rw [selected] at site ran
          obtain ⟨drops,fails⟩ := ClassFramesInventory.failure_reached issue pc owned site
          change ClassFramesCore.refusedFailure ParserReleases.canonical start pc count acc issue owned =
            some out at ran
          rw [ClassFramesInventory.failure _ _ _ _ _ _ _ fails] at ran
          cases Option.some.inj ran
          cases fails <;> exact ⟨.last _ _,.failed _ _ _ _ (by simp [errorSites]) rfl⟩
        | commit member =>
          rw [selected] at site ran
          have typed := ClassEntry.select_typed esc policy s seen i member selected
          obtain ⟨rows,lowered,fresh⟩ := ClassScannerStorage.lower_typed im a policy member.entry typed
          let req := pending i member.entry.1 acc rows
          let next := (ClassUnionBudget.makeFrame member.entry.1 acc rows).after
          simp only [lowered] at ran
          change (if gate req then _ else _) = _ at ran
          by_cases paid : gate req = true
          · have merged := ClassFramesRows.merge_rows im i member.entry.1 acc rows shape fresh
            obtain ⟨history,replaced,_,quiet,_⟩ := ClassFramesInventory.replacement start count req next member site
            dsimp only [req,next] at replaced
            simp only [paid,ite_true,merged,replaced,Bind.bind,Option.bind_some,Pure.pure] at ran
            obtain ⟨later,walked,eq⟩ := Option.bind_eq_some_iff.mp ran
            cases Option.some.inj eq
            obtain ⟨advanced,bounded⟩ := ClassEntry.select_progress esc policy s seen i member selected
            have onwards := ih true member.next (count+1) next later bounded (by omega)
              (ClassUnionStorage.union_ready shape fresh) walked
            let row : Resumption := ⟨i,member.next,req.record next⟩
            have forward : Progress s.state.input.toList.length i (n+1) (row :: later.unions) :=
              .next row n later.unions advanced bounded onwards.forward
            refine ⟨forward,?_⟩
            change Terminal s.state.input start (lastCursor member.next later.unions) gate later.ending
              (terminals (history.join later.trace))
            rw [prepend_terminal _ _ (replacement_silent _ quiet)]
            exact onwards.ending
          · rw [ite_eq_right paid] at ran
            cases Option.some.inj ran
            exact ⟨.last _ _,.refused req rfl (Bool.eq_false_iff.mpr paid)⟩

end RegexRel.SourceMatch.Trust.ClassLoopProgress
