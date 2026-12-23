module

public import RegexRel.SourceMatch.Trust.SiteSteps
public import RegexRel.SourceMatch.Trust.LeafClassDiagnostics
public import RegexRel.SourceMatch.Trust.ClassLivePublicationRun
public import RegexRel.SourceMatch.Trust.ClassFramesProgress

/-! The scoped class callback reads each member once. Accepted members
return the replacement and cleanup together with their union receipt.
A refused reservation has no class return, and publication resumes only
after the scanner has reached the closing bracket. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedClass

open SiteSteps (Env)
open NestedFrames (Attempt Trace)
open ParserReleases (Program)
open ClassLiveReceipt (Receipt follow)
open ClassFramesCore (Pending Scan Ending pending merge replace walk Resumption)
open ClassUnionStorage (Buffer)
open ClassLiveSiteCuts (allow ending proposal)
open ClassLoopFrames (always)
open ClassLivePublicationRun (closedReady)
open MatchRelB2MirEndpoint (defaultAddress Address)
open RegexSourceLanguage (Policy)
open ParserClassTimeline (unionCut classCall classCuts)
open ClassLiveWalk (Prefix)
open ParserSites (Result)

variable {mir : String}

/-- The parser needs only a sufficient fuel bound. Use byte width from
the initialized cursor instead of rebuilding a scalar list. -/
def scan (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (admit : Pending → Bool) (i : Nat) :
    Option (Bool × Scan) := do
  let cls := im.norm.classes.sh.esc.cls
  let comp := im.norm.classes.program
  guard (comp.init == 9 && comp.initEdge == 10)
  match ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i with
  | none => do
    let failed ← LeafClassDiagnostics.localFallback errors s i
    return (false,failed)
  | some (invert,next) =>
    let walked ← LeafClassDiagnostics.walk prog errors im a p s admit i (s.state.input.utf8ByteSize+1)
      false next 0 Buffer.empty
    return (invert,walked)

theorem scan_exact (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (admit : Pending → Bool) (i : Nat) :
    scan prog errors im a p s admit i = ClassFrames.scan prog im a p s admit i := by
  rw [← ClassLoopFuel.scan_exact]
  simp only [scan,ClassLoopFuel.scan,LeafClassDiagnostics.local_fallback_exact,
    LeafClassDiagnostics.walk_exact,Bind.bind,Option.bind_some]
  rfl

def finish (c : Env mir) (prog : Program) (i : Nat) (inv : Bool) (history : Trace) :
    Ending → Receipt Attempt
  | .error native _ => .pure (some (.error native,history))
  | .refused req => .stop (proposal i req)
  | .closed stop count acc =>
    ClassLivePublication.finish c.im.base.base c.p.alphabet inv acc (ClassLiveSiteCuts.publishCut c.fails i)
      (fun out => .pure (NestedFrames.before history (ClassFrames.closeTree prog c.s i stop count acc out)))
      (fun _ => .pure none)

def run (c : Env mir) (prog : Program) (errors : FaultReturn.Image mir) (i : Nat) :
    Receipt Attempt :=
  match scan prog errors c.im.base.base defaultAddress c.p c.s (allow c.bytes) i with
  | none => .pure none
  | some (invert,scanned) =>
    (finish c prog i invert scanned.trace scanned.ending).prepend
      (scanned.unions.map (fun r => unionCut i r.frame))

def final : Ending → Prop
  | .refused _ => False
  | _ => True

private theorem same_finished (prog : Program) (im : CharsetMatch.Image mir) (a : Address)
    (p : Policy) (s : ClassRoute.Ready) (gate : Pending → Bool) (start fuel : Nat)
    (seen : Bool) (i count : Nat) (acc : Buffer) (full limited : Scan)
    (ordinary : walk prog im a p s always start fuel seen i count acc = some full)
    (guarded : walk prog im a p s gate start fuel seen i count acc = some limited)
    (done : final limited.ending) : limited = full := by
  induction fuel generalizing seen i count acc full limited with
  | zero =>
    rw [walk] at ordinary guarded
    exact Option.some.inj (guarded.symm.trans ordinary)
  | succ n ih =>
    rw [walk] at ordinary guarded
    dsimp only at ordinary guarded
    have head : im.norm.classes.sh.esc.cls.program.headPeek = 15 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    simp only [head,ite_true,ClassRoute.controls_exact,ClassRoute.peek_exact] at ordinary guarded
    cases looked : RustParserStream.peek s.state.input i with
    | none =>
      rw [looked] at ordinary guarded
      change ClassFramesCore.refusedFailure prog start 14 count acc
        (ClassEntry.observed (ClassFramesCore.unclosedAt s start i)) .empty = _ at ordinary guarded
      exact Option.some.inj (guarded.symm.trans ordinary)
    | some entry =>
      rw [looked,ClassLoop.head_present] at ordinary guarded
      by_cases closes : (seen && entry.character == ']') = true
      · rw [ite_eq_left closes] at ordinary guarded
        change (match ClassRoute.take im.norm.classes.sh.esc.cls.cursor.program s.state i with
          | some (_,next) => if im.norm.classes.sh.esc.cls.program.closeBump = 20 then
              some (Scan.empty (.closed next count acc)) else ClassFramesCore.fallback s.state.input i
          | none => ClassFramesCore.fallback s.state.input i) = _ at ordinary guarded
        exact Option.some.inj (guarded.symm.trans ordinary)
      · rw [ite_eq_right closes] at ordinary guarded
        change (match ClassEntry.select im.norm.classes.sh.esc p s seen i with
          | .error pc issue owned => ClassFramesCore.refusedFailure prog start pc count acc issue owned
          | .commit m => _) = some full at ordinary
        change (match ClassEntry.select im.norm.classes.sh.esc p s seen i with
          | .error pc issue owned => ClassFramesCore.refusedFailure prog start pc count acc issue owned
          | .commit m => _) = some limited at guarded
        cases read : ClassEntry.select im.norm.classes.sh.esc p s seen i with
        | error code issue held =>
          rw [read] at ordinary guarded
          exact Option.some.inj (guarded.symm.trans ordinary)
        | commit m =>
          rw [read] at ordinary guarded
          dsimp only at ordinary guarded
          cases ready : ClassAllocationPrefix.lower im a p m.entry with
          | error _ => rw [ready] at guarded; contradiction
          | ok pair =>
            obtain ⟨tok,rows⟩ := pair
            rw [ready] at ordinary guarded
            let req := pending i tok acc rows
            show limited = full
            change (if gate req then _ else some (Scan.empty (.refused req))) = some limited at guarded
            cases paid : gate req with
            | false =>
              rw [paid,ite_eq_right (by decide : false ≠ true)] at guarded
              cases Option.some.inj guarded
              exact False.elim done
            | true =>
              simp only [paid,ite_true] at guarded
              change (do
                let joined ← merge im req tok
                let (next,trace) ← replace prog start count req m joined
                let rest ← walk prog im a p s always start n true m.next (count+1) next
                return rest.prepend m.entry ⟨i,m.next,req.record next⟩ trace) = _ at ordinary
              cases joined : merge im req tok with
              | none => rw [joined] at guarded; contradiction
              | some combined =>
                rw [joined] at guarded ordinary
                simp only [Bind.bind,Option.bind_some] at guarded ordinary
                cases moved : replace prog start count req m combined with
                | none => rw [moved] at guarded; contradiction
                | some pair =>
                  obtain ⟨next,trace⟩ := pair
                  rw [moved] at guarded ordinary
                  simp only [Option.bind_some,Pure.pure] at guarded ordinary
                  obtain ⟨onward,gated,actual⟩ := Option.bind_eq_some_iff.mp guarded
                  obtain ⟨original,unbounded,expected⟩ := Option.bind_eq_some_iff.mp ordinary
                  have output := Option.some.inj actual
                  have sameEnd := congrArg Scan.ending output
                  change onward.ending = limited.ending at sameEnd
                  have restDone : final onward.ending := by rw [sameEnd]; exact done
                  have rest := ih true m.next (count+1) next original onward unbounded gated restDone
                  rw [← Option.some.inj actual, ← Option.some.inj expected, rest]

private theorem finishing (c : Env mir) (errors : FaultReturn.Image mir) (i : Nat)
    (inv : Bool) (full : Scan)
    (read : ClassFrames.scan ParserReleases.canonical c.im.base.base defaultAddress c.p c.s always i =
      some (inv,full))
    (linked : ClassLive.Terminal c.im c.p c.s i inv full.ending) :
    ending i (finish c ParserReleases.canonical i inv full.trace) full.ending =
      follow c.fails (ClassLiveSites.closeTrace i c.p.alphabet (ClassLive.reference c.im c.p c.s i))
        (.pure (LeafClassDiagnostics.run ParserReleases.canonical errors c.im.base defaultAddress c.p c.s i)) := by
  have shape := ClassLivePublicationRun.scan_ready c.im c.p c.s always i inv full read
  unfold LeafClassDiagnostics.run
  rw [LeafClassDiagnostics.scan_exact,read]
  simp only [Bind.bind,Option.bind_some]
  generalize answered : full.ending = atEnd at linked shape ⊢
  cases linked with
  | fault native source metered value =>
    simp only [ending,finish,ClassLiveSites.closeTrace,metered,follow]
    rfl
  | closed stop count acc rows kept computed metered value =>
    let im := c.im.base.base
    obtain ⟨published,existsRead,same⟩ :=
      ClassLivePublication.rows_exact im c.p.alphabet inv acc.rows shape
    have was : ClassLive.publication im c.p c.s i stop inv acc = .ok (published,stop) := by
      simp only [ClassLive.publication,existsRead]
    have agreeing : published = rows := (Prod.mk.inj (Except.ok.inj (was.symm.trans computed))).1
    subst published
    simp only [ending,finish,ClassLiveSites.closeTrace,metered,kept]
    rw [ClassLivePublication.finish_exact im _ _ _ shape existsRead,ClassFrames.finish,existsRead]
    simp only [Bind.bind,Option.bind_some]
    have counted : ClassLivePublication.byCount (α := Receipt Attempt) (ClassLiveSiteCuts.publishCut c.fails i)
        c.p.alphabet acc.capacity rows.length =
        ClassLiveSiteCuts.publish c.fails i c.p.alphabet acc.capacity rows.length := by
      funext next
      simp only [ClassLivePublication.byCount,ClassLivePublication.domainPhase,
        ClassLivePublicationRun.local_pushes,ClassLivePublication.endRows,ClassLivePublication.endRowsWithCapacity,
        ClassLiveSiteCuts.publish]
    rw [counted]
    exact ClassLiveSiteCuts.publish_cuts _ _ _ _ _ _

theorem run_exact (c : Env mir) {prog : Program} (dec : ParserReleases.decode mir = some prog)
    (errors : FaultReturn.Image mir) (i : Nat) :
    run c prog errors i = follow c.fails (c.cost (classCall i))
      (.pure (LeafClassDiagnostics.run prog errors c.im.base defaultAddress c.p c.s i)) := by
  cases (ParserReleases.decode_exact dec).1
  let im := c.im.base.base
  obtain ⟨inv,next,full,entered,ordinary,accepted,admitted,linked⟩ :=
    ClassLive.reference_scan c.im c.p c.s i
  obtain ⟨bounded,charged,prefixed⟩ := ClassLiveWalk.limit_prefix im defaultAddress c.p c.s (allow c.bytes)
    i _ false next 0 Buffer.empty full ordinary
  have fullRead : ClassFrames.scan ParserReleases.canonical im defaultAddress c.p c.s always i = some (inv,full) := by
    rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ entered,ordinary]
    rfl
  have limitedRead : scan ParserReleases.canonical errors im defaultAddress c.p c.s (allow c.bytes) i =
      some (inv,bounded) := by
    rw [scan_exact,ClassFrames.scan_at _ _ _ _ _ _ _ _ _ entered,charged]
    rfl
  unfold run
  rw [limitedRead]
  have pairing : finish c ParserReleases.canonical i inv bounded.trace bounded.ending =
      ending i (finish c ParserReleases.canonical i inv full.trace) bounded.ending := by
    cases ended : bounded.ending with
    | refused => rfl
    | closed | error =>
      have done : final bounded.ending := by rw [ended]; trivial
      cases same_finished ParserReleases.canonical im defaultAddress c.p c.s (allow c.bytes)
        i _ false next 0 Buffer.empty full bounded ordinary charged done
      rfl
  change (finish c ParserReleases.canonical i inv bounded.trace bounded.ending).prepend
    (bounded.unions.map (fun r => unionCut i r.frame)) = _
  rw [pairing,ClassLiveSiteCuts.prefix_cuts c.limits c.bytes i _ prefixed,finishing c errors i inv full fullRead linked]
  erw [← ClassLiveReceipt.follow_append]
  have costs : full.unions.map (fun r => unionCut i r.frame) =
      (ClassLive.reference c.im c.p c.s i).meter.accepted.map (unionCut i) := by
    rw [accepted,List.map_map]
    rfl
  rw [costs]
  exact (ClassLiveSites.reference_cuts c.im c.p c.s c.limits i c.bytes _ linked admitted).symm

/-- The callback returns the exact admitted prefix at the first class
refusal. Any caller continuation is suppressed by the same receipt. -/
theorem first_refusal (c : Env mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (errors : FaultReturn.Image mir)
    (i : Nat) {cut : ParserClassTimeline.Cut}
    (denial : (c.cost (classCall i)).find? c.fails = some cut) :
    let admitted := (c.cost (classCall i)).takeWhile (fun req => !c.fails req)
    run c prog errors i = ⟨admitted,.error cut⟩ ∧
      ∀ {α : Type} (next : Attempt → Receipt α),
        (run c prog errors i).bind next = ⟨admitted,.error cut⟩ := by
  have no := (run_exact c dec errors i).trans (ClassLiveReceipt.follow_refusal _ _ _ denial
    (.pure (LeafClassDiagnostics.run prog errors c.im.base defaultAddress c.p c.s i)))
  refine ⟨no,?_⟩
  intro α next
  rw [no]
  rfl

theorem admitted_attempt (c : Env mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (errors : FaultReturn.Image mir)
    (i : Nat) (okay : (c.cost (classCall i)).find? c.fails = none) :
    run c prog errors i =
      ⟨c.cost (classCall i),.ok (LeafClassDiagnostics.run prog errors c.im.base defaultAddress c.p c.s i)⟩ := by
  rw [run_exact c dec errors i,ClassLiveReceipt.follow_admission _ _ okay]
  simp only [Receipt.pure,Receipt.prepend,List.append_nil]

/-- Once every reached reservation fits, a real opening bracket yields
one class return with its original call position and normal cursor bound. -/
theorem admitted_returns (c : Env mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (errors : FaultReturn.Image mir)
    (i : Nat) (opened : RustParserRecursive.nextChar c.s.state.input i = some '[')
    (okay : (c.cost (classCall i)).find? c.fails = none) :
    ∃ answer trace event,
      run c prog errors i = ⟨c.cost (classCall i),.ok (some (answer,trace))⟩ ∧
      ClassLoopProgress.terminals trace = [event] ∧ event.routine = .characterClass ∧ event.pos = i ∧
      event.pc ∈ ClassFrames.exitSites ∧
      match answer with
      | .ok tree => i < tree.next ∧ tree.next ≤ c.s.state.input.toList.length
      | .error _ => True := by
  obtain ⟨answer,trace,event,returned,closed,routine,position,site,frontier⟩ :=
    ClassFrames.returns_terminal prog dec c.im.base defaultAddress c.p c.s i opened
  rw [ClassFrames.enter_bracket _ _ _ _ _ _ opened] at returned
  refine ⟨answer,trace,event,?_,closed,routine,position,site,frontier⟩
  rw [admitted_attempt c dec errors i okay,LeafClassDiagnostics.run_exact,returned]

end RegexRel.SourceMatch.Trust.ScopedClass
