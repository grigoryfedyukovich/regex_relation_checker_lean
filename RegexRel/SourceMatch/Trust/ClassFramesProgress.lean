module

public import RegexRel.SourceMatch.Trust.ClassLoopProgress
public import RegexRel.SourceMatch.Trust.ClassLiveWalk

/-! At a real opening bracket the checked entry initializes the cursor
and reaches a meaningful terminal case. An admitted class returns from
exactly one terminal block in addition to any completed replacements. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassFrames

open ClassFramesCore (Pending Scan)
open ClassLoopProgress (Follows Progress lastCursor terminals)
open ClassLoopFrames (always)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
open RustParserRecursive (nextChar)

theorem scan_no_fallback (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat)
    (opening : nextChar s.state.input i = some '[') :
    ∃ invert next out,
      i < next ∧
      scan ParserReleases.canonical im a policy s gate i = some (invert,out) ∧
      Follows s.state.input i next (s.state.input.toList.length+1) gate out := by
  let cls := im.norm.classes.sh.esc.cls
  let inverted := ClassLoop.negated ClassLoop.control s.state.input i
  let cursor := i + if inverted then 2 else 1
  have entered : ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i =
      some (inverted,cursor) := by
    rw [ClassRoute.controls_exact,ClassRoute.negate_exact]
  have start := ClassEntry.negation_progress im.norm.classes.sh.esc s i opening inverted cursor entered
  obtain ⟨full,ran,related⟩ := scan_projects im a policy s i
  rw [scan_at _ _ _ _ _ _ _ _ _ entered] at ran
  obtain ⟨scan,executed,_⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨found,live,_⟩ := ClassLiveWalk.limit_prefix im a policy s gate i _ false cursor 0
    Buffer.empty scan executed
  refine ⟨inverted,cursor,found,start.1,?_,?_⟩
  · rw [scan_at _ _ _ _ _ _ _ _ _ entered,live]
    rfl
  · exact ClassLoopProgress.walk_follows im a policy s gate i _ false cursor 0 Buffer.empty found start.2
      (by omega) ClassUnionStorage.ready_empty live

theorem final_cursor_ge {bound cursor fuel : Nat} {visits : List ClassFramesCore.Resumption}
    (reached : Progress bound cursor fuel visits) : cursor ≤ lastCursor cursor visits := by
  induction reached with
  | last i fuel => exact Nat.le_refl i
  | next row fuel later advanced fits _ ih =>
    exact advanced.le.trans ih

private theorem join_terminals (prefixTrace finishing : NestedFrames.Trace)
    (quiet : terminals prefixTrace = []) :
    terminals (prefixTrace.join finishing) = terminals finishing := by
  unfold terminals NestedFrames.Trace.join at *
  rw [List.filter_append,quiet,List.nil_append]

theorem returns_terminal (prog : Program) (decoded : ParserReleases.decode mir = some prog)
    (im : ClassCleanup.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (opening : nextChar s.state.input i = some '[') :
    ∃ answer trace event,
      enter prog im a policy s i = some (answer,trace) ∧
      terminals trace = [event] ∧
      event.routine = .characterClass ∧ event.pos = i ∧ event.pc ∈ exitSites ∧
      match answer with
      | .ok tree => i < tree.next ∧ tree.next ≤ s.state.input.toList.length
      | .error _ => True := by
  have canonical := (ParserReleases.decode_exact decoded).1
  subst prog
  rw [enter_bracket _ _ _ _ _ _ opening]
  obtain ⟨invert,next,out,started,ran,normal⟩ := scan_no_fallback im.base a policy s always i opening
  let cursor := lastCursor next out.unions
  have fromStart : i < cursor := started.trans_le (final_cursor_ge normal.forward)
  have ending := normal.ending
  change ClassLoopProgress.Terminal s.state.input i cursor always out.ending (terminals out.trace) at ending
  unfold run
  rw [ran]
  simp only [Bind.bind,Option.bind_some]
  cases selected : out.ending with
  | refused request =>
    rw [selected] at ending
    generalize terminals out.trace = term at ending
    cases ending with
    | refused _ reached stopped => contradiction
  | error err source =>
    rw [selected] at ending
    generalize done : terminals out.trace = term at ending
    cases ending with
    | failed _ _ pc drops site native =>
      refine ⟨.error err,out.trace,⟨.characterClass,i,pc,drops⟩,rfl,done,rfl,rfl,?_,trivial⟩
      simp only [ClassLoopProgress.errorSites,List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with rfl | rfl | rfl | rfl | rfl <;> simp [exitSites,ClassFramesCore.exitSites]
  | closed stop count acc =>
    rw [selected] at ending
    generalize returned : terminals out.trace = term at ending
    cases ending with
    | closed _ _ _ advance bracket bound shape =>
      obtain ⟨written,well⟩ := ClassFramesRows.publish_rows im.base policy.alphabet invert acc.rows shape
      let rows := if invert then RustCharsetAlphabet.complement policy.alphabet acc.rows
        else RustCharsetAlphabet.clipped policy.alphabet acc.rows
      let tree := tree s.state.input i stop rows well.2.1 well.2.separated
      let published : NestedFrames.Trace :=
        ⟨[⟨.characterClass,i,26,[(75,9)]⟩],
          [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator count⟩]⟩
      refine ⟨.ok tree,out.trace.join published,⟨.characterClass,i,26,[(75,9)]⟩,?_,?_,
        rfl,rfl,by simp [exitSites,ClassFramesCore.exitSites],?_,bound⟩
      · change NestedFrames.before out.trace
          (finish ParserReleases.canonical im.base policy s i stop count invert acc) = _
        rw [finish_return _ _ _ _ _ _ _ _ _ written well.2]
        rfl
      · rw [join_terminals _ _ returned]; rfl
      · change i < stop
        omega

theorem only_class (prog : Program) (decoded : ParserReleases.decode mir = some prog)
    (im : ClassCleanup.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (answer : NestedFrames.Answer) (trace : NestedFrames.Trace)
    (ran : run prog im a policy s i = some (answer,trace)) :
    ∀ e ∈ trace.returns, e.routine = .characterClass ∧ (e.pc ∈ exitSites ∨ e.pc = 66 ∨ e.pc = 70) := by
  rw [(ParserReleases.decode_exact decoded).1] at ran
  let old := ClassAllocationPrefix.entries ClassCleanup.canonical im.base.norm.classes.sh.esc policy s i
  obtain ⟨full,scanned,related⟩ := scan_projects im.base a policy s i
  change scan ParserReleases.canonical im.base a policy s always i = some (old.inverted,full) at scanned
  unfold run at ran
  rw [scanned] at ran
  simp only [Bind.bind,Option.bind_some] at ran
  have ending := related.ending
  change ClassLoopFrames.EndProject im.base a policy [] 0 old.scan full.ending at ending
  unfold ClassLoopFrames.EndProject at ending
  cases finished : old.scan.ending with
  | error fault =>
    rw [finished] at ending
    rw [ending] at ran
    cases Option.some.inj ran
    exact related.returns
  | ok stop =>
    rw [finished] at ending
    obtain ⟨acc,_,_,closed,shape,_⟩ := ending
    rw [closed] at ran
    obtain ⟨published,normal⟩ := ClassFramesRows.publish_rows im.base policy.alphabet old.inverted acc.rows shape
    change NestedFrames.before full.trace (finish ParserReleases.canonical im.base policy s i stop
      (0+old.scan.members.length) old.inverted acc) = _ at ran
    rw [finish_return _ _ _ _ _ _ _ _ _ published normal.2] at ran
    cases Option.some.inj ran
    intro event member
    change event ∈ full.trace.returns ++ [⟨.characterClass,i,26,[(75,9)]⟩] at member
    rcases List.mem_append.mp member with earlier | exit
    · exact related.returns event earlier
    · cases List.mem_singleton.mp exit
      exact ⟨rfl,Or.inl (by simp [exitSites,ClassFramesCore.exitSites])⟩

end RegexRel.SourceMatch.Trust.ClassFrames
