module
public import RegexRel.SourceMatch.Trust.BranchFrames
public import RegexRel.SourceMatch.Trust.ClassFramesProgress
public import RegexRel.SourceMatch.Trust.NestedAtom
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchClassCalls
open ParserFrames (Image Event)
open ParserReleases (canonical)
open NestedFrames (Trace Answer)
open BranchTrace
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserRecursive (nextChar)
variable {mir : String}

theorem terminal_rows (trace : Trace) (valid : ∀ e ∈ trace.returns,
    e.routine = .characterClass ∧ (e.pc ∈ ClassFrames.exitSites ∨ e.pc = 66 ∨ e.pc = 70)) :
    trace.returns.filter BranchCallKeys.terminal = ClassLoopProgress.terminals trace := by
  unfold ClassLoopProgress.terminals
  apply List.filter_congr
  intro e he
  obtain ⟨kind,pc⟩ := valid e he
  simp [ClassFrames.exitSites,ClassFramesCore.exitSites] at pc
  rcases pc with (pc|pc|pc|pc|pc|pc)|pc|pc <;>
    simp [kind,pc,BranchCallKeys.terminal,ClassFrames.exitSites,ClassFramesCore.exitSites]

theorem identity (decoded : ParserReleases.decode mir = some canonical)
    (cl : ClassCleanup.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (opening : nextChar s.state.input i = some '[')
    (answer : Answer) (log : Trace)
    (ran : ClassFrames.run canonical cl a p s i = some (answer,log)) :
    Region (5*i+4) (5*i+5) 0 answer log := by
  obtain ⟨o,t,e,ret,rows,kind,pos,_,frontier⟩ :=
    ClassFrames.returns_terminal canonical decoded cl a p s i opening
  rw [ClassFrames.enter_bracket _ _ _ _ _ _ opening,ran] at ret
  cases ret
  have valid := ClassFrames.only_class canonical decoded cl a p s i _ _ ran
  have keys : ReleaseOrigins.keys log.returns = [(.characterClass,i)] := by
    rw [ReleaseOrigins.keys,terminal_rows log valid,rows]
    simp [FrameOwnership.key,kind,pos]
  refine ⟨fun v h => clean_other v (by rw [(valid v h).1]; decide),?_,?_,?_,?_⟩
  · simp [keys]
  · rw [keys]
    intro k hk
    cases List.mem_singleton.mp hk
    exact .inl rfl
  · intro tree hit
    subst answer
    have f : i < tree.next := frontier.1
    omega
  · intro tree hit k hk
    subst answer
    have f : i < tree.next := frontier.1
    rw [keys] at hk
    cases List.mem_singleton.mp hk
    change 5*i+4 < _
    omega

theorem forwarded (decoded : ParserReleases.decode mir = some canonical) (im : Image mir)
    (cl : ClassCleanup.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (opening : nextChar s.state.input i = some '[') :
    AtomOK i (NestedFrames.classCall canonical im i (ClassFrames.run canonical cl a p s i)) := by
  unfold NestedFrames.classCall
  rcases ran : ClassFrames.run canonical cl a p s i with _|⟨answer,log⟩
  · exact absent
  · have old := identity decoded cl a p s i opening answer log ran
    simp only [Bind.bind,Option.bind_some,(LeafFrames.cursor im).lexical.parser.expected]
    apply after (r' := 5*i+3) (l' := 5*i+4) old (by omega) le_rfl (by omega) rfl (by simp [Clean])
    · exact fun t h => ⟨t,h,le_rfl⟩
    · exact fun _ _ => trivial
end RegexRel.SourceMatch.Trust.BranchClassCalls
