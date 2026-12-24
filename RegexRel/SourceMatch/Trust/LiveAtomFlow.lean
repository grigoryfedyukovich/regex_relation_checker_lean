module
public import RegexRel.SourceMatch.Trust.LiveFlow
public import RegexRel.SourceMatch.Trust.LiveAtom

/-! Direct class calls record the current position. A group starts its
child after the opening delimiter and returns past the child's last read. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open MatchRelB2MirEndpoint (defaultAddress)
open LeafFrames (cursor selector)
open RustParserRecursive (Parsed nextChar)
variable {mir : String}

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem leaf_bounds (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf)
    (correct : LeafOK c n leaf) (stack : Stack) (i : Nat) (base : Parsed) (log : NestedFrames.Trace)
    (ran : (leaf stack i).journal.output = .ok (some (.ok base,log))) :
    i < base.next ∧ base.next ≤ c.s.state.input.toList.length ∧
      base.expr.span = RustParserStream.sourceSpan c.s.state.input i base.next := by
  have er : (leaf stack i).erase.output = .ok (some (.ok base,log)) := by
    unfold Step.erase Journal.Receipt.erase
    rw [ran]; rfl
  rw [correct,spec,ClassLiveReceipt.follow_find] at er
  have result : (native c n).leaf i = some (.ok base,log) := by
    split at er
    · contradiction
    · exact Except.ok.inj er
  exact BranchSpanJoins.base_positions c.image.base defaultAddress c.p c.s n i base
    (NativeVectorFrames.native_leaf_value c.decoded c.image c.im.base c.same defaultAddress
      c.p c.s _ (ScopedProjection.handler_projects c.decoded c.image c.im c.same c.p c.s)
      n i base log result)

private theorem group_flow (c : ScopedFrames.Context mir) (alt : Leaf) (ih : LeafFlow alt)
    (stack : Stack) (i : Nat)
    (bound : ∀ t log, (group c alt stack i).journal.output = .ok (some (.ok t,log)) → i < t.next) :
    Flow i (group c alt stack i) := by
  unfold group at bound ⊢
  split
  · rename_i hit
    apply Flow.weaken (j := i+1) _ (Nat.le_succ _)
    apply (ih stack (i+1)).bind
    · simp only [NestedFrames.group,hit,Bind.bind,Option.bind_none]
      exact Closed.none
    · intro e log
      apply Closed.pure
      intro t trace got
      have edge : Parser.branchTarget (selector c.image).child "1" = some 34 := by
        rw [LeafFrames.selector_exact]; rfl
      simp only [NestedFrames.group,hit,Bind.bind,Option.bind_some,edge,ite_true,
        (ParserReleases.decode_exact c.decoded).1] at got
      change (some (.error e,_) : NestedFrames.Attempt) = some (.ok t,trace) at got
      cases got
    · intro child log
      apply Flow.pure
      intro t trace got
      have edge : Parser.branchTarget (selector c.image).child "0" = some 33 := by
        rw [LeafFrames.selector_exact]; rfl
      simp only [NestedFrames.group,hit,Bind.bind,Option.bind_some,edge,ite_true,
        (ParserReleases.decode_exact c.decoded).1] at got
      rw [NestedFrames.groupEnd,LeafFrames.selector_exact,Atom.group_end_exact,ParserSites.groupEnd] at got
      by_cases close : nextChar c.s.state.input child.next = some ')'
      · rw [ite_eq_left close] at got
        change (some (.ok (⟨_,child.next+1⟩ : Parsed),_) : NestedFrames.Attempt) = some (.ok t,trace) at got
        cases got
        exact Nat.le_succ _
      · rw [ite_eq_right close] at got
        dsimp only at got
        rw [FaultReturn.before_default_exact] at got
        simp only [Bind.bind,Option.bind_some] at got
        cases h : RustParserStream.peek c.s.state.input child.next <;> rw [h] at got <;>
          (change (some (.error _,_) : NestedFrames.Attempt) = some (.ok t,trace) at got
           cases got)
  · rename_i miss
    rw [ite_eq_right miss] at bound
    exact Flow.empty rfl fun t log h => (bound t log h).le

theorem atom_flow (c : ScopedFrames.Context mir) (n : Nat) (alt : Leaf) (ih : LeafFlow alt)
    (correct : LeafOK c (n+1) (atom c alt)) : LeafFlow (atom c alt) := by
  intro stack i
  have bound := leaf_bounds c (n+1) (atom c alt) correct stack i
  unfold atom at bound ⊢
  cases row : CursorRoute.bump (cursor c.image).program {c.s.state with pos := i} with
  | none => exact Flow.none _
  | some row' =>
    rw [row] at bound
    rcases row' with ⟨_|e,next,trace⟩
    · exact Flow.empty rfl fun t log h => (bound t log h).1.le
    · dsimp only at bound ⊢
      rw [ite_eq_left (LeafFrames.start_edge c.image)] at bound ⊢
      by_cases cls : (selector c.image).select.target e.character = 16
      · rw [ite_eq_left cls] at bound ⊢
        refine ⟨by simp,by simp,fun t log h => ⟨(bound t log h).1.le,?_⟩⟩
        simpa using (bound t log h).1
      · rw [ite_eq_right cls] at bound ⊢
        split
        · rename_i sub
          rw [ite_eq_left sub] at bound
          exact group_flow c alt ih stack i fun t log h => (bound t log h).1
        · rename_i plain
          rw [ite_eq_right plain] at bound
          exact Flow.empty rfl fun t log h => (bound t log h).1.le

end RegexRel.SourceMatch.Trust.Live
