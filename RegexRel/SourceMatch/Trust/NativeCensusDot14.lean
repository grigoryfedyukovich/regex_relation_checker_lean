module

public import RegexRel.SourceMatch.Trust.NativeCensusDotReturn14
public import RegexRel.SourceMatch.Trust.NativeDotDispatch14

/-! The paid dot dispatcher preserves a complete vector census from the
incoming caller heap. A refused growth still owns the operands and empty
destination. The returned expression owns only the result among the new
allocations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCensusDot14

open NativeAtomDot14 (Caller Image Paid ValidCaller debit draw frontier)
open NativeCensusRegistry14 (Exact)
open NativeDomainOwners14 (State)
open NativeDotDispatch14 (Output)
open NativeDotGrowth14 (Prepared)
open NativeLoan14 (Place)

theorem prefix_valid {s : State} {kept : List Place} {limit mode p before}
    (exactly : Exact s.owners kept) (registry : NativeRegistry14.Valid s.owners)
    (cut : NativeDotCaller14.Prefix s kept limit mode p before) :
    NativeCensus14.Valid p.growth.bytes p.memory
      (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept)
      (NativeSuffix14.data (NativeDotCaller14.dest limit mode)) := by
  obtain ⟨prepared, _⟩ := NativeCensusDotInput14.entered exactly registry cut.entered
  exact ⟨cut.plan.ready.heap, cut.plan.fence, prepared⟩

theorem caller_returned {s : State} {kept limit mode funds remaining ret}
    (exactly : Exact s.owners kept) (registry : NativeRegistry14.Valid s.owners)
    (ran : NativeDotCaller14.run s kept limit mode funds = some (.returned remaining ret)) :
    Exact ret.state.owners (ret.result :: kept) := by
  unfold NativeDotCaller14.run at ran
  obtain ⟨p, prepared, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · contradiction
  · cases ran
  · obtain ⟨_, returned, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact NativeCensusDotReturn14.returned (NativeCensusDotInput14.entered exactly registry prepared).1
      returned

theorem early_returned {s : State} {kept layout single dest mode ret}
    (exactly : Exact s.owners kept)
    (ran : NativeEarlyDot14.run s layout single dest mode true = some ret) :
    Exact ret.state.owners (ret.result :: kept) := by
  unfold NativeEarlyDot14.run at ran
  obtain ⟨⟨after, d⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
  simp only [NativeDotSkip14.move_exact, ite_true, Option.bind_some, Bind.bind] at ran
  obtain ⟨state, _, _, atResult⟩ := NativeDomainOwners14.finish_spec ran
  have same : d = ret.result := by
    rw [(NativeDotSkip14.frame_exact d).1] at atResult
    cases atResult
    rfl
  rw [state, ← same]
  exact (NativeCensusDotInput14.domain exactly made).1

theorem draw_returned {c : Caller} {kept mode skip funds remaining ret}
    (same : kept = c.kept) (exactly : Exact c.u.owners kept)
    (registry : NativeRegistry14.Valid c.u.owners)
    (ran : draw c mode skip funds = some (.returned remaining ret)) :
    Exact ret.state.owners (ret.result :: kept) := by
  subst kept
  cases skip with
  | false => exact caller_returned exactly registry ran
  | true =>
    unfold draw at ran
    simp only [ite_true] at ran
    obtain ⟨out, done, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact early_returned exactly done

/-- Preserve the same complete census at the expression dispatcher as at the
callee return, since the continuation only moves the owner through stack slots. -/
theorem dispatch_returned {im : Image raw manifest} {r cell c funds mode skip lo hi bumped
    remaining ret stack next}
    (exactly : Exact c.u.owners c.kept) (registry : NativeRegistry14.Valid c.u.owners)
    (routed : NativeDotDispatch14.enter im r cell = some ⟨bumped, mode, skip, lo, hi⟩)
    (ran : NativeDotDispatch14.run im r cell c funds = some (.done bumped remaining ret stack next)) :
    Exact ret.state.owners (ret.result :: c.kept) := by
  unfold NativeDotDispatch14.run at ran
  rw [routed] at ran
  simp only [Option.bind_some, Bind.bind] at ran
  obtain ⟨out, drawn, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases out with
  | denied => cases ran
  | returned _ _ =>
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact draw_returned rfl exactly registry drawn

open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open NativeClassScan14 (InputCell)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

variable {im : Image raw manifest} {r : Ref} {cell : InputCell} {s : Cursor Policy}
  {c : Caller} {funds : Nat}

/-- A single checked dot atom carries all allocated Vec headers through
the typed cursor bump, the refusal cut or the expression move at bb71. -/
theorem execution (valid : ValidCaller c) (exactly : Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek s.input s.pos = some e) (dot : e.character = '.')
    (space : frontier c.limit s.config.alphabet s.config.dotMatchesNewline < 2^63) :
    read (updated cell s) r = some {s with pos := s.pos + 1} ∧
    ((∃ p before, NativeDotCaller14.Prefix c.u c.kept c.limit s.config.alphabet p before ∧
      NativeDotDispatch14.run im r cell c funds = some (.denied (updated cell s) 32 p) ∧
      p.pay funds = ⟨p.growth, funds, 0, some (.denied 32)⟩ ∧
      NativeCensus14.Valid p.growth.bytes p.memory (p.result :: p.leftLoan.place ::
        p.rightLoan.place :: c.kept) (NativeSuffix14.data (NativeDotCaller14.dest c.limit s.config.alphabet))) ∨
    (∃ ret stack, NativeDotDispatch14.run im r cell c funds = some (.done (updated cell s)
      (funds - debit s.config.dotMatchesNewline) ret stack 71) ∧
      Paid c s.config.alphabet s.config.dotMatchesNewline ret ∧
      NativeCensus14.Valid ret.state.bytes ret.state.owners (ret.result :: c.kept)
        (frontier c.limit s.config.alphabet s.config.dotMatchesNewline) ∧
      stack c.f.base = .initialized (.ok ret.result (currentOffset s.input s.pos)
        (currentOffset s.input (s.pos + 1))))) := by
  obtain ⟨_, after, outcome⟩ := NativeDotDispatch14.execution im r cell s c funds
    valid live exclusive related width found dot space
  refine ⟨after, ?_⟩
  rcases outcome with denied | returned
  · obtain ⟨_, _, p, before, entered, ran, stopped⟩ := denied
    exact Or.inl ⟨p, before, entered, ran, stopped, prefix_valid exactly valid.heap.registry entered⟩
  · obtain ⟨_, ret, stack, ran, paid, atResult, _, _⟩ := returned
    obtain ⟨routed, _, _, _⟩ := NativeDotDispatch14.inputs im r cell s live exclusive related width found dot
    have current := dispatch_returned exactly valid.heap.registry routed ran
    exact Or.inr ⟨ret, stack, ran, paid, ⟨paid.heap, paid.fence, current⟩, atResult⟩

end RegexRel.SourceMatch.Trust.NativeCensusDot14
