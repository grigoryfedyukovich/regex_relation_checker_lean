module

public import RegexRel.SourceMatch.TimedBody

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open MatchRelC3Seen (Calls Laws LiveRunning LiveExecution)
open MatchRelC3Timed (Invocation expected)
open MatchSource (nanos clock)
open RustNfaMatch (Key Stop Position Report)
open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)

inductive Shape : List Action → Stop → Prop
  | done (ns b) : Shape [.done ns b] (.decided b)
  | timeout (ch p t) : Shape [.timeout ch p t] .timeout
  | limit (ch next p t) : Shape [.limit ch next p t] (.stateLimit next)
  | pass (ch next fresh p) {tail stop} (rest : Shape tail stop) :
      Shape (.pass ch next fresh p :: tail) stop

theorem Shape.path {trace : List Action} {stop : Stop} (h : Shape trace stop) :
    ∃ rest, trace.flatMap Action.blocks ++ [49] = 9 :: rest ∧ follows (9 :: rest) = true := by
  induction h with
  | done ns b =>
    cases b
    · exact ⟨_, rfl, action_edges (.done ns false)⟩
    · exact ⟨_, rfl, action_edges (.done ns true)⟩
  | timeout ch p t => exact ⟨_, rfl, action_edges (.timeout ch p t)⟩
  | limit ch next p t => exact ⟨_, rfl, action_edges (.limit ch next p t)⟩
  | @pass ch next fresh p tail stop h ih =>
    obtain ⟨rest, eq, followsTail⟩ := ih
    rw [List.flatMap_cons, List.append_assoc, eq]
    have walk := follows_join (Action.blocks (.pass ch next fresh p)) rest 9
      (action_edges (.pass ch next fresh p)) followsTail
    cases fresh <;> exact ⟨_, rfl, walk⟩

theorem Shape.control_flow {trace : List Action} {stop : Stop} (h : Shape trace stop) :
    follows (blocks trace) = true := by
  obtain ⟨rest, eq, followsTail⟩ := h.path
  rw [blocks, List.append_assoc, eq]
  exact follows_join _ rest 9 entry_edges followsTail

def observed (x : Invocation) (i last : Nat) : List Read :=
  (List.range' i (last - i)).map (fun j => .poll (nanos x.samples j)) ++
    [.terminal (nanos x.samples last)]

theorem observed_next (x : Invocation) {i last : Nat} (lt : i < last) :
    observed x i last = .poll (nanos x.samples i) :: observed x (i + 1) last := by
  unfold observed
  rw [show last - i = last - (i + 1) + 1 by omega]
  rfl

variable {T : Type} {seen : Calls T}

structure Correct (laws : Laws seen) (x : Invocation) (i : Nat) (r : Report) (out : Output T) : Prop where
  valid : laws.valid out.live.state.seen
  project : out.live.project laws = expected x r (clock x.samples r.polls)
  offset : out.offset = currentOffset x.subject r.polls
  polls : i ≤ r.polls
  transitions : i ≤ r.transitions
  inputs : out.trace.filterMap Action.taken = ((sourceWord x.subject).drop i).take (r.polls - i)
  steps : (out.trace.filterMap Action.stepped).length = r.transitions - i
  reads : out.trace.flatMap Action.reads = observed x i r.polls
  path : Shape out.trace r.stop

theorem Correct.pass {laws : Laws seen} {x : Invocation} {i : Nat} {r : Report} {out : Output T}
    {ch : Scalar} {tail : List Scalar} (word : (sourceWord x.subject).drop i = ch :: tail)
    (next : Key) (fresh : Bool) (h : Correct laws x (i+1) r out) :
    Correct laws x i r (out.prepend (.pass ch next fresh (nanos x.samples i))) := by
  have polled := h.polls
  have generated := h.transitions
  refine ⟨h.valid, h.project, h.offset, by omega, by omega, ?_, ?_, ?_, .pass _ _ _ _ h.path⟩
  · have tailEq : (sourceWord x.subject).drop (i + 1) = tail := by
      rw [← List.drop_drop, word]
      rfl
    simp only [Output.prepend, List.filterMap_cons, Action.taken, h.inputs, tailEq, word,
      show r.polls - i = r.polls - (i + 1) + 1 by omega, List.take_succ_cons]
  · simp only [Output.prepend, List.filterMap_cons, Action.stepped, List.length_cons, h.steps]
    omega
  · rw [observed_next x polled]
    simp only [Output.prepend, List.flatMap_cons, Action.reads, h.reads, List.singleton_append]

end RegexRel.SourceMatch.Timed
