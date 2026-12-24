module

public import RegexRel.SourceMatch.Trust.ForwardMatch
public import RegexRel.SourceMatch.Trust.RunReportCuts

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RunReport

open LiveBuild (Plan)
open MatchRelA4Matches (Methods Result)
open RustNfaArena (Nfa)

def closureScratch (graph : Nfa) : List Allocation :=
  let n := graph.states.length
  [⟨.replayVisited,n⟩, ⟨.replayStack,8*n⟩, ⟨.replaySubset,8*n⟩]

def stepScratch (graph : Nfa) : List Allocation :=
  let n := graph.states.length
  [⟨.replaySeen,n⟩, ⟨.replayTargets,8*n⟩] ++ closureScratch graph

def replayLoop (p : IterationRoute.Program) (m : Methods) (g : Nfa) (slots : Nat)
    (bytes : ByteArray) (owners : List Allocation) : Nat → Nat → Nat → List Nat → Plan Cut Result
  | 0, _, _, _ => .done none
  | fuel + 1, offset, visits, ids =>
    match ScalarRoute.next bytes offset with
    | none => .done none
    | some poll =>
      let visits := visits + if poll.scalar.isSome then 1 else 0
      match (if poll.scalar.isSome then p.iterator.present else p.iterator.absent) with
      | 8 => .done ((IterationRoute.acceptExit m g visits ids).result)
      | 7 =>
        match poll.scalar with
        | none => .done none
        | some ch =>
          let live := if g.states.isEmpty then owners else ⟨.replaySubset,8*g.states.length⟩ :: owners
          reserve live (stepScratch g) fun _ =>
            match m.advance g slots ids ch with
            | none => .done none
            | some next =>
              match p.empty.select next.isEmpty with
              | 4 => replayLoop p m g slots bytes owners fuel poll.after visits next
              | 13 => .done ((IterationRoute.earlyExit p visits next).result)
              | _ => .done none
      | _ => .done none

theorem replay_loop_exact (p : IterationRoute.Program) (m : Methods) (g : Nfa)
    (slots : Nat) (bytes : ByteArray) (owners : List Allocation)
    (fuel off visits : Nat) (ids : List Nat) :
    (replayLoop p m g slots bytes owners fuel off visits ids).result =
      (ScalarRoute.loop p m g slots bytes fuel off visits ids).result := by
  induction fuel generalizing off visits ids with
  | zero => rfl
  | succ fuel ih =>
    rw [replayLoop, ScalarRoute.loop]
    cases read : ScalarRoute.next bytes off with
    | none => rfl
    | some poll =>
      simp only [IterationRoute.result_prepend]
      split
      · rename_i entered
        rw [entered]
        rfl
      · rename_i entered
        rw [entered]
        cases scalar : poll.scalar with
        | none => simp [Plan.result, IterationRoute.Path.result, Except.toOption]
        | some ch =>
          simp only [reserve_result, IterationRoute.result_prepend]
          cases moved : m.advance g slots ids ch with
          | none => rfl
          | some next =>
            simp only [IterationRoute.result_prepend]
            split
            · rename_i empty
              rw [empty]
              exact ih _ _ _
            · rename_i empty
              rw [empty]
              rfl
            · split <;> simp_all [Plan.result, IterationRoute.Path.result, Except.toOption]
      · split <;> simp_all [Plan.result, IterationRoute.Path.result, Except.toOption]

def replayResult (p : IterationRoute.Program) (m : Methods) (g : Nfa) (slots : Nat)
    (input : String) (owners : List Allocation) : Plan Cut Result :=
  reserve owners (closureScratch g) fun _ =>
    match m.start g slots with
    | none => .done none
    | some ids => replayLoop p m g slots input.toUTF8 owners (input.toUTF8.size + 1) 0 0 ids

theorem replay_result_exact (p : IterationRoute.Program) (m : Methods) (g : Nfa)
    (slots : Nat) (input : String) (owners : List Allocation) :
    (replayResult p m g slots input owners).result =
      (ScalarRoute.executeBytes p m g slots input.toUTF8).result := by
  rw [replayResult, reserve_result, ScalarRoute.executeBytes]
  cases m.start g slots with
  | none => rfl
  | some ids => exact replay_loop_exact _ _ _ _ _ _ _ _ _ ids

def replay (p : IterationRoute.Program) (m : Methods) (g : Nfa) (slots : Nat)
    (input : String) (owners : List Allocation) : Plan Cut Bool :=
  (replayResult p m g slots input owners).bind fun result =>
    .done (result.observe.map (·.exit.bit))

theorem replay_exact (p : IterationRoute.Program) (m : Methods) (g : Nfa)
    (slots : Nat) (input : String) (owners : List Allocation) :
    (replay p m g slots input owners).result =
      (((ScalarRoute.executeBytes p m g slots input.toUTF8).result.bind Result.observe).map (·.exit.bit)) := by
  simp only [replay, Plan.result_bind, replay_result_exact, Plan.result, Option.map_bind, Function.comp_apply]

end RegexRel.SourceMatch.Trust.RunReport
