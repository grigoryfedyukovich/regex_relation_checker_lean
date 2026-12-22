module

public import RegexRel.SourceMatch.ResidualStorage
public import RegexRel.MatchRelE2Ideal

/-! Survey the derivative worker's outer misses with the prepared key,
routed scalars, state cap and empty tables. The sweep permits every
clock poll and includes the charged miss that refuses a new state. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.DerivativeMissTrace

open RustResidualAlgebra (Reg)
open RustResidualMatch (Edge Good advance advances brzozowski keyAt)
open MatchRelE2 (attempted idealKeys)
open RustPublicParsedMatch (sourceWord)
open MatchRelD1MirInit (EdgeRep Live TwoMove Worker advanceTwoMaps advance_two_maps_exact
  advance_live_exact captured_initialize_rep edge_empty finishTwo walkTwo executeTwoMaps)
open MatchRelD1MirIntern (Rep)
open MatchRelD2MemoWalk (advance_with_exact)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirAntimirov (Config attempt_projects pollExpired)
open Residual (Certificate History State Result charge edge reg seed)
abbrev Miss := Reg × Scalar

def round (hash : MemoKey → UInt64) (cap : Nat) (s : State Reg) (memo : Memo) (c : Scalar) :=
  advanceTwoMaps .brzozowski reg.operations edge.operations
    (recursiveMemoWithConstructs hash) cap (charge s) c memo

def missAt (s : State Reg) (c : Scalar) : List Miss :=
  match edge.get s.outer (s.current,c) with
  | some _ => []
  | none => (s.store.states[s.current]?.map (fun key => (key,c))).toList

def following (move : Residual.Move Reg Memo) : Bool :=
  move.installed && ((move.after.store.states[move.after.current]?).any fun key => !brzozowski.dead key)

def sweep (hash : MemoKey → UInt64) (cap : Nat) :
    List Scalar → State Reg → Memo → List Miss
  | [], _, _ => []
  | c :: cs, s, memo =>
      missAt s c ++
        match round hash cap s memo c with
        | .ok move => if following move then sweep hash cap cs move.after move.memo else []
        | .error _ => []

def misses (hash : MemoKey → UInt64) (cap : Nat) (start : Reg) (input : String) :=
  sweep hash cap (sourceWord input) (seed .brzozowski reg start) []

theorem at_miss {s : State Reg} {key : Reg} {c : Scalar}
    (absent : edge.get s.outer (s.current,c) = none)
    (known : s.store.states[s.current]? = some key) :
    (key,c) ∈ missAt s c := by simp [missAt,absent,known]

private theorem finished_counts {s : State Reg} {a : Memo} {polls : Nat} {out : Result Reg Memo}
    (done : finishTwo brzozowski (Worker.brzozowski.loopImage) s a polls = .ok out) :
    out.live.generated = s.generated :=
  congrArg (fun state => state.generated) (Residual.finished (worker := .brzozowski) done).1

private theorem round_count {hash : MemoKey → UInt64} {cap : Nat} {s : State Reg} {memo : Memo}
    {c : Scalar} {move : Residual.Move Reg Memo} (stepped : round hash cap s memo c = .ok move) :
    move.after.generated = s.generated + 1 := by
  have act := (Residual.action_iff .brzozowski reg edge (recursiveMemoWithConstructs hash)
    cap s memo c move).mp stepped
  exact (History.cons act (.nil ..)).count

private theorem survey_covers (hash : MemoKey → UInt64) (cfg : Config) (samples : MatchSource.Samples)
    (word : List Scalar) (s : State Reg) (memo : Memo) (polls : Nat) (out : Result Reg Memo)
    (ran : walkTwo brzozowski .brzozowski reg.operations edge.operations
      (recursiveMemoWithConstructs hash) Worker.brzozowski.loopImage cfg samples word s memo polls = .ok out)
    (i : Nat) (charged : s.generated + i < out.live.generated) {t : State Reg} {a : Memo}
    (hist : History reg edge (recursiveMemoWithConstructs hash) cfg.cap s memo (word.take i) t a)
    {key : Reg} {c : Scalar} (letter : word[i]? = some c)
    (absent : edge.get t.outer (t.current,c) = none) (known : t.store.states[t.current]? = some key) :
    (key,c) ∈ sweep hash cfg.cap word s memo := by
  induction word generalizing s memo polls i t a with
  | nil => simp at letter
  | cons head tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at letter
      subst c
      simp only [List.take_zero] at hist
      cases hist
      rw [sweep]
      exact List.mem_append_left _ (at_miss absent known)
    | succ i =>
      simp only [List.take_succ_cons] at hist
      cases hist with
      | cons step after =>
        rename_i move
        have stepped := (Residual.action_iff .brzozowski reg edge (recursiveMemoWithConstructs hash)
          cfg.cap s memo head move).mpr step
        have roundEq : round hash cfg.cap s memo head = .ok move := stepped
        have counted := round_count roundEq
        rw [walkTwo] at ran
        split at ran
        · cases ran
          simp at charged
        · have one : Worker.brzozowski.loopImage.increment = 1 := rfl
          simp only [one] at ran
          split at ran
          · unfold charge at stepped
            simp only [stepped,Bind.bind,Except.bind] at ran
            rw [sweep,roundEq]
            apply List.mem_append_right
            cases installed : move.installed with
            | false =>
              simp only [installed,Bool.false_eq_true,ite_false,Pure.pure,Except.pure] at ran
              cases ran
              change s.generated + (i + 1) < move.after.generated at charged
              omega
            | true =>
              simp only [installed,ite_true] at ran
              split at ran
              · cases ran
              next target arrived =>
                split at ran
                · have same := finished_counts ran
                  omega
                next live =>
                  have alive : brzozowski.dead target = false := by
                    have trueDead : Worker.brzozowski.loopImage.deadWhen = true := rfl
                    simp only [trueDead,beq_true] at live
                    exact Bool.eq_false_iff.mpr live
                  simp only [following,installed,arrived,Option.any,alive,Bool.not_false,
                    Bool.and_self,ite_true]
                  exact ih _ _ _ ran i (by omega) after (by simpa using letter) absent known
          · cases ran

theorem covered {hash : MemoKey → UInt64} {cfg : Config} {samples : MatchSource.Samples}
    {start : Reg} {input : String} {limit : Nat} {out : Result Reg Memo}
    (cert : Certificate .brzozowski reg edge (Residual.derivativeRule hash) start input cfg samples limit out)
    {i : Nat} (charged : i < out.live.generated) {s : State Reg} {memo : Memo}
    (history : History reg edge (recursiveMemoWithConstructs hash) cfg.cap (seed .brzozowski reg start)
      [] ((sourceWord input).take i) s memo)
    {c : Scalar} {key : Reg} (letter : ((sourceWord input).take out.live.generated)[i]? = some c)
    (absent : edge.get s.outer (s.current,c) = none) (known : s.store.states[s.current]? = some key) :
    (key,c) ∈ misses hash cfg.cap start input := by
  have ran := cert.ran
  unfold executeTwoMaps at ran
  have initial : (seed .brzozowski reg start).generated = 0 := by rw [Residual.seed_eq]
  have scalar : (sourceWord input)[i]? = some c := by
    simpa only [List.getElem?_take,ite_eq_left charged] using letter
  apply survey_covers hash cfg samples (sourceWord input) (seed .brzozowski reg start) [] 0 out
    ran i (by rw [initial,Nat.zero_add]; exact charged) history scalar absent known

private theorem follows_step {hash : MemoKey → UInt64} {cap : Nat}
    {s : State Reg} {memo : Memo} {edges : List Edge} {c : Scalar} {start : Reg}
    {move : Residual.Move Reg Memo}
    (ran : round hash cap s memo c = .ok move) (continues : following move = true)
    (inner : Rep reg.operations s.store) (outer : EdgeRep edge.operations s.outer edges)
    (good : Good brzozowski (s.project edges).model)
    (known : keyAt (s.project edges).model s.current = some start)
    (valid : (recursiveMemoWithConstructs hash).Valid memo) :
    ∃ nextEdges,
      Rep reg.operations move.after.store ∧ EdgeRep edge.operations move.after.outer nextEdges ∧
      Good brzozowski (move.after.project nextEdges).model ∧
      keyAt (move.after.project nextEdges).model move.after.current = some (brzozowski.step start c) ∧
      (recursiveMemoWithConstructs hash).Valid move.memo ∧
      brzozowski.dead (brzozowski.step start c) = false := by
  let ops := recursiveMemoWithConstructs hash
  unfold round at ran
  have projected := advance_two_maps_exact .brzozowski reg.operations edge.operations edge.laws ops
    cap (charge s) edges c memo outer
  rw [show advanceTwoMaps .brzozowski reg.operations edge.operations ops cap (charge s) c memo = .ok move from ran] at projected
  obtain ⟨nextEdges,lastEdge,someMove⟩ := projected
  let live := (charge s).project edges
  have aligned := advance_live_exact .brzozowski reg.operations reg.laws ops cap live c memo inner
  have stepModel := aligned.1
  rw [someMove] at stepModel
  have attempt := attempt_projects ops cap live.model c memo start known
  have matching := Except.ok.inj (stepModel.trans attempt)
  have effect := advance_with_exact ops cap live.model c memo valid
  simp only [following,Bool.and_eq_true] at continues
  have installed : move.installed = true := continues.1
  change ((if move.installed then some (move.after.project nextEdges).model else none),move.memo) =
    _ at matching
  simp only [installed,ite_true] at matching
  have model := (congrArg Prod.fst matching).trans effect.1
  have memoEq := congrArg Prod.snd matching
  obtain ⟨nextGood,nextKey,_,_⟩ := (advances brzozowski cap live.model start c good known).2 _ model.symm
  have dead := continues.2
  change (move.after.store.states[move.after.current]?.any
    fun key => !brzozowski.dead key) = true at dead
  change move.after.store.states[move.after.current]? = some (brzozowski.step start c) at nextKey
  rw [nextKey] at dead
  have memoValid : ops.Valid move.memo := by
    change move.memo = _ at memoEq
    rw [memoEq]
    exact effect.2
  exact ⟨nextEdges,(aligned.2 _ someMove).1,lastEdge,nextGood,nextKey,memoValid,by simpa using dead⟩

private theorem sweep_domain (hash : MemoKey → UInt64) (cap : Nat) (word : List Scalar)
    {s : State Reg} {memo : Memo} {edges : List Edge} {start : Reg}
    (inner : Rep reg.operations s.store) (outer : EdgeRep edge.operations s.outer edges)
    (good : Good brzozowski (s.project edges).model)
    (known : keyAt (s.project edges).model s.current = some start)
    (valid : (recursiveMemoWithConstructs hash).Valid memo) {key : Reg} {c : Scalar}
    (miss : (key,c) ∈ sweep hash cap word s memo) :
    key ∈ idealKeys brzozowski start word ∧ c ∈ attempted brzozowski start word := by
  induction word generalizing s memo edges start with
  | nil => simp [sweep] at miss
  | cons head tail ih =>
    rw [sweep,List.mem_append] at miss
    rcases miss with first | later
    · unfold missAt at first
      split at first
      · simp at first
      · change s.store.states[s.current]? = some start at known
        simp only [known,Option.map_some,Option.toList_some,List.mem_singleton,Prod.mk.injEq] at first
        obtain ⟨rfl,rfl⟩ := first
        simp [MatchRelE2.attempted_cons,attempted]
    · split at later
      next moved move =>
        split at later
        next goes =>
          obtain ⟨_,inner',outer',good',known',valid',alive⟩ :=
            follows_step move goes inner outer good known valid
          obtain ⟨oldKey,oldScalar⟩ := ih inner' outer' good' known' valid' later
          simp [MatchRelE2.attempted_cons,attempted,alive,oldKey,oldScalar]
        · simp at later
      · simp at later

/-- Each surveyed pair is included in the old ideal domain, even when
collision and cap decisions are made by the concrete tables. -/
theorem domain {hash : MemoKey → UInt64} {cap : Nat} {start : Reg} {input : String}
    {key : Reg} {c : Scalar} (miss : (key,c) ∈ misses hash cap start input) :
    key ∈ idealKeys brzozowski start (sourceWord input) ∧
    c ∈ attempted brzozowski start (sourceWord input) := by
  let initial := seed .brzozowski reg start
  have inner : Rep reg.operations initial.store :=
    (captured_initialize_rep .brzozowski reg.operations reg.laws #[] reg.empty
      (fun a => [a]) (fun _ => rfl) start).2
  have outer : EdgeRep edge.operations initial.outer [] := edge_empty edge.operations #[] edge.empty
  have good : Good brzozowski (initial.project []).model := RustResidualMatch.start_good _ _
  have valid : (recursiveMemoWithConstructs hash).Valid [] := by
    intro row no
    cases no
  exact sweep_domain hash cap (sourceWord input) inner outer good rfl valid miss

end RegexRel.SourceMatch.Resource.DerivativeMissTrace
