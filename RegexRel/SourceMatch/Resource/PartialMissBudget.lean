module

public import RegexRel.SourceMatch.Resource.DerivativePathBudget

/-! The clock-free Antimirov sweep records the survivor set at each reached
outer miss. Both maps and the private term memo follow the selected worker.
A refusing transition still pays for its resolver. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.PartialMissBudget

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open MatchRelD1MirInit (Worker advanceTwoMaps finishTwo walkTwo executeTwoMaps)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirRawConstruct (inspectedMemo inspectedModel)
open MatchRelD3MirAntimirov (Config)
open Residual (Certificate History State Result charge edge form seed)
open DerivativePathBudget (peak peak_bound peak_member)
open ResidualBudget (collected regFrames)
open ResidentScratch (grouped)
open ResidualLayout (inputBytes)

def round (hash : TermKey → UInt64) (cap : Nat) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :=
  advanceTwoMaps .antimirov form.operations edge.operations
    (inspectedMemo hash) cap (charge s) c memo

def missAt (hash : TermKey → UInt64) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    List (List Reg) :=
  match edge.get s.outer (s.current,c) with
  | some _ => []
  | none => (s.store.states[s.current]?.map fun key => collected (grouped hash c key memo)).toList

def following (move : Residual.Move NormalForm FormMemo) : Bool :=
  move.installed && ((move.after.store.states[move.after.current]?).any fun key => !inspectedModel.dead key)

def sweep (hash : TermKey → UInt64) (cap : Nat) :
    List Scalar → State NormalForm → FormMemo → List (List Reg)
  | [], _, _ => []
  | c :: cs, s, memo =>
      missAt hash s memo c ++
        match round hash cap s memo c with
        | .ok move => if following move then sweep hash cap cs move.after move.memo else []
        | .error _ => []

def misses (hash : TermKey → UInt64) (cap : Nat) (start : NormalForm) (input : String) :=
  sweep hash cap (sourceWord input) (seed .antimirov form start) []

private theorem at_miss {hash : TermKey → UInt64} {s : State NormalForm} {memo : FormMemo} {key : NormalForm} {c : Scalar}
    (absent : edge.get s.outer (s.current,c) = none)
    (known : s.store.states[s.current]? = some key) :
    collected (grouped hash c key memo) ∈ missAt hash s memo c := by simp [missAt,absent,known]

private theorem finished_counts {s : State NormalForm} {a : FormMemo} {polls : Nat} {out : Result NormalForm FormMemo}
    (done : finishTwo inspectedModel (Worker.antimirov.loopImage) s a polls = .ok out) :
    out.live.generated = s.generated :=
  congrArg (fun state => state.generated) (Residual.finished (worker := .antimirov) done).1

private theorem round_count {hash : TermKey → UInt64} {cap : Nat} {s : State NormalForm} {memo : FormMemo}
    {c : Scalar} {move : Residual.Move NormalForm FormMemo} (stepped : round hash cap s memo c = .ok move) :
    move.after.generated = s.generated + 1 := by
  have act := (Residual.action_iff .antimirov form edge (inspectedMemo hash)
    cap s memo c move).mp stepped
  exact (History.cons act (.nil ..)).count

private theorem survey_covers (hash : TermKey → UInt64) (cfg : Config) (samples : MatchSource.Samples)
    (word : List Scalar) (s : State NormalForm) (memo : FormMemo) (polls : Nat) (out : Result NormalForm FormMemo)
    (ran : walkTwo inspectedModel .antimirov form.operations edge.operations
      (inspectedMemo hash) Worker.antimirov.loopImage cfg samples word s memo polls = .ok out)
    (i : Nat) (charged : s.generated + i < out.live.generated) {t : State NormalForm} {a : FormMemo}
    (hist : History form edge (inspectedMemo hash) cfg.cap s memo (word.take i) t a)
    {key : NormalForm} {c : Scalar} (letter : word[i]? = some c)
    (absent : edge.get t.outer (t.current,c) = none) (known : t.store.states[t.current]? = some key) :
    collected (grouped hash c key a) ∈ sweep hash cfg.cap word s memo := by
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
        have stepped := (Residual.action_iff .antimirov form edge (inspectedMemo hash)
          cfg.cap s memo head move).mpr step
        have roundEq : round hash cfg.cap s memo head = .ok move := stepped
        have counted := round_count roundEq
        rw [walkTwo] at ran
        split at ran
        · cases ran
          simp at charged
        · have one : Worker.antimirov.loopImage.increment = 1 := rfl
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
                  have alive : inspectedModel.dead target = false := by
                    have trueDead : Worker.antimirov.loopImage.deadWhen = true := rfl
                    simp only [trueDead,beq_true] at live
                    exact Bool.eq_false_iff.mpr live
                  simp only [following,installed,arrived,Option.any,alive,Bool.not_false,
                    Bool.and_self,ite_true]
                  exact ih _ _ _ ran i (by omega) after (by simpa using letter) absent known
          · cases ran

theorem covered {hash : TermKey → UInt64} {cfg : Config} {samples : MatchSource.Samples}
    {start : NormalForm} {input : String} {limit : Nat} {out : Result NormalForm FormMemo}
    (cert : Certificate .antimirov form edge (Residual.formRule hash) start input cfg samples limit out)
    {i : Nat} (charged : i < out.live.generated) {s : State NormalForm} {memo : FormMemo}
    (history : History form edge (inspectedMemo hash) cfg.cap (seed .antimirov form start)
      [] ((sourceWord input).take i) s memo)
    {c : Scalar} {key : NormalForm} (letter : ((sourceWord input).take out.live.generated)[i]? = some c)
    (absent : edge.get s.outer (s.current,c) = none) (known : s.store.states[s.current]? = some key) :
    collected (grouped hash c key memo) ∈ misses hash cfg.cap start input := by
  have ran := cert.ran
  unfold executeTwoMaps at ran
  have initial : (seed .antimirov form start).generated = 0 := by rw [Residual.seed_eq]
  have scalar : (sourceWord input)[i]? = some c := by
    simpa only [List.getElem?_take,ite_eq_left charged] using letter
  apply survey_covers hash cfg samples (sourceWord input) (seed .antimirov form start) [] 0 out
    ran i (by rw [initial,Nat.zero_add]; exact charged) history scalar absent known

def padding (n : Nat) := inputBytes (ResidualDrain.collectCapacity n - n)

def heapExtra (calls : List (List Reg)) := peak calls fun owners => padding owners.length

def depth (owners : List Reg) :=
  peak owners fun left => peak owners (regFrames left)

def sortCost (r : ResidualCheck.Rates) (owners : List Reg) :=
  ResidualWorkspace.sortStack r owners.length (depth owners)

def stackPeak (r : ResidualCheck.Rates) (calls : List (List Reg)) := peak calls (sortCost r)

theorem heap_extra_le_floor (calls : List (List Reg)) :
    heapExtra calls ≤ ResidualDrain.floorPadding := by
  apply peak_bound
  intro owners _
  have cap := ResidualDrain.capacity_padding owners.length
  simp only [padding,inputBytes,ResidualDrain.floorPadding,
    show MatchRelD1MirResidualLayouts.regStride = 8 from rfl] at cap ⊢
  omega

theorem pad_member {calls : List (List Reg)} {owners : List Reg}
    (member : owners ∈ calls) {entries : List Reg} (order : entries.Perm owners) :
    padding entries.length ≤ heapExtra calls := by
  rw [order.length_eq]
  exact peak_member (price := fun set => padding set.length) member

theorem sort_member (r : ResidualCheck.Rates) {calls : List (List Reg)} {owners : List Reg}
    (member : owners ∈ calls) {entries : List Reg} (order : entries.Perm owners) :
    ResidualWorkspace.sortStack r entries.length 0 ≤ stackPeak r calls ∧
    ∀ left ∈ entries, ∀ right ∈ entries,
      ResidualWorkspace.sortStack r entries.length (regFrames left right) ≤ stackPeak r calls := by
  have limit : sortCost r owners ≤ stackPeak r calls := peak_member member
  rw [order.length_eq]
  refine ⟨(ResidualWorkspace.stack_mono r le_rfl (Nat.zero_le _)).trans limit,?_⟩
  intro left l right h
  have first : left ∈ owners := order.mem_iff.mp l
  have second : right ∈ owners := order.mem_iff.mp h
  have pair := (peak_member (price := regFrames left) second).trans
    (peak_member (price := fun k => peak owners (regFrames k)) first)
  exact (ResidualWorkspace.stack_mono r le_rfl pair).trans limit

end RegexRel.SourceMatch.Resource.PartialMissBudget
