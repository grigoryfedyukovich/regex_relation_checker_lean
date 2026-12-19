module

public import RegexRel.MatchRelD1MirTwoMapsControls
public import RegexRel.MatchRelD3MirAntimirovRefine

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model State Good keyAt intern findState advance walk run seed finish advances start_good)
open RustDerivativeSearch (Limits)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples limits residualPolls)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)

theorem intern_length_le [DecidableEq K] (states : List K) (next : K) (cap id : Nat)
    (out : List K) (ran : intern states next cap = some (id,out)) :
    out.length ≤ max states.length cap := by
  cases found : findState states next with
  | some old =>
    simp only [intern,found,Option.some.injEq,Prod.mk.injEq] at ran
    rw [← ran.2]
    exact Nat.le_max_left ..
  | none =>
    by_cases room : cap ≤ states.length
    · simp [intern,found,room] at ran
    · simp only [intern,found,room,ite_false,Option.some.injEq,Prod.mk.injEq] at ran
      rw [← ran.2,List.length_append,List.length_singleton]
      exact (by omega : states.length + 1 ≤ cap).trans (Nat.le_max_right ..)

theorem advance_length_le [DecidableEq K] (m : Model K) (cap : Nat) (s t : State K)
    (c : Scalar) (ran : advance m cap s c = some t) :
    t.states.length ≤ max s.states.length cap := by
  unfold advance at ran
  cases cached : RustResidualMatch.lookup s.current c s.cache with
  | some id =>
    simp only [cached,Option.some.injEq] at ran
    subst t
    exact Nat.le_max_left ..
  | none =>
    simp only [cached] at ran
    cases known : keyAt s s.current with
    | none => simp [known] at ran
    | some origin =>
      cases admitted : intern s.states (m.step origin c) cap with
      | none => simp [known,admitted] at ran
      | some pair =>
        obtain ⟨id,states⟩ := pair
        simp [known,admitted] at ran
        subst t
        exact intern_length_le _ _ _ _ _ admitted

def StorageSafe (m : Model K) (bound : Nat) (s : State K) : Prop :=
  Good m s ∧ (∃ current, keyAt s s.current = some current) ∧ s.states.length ≤ bound

/-- Every stop has a valid current index, sound cache entries and a
vector bounded by the greater of its starting length and the limit. -/
theorem walk_storage_safe [DecidableEq K] (m : Model K) (lim : Limits)
    (word : List Scalar) (s : State K) (key : K) (well : Good m s)
    (known : keyAt s s.current = some key) :
    StorageSafe m (max s.states.length lim.maxStates) (walk m lim word s).after := by
  induction word generalizing s key with
  | nil =>
    simp only [walk,finish,known]
    exact ⟨well,⟨key,known⟩,Nat.le_max_left ..⟩
  | cons c cs ih =>
    rw [walk]
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp only [late,ite_true]
      exact ⟨well,⟨key,known⟩,Nat.le_max_left ..⟩
    · simp only [late,ite_false]
      let charged := {s with generated := s.generated + 1}
      change StorageSafe m _ ((match advance m lim.maxStates charged c with
        | none => RustResidualMatch.Report.mk .stateLimit charged
        | some t => match keyAt t t.current with
          | none => RustResidualMatch.Report.mk .invalidStorage t
          | some k => if m.dead k then finish m t else walk m lim cs t).after)
      cases ran : advance m lim.maxStates charged c with
      | none => exact ⟨well,⟨key,known⟩,Nat.le_max_left ..⟩
      | some t =>
        obtain ⟨good,present,_,_⟩ := (advances m lim.maxStates charged key c well known).2 t ran
        have bounded := advance_length_le m lim.maxStates charged t c ran
        simp only [present]
        by_cases dead : m.dead (m.step key c) = true
        · simp only [dead,ite_true,finish,present]
          exact ⟨good,⟨_,present⟩,bounded⟩
        · have alive := Bool.eq_false_iff.mpr dead
          simp only [alive,Bool.false_eq_true,ite_false]
          obtain ⟨w,found,size⟩ := ih t (m.step key c) good present
          exact ⟨w,found,size.trans (max_le bounded (Nat.le_max_right ..))⟩

theorem key_index_lt {s : State K} {idx : Nat} {key : K} (present : keyAt s idx = some key) :
    idx < s.states.length := by
  unfold keyAt at present
  exact (List.getElem?_eq_some_iff.mp present).1

theorem native_report_indices [DecidableEq K] (m : Model K) (lim : Limits)
    (word : List Scalar) (start : K) (capFits : lim.maxStates < 2^64) :
    let out := (run m lim start word).after
    Good m out ∧ out.current < 2^64 ∧
      ∀ edge ∈ out.cache, edge.source < 2^64 ∧ edge.target < 2^64 ∧ edge.letter.val < 2^32 := by
  obtain ⟨good,⟨focus,known⟩,length⟩ := walk_storage_safe m lim word (seed start) start (start_good m start) rfl
  have width : (run m lim start word).after.states.length < 2^64 :=
    length.trans_lt (max_lt (by decide : (1 : Nat) < 2^64) capFits)
  refine ⟨good,(key_index_lt known).trans width,?_⟩
  intro edge present
  obtain ⟨origin,source,target⟩ := good.2 edge present
  exact ⟨(key_index_lt source).trans width,(key_index_lt target).trans width,scalar_word_fits edge.letter⟩

/-- Addressable input bytes suffice for every metered scalar increment. -/
theorem execute_two_maps_native [DecidableEq K] (m : Model K) (worker : Worker)
    (inner : Callees K M) (innerLaws : Laws inner) (innerFresh : M)
    (noInner : ∀ key, inner.get innerFresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (singleton : K → List K) (one : ∀ key, singleton key = [key]) (resolve : PrivateMemo m Memo)
    (cap deadline : Nat) (samples : Samples) (input : String) (start : K) (memo : Memo)
    (valid : resolve.Valid memo) (bytes : input.utf8ByteSize < 2^64) (capFits : cap < 2^64) :
    let report := run m (limits cap deadline samples) start (sourceWord input)
    ∃ out edges, executeTwoMaps m worker inner innerFresh outer outerFresh singleton resolve
        ⟨cap,deadline,2^64 - 1⟩ samples input start memo = .ok out ∧
      (out.project edges).model.report = report ∧ out.polls = residualPolls report ∧
      Rep inner out.live.store ∧ EdgeRep outer out.live.outer edges ∧ resolve.Valid out.memo ∧
      Good m (out.live.project edges).model ∧ out.live.current < 2^64 ∧
      ∀ e ∈ edges, e.source < 2^64 ∧ e.target < 2^64 ∧ e.letter.val < 2^32 := by
  have fits := MatchRelD3MirAntimirov.scalar_width_of_addressable_input input bytes
  rw [← MatchSubjectIdentity.source_length] at fits
  obtain ⟨out,edges,ran,report,polls,innerOK,outerOK,memoOK⟩ :=
    execute_two_maps_exact m worker inner innerLaws innerFresh noInner outer outerLaws outerFresh
      noOuter singleton one resolve ⟨cap,deadline,2^64 - 1⟩ samples input start memo valid fits
  have checked := native_report_indices m (limits cap deadline samples) (sourceWord input) start capFits
  rw [← report] at checked
  exact ⟨out,edges,ran,report,polls,innerOK,outerOK,memoOK,checked⟩

end RegexRel.MatchRelD1MirInit
