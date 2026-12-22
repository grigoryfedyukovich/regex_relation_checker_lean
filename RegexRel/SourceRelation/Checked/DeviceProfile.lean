module

public import RegexRel.SourceRelation.Checked.ClockWire
public import RegexRel.SourceRelation.Checked.FileCommand

/-! Recover an admitted whole-device write policy from the public process
observation. A missing diagnostic on an abort cannot distinguish a full
stderr from a broken pipe. The reader checks both alternatives. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.DeviceProfile

open SourceMatch
open InterruptedProcess (Native diagnostic)
open AuxiliarySink (Hook)

inductive Failure where
  | pipe | full
  deriving DecidableEq, Repr

def Failure.fault : Failure → Emit.Fault
  | .pipe => .brokenPipe
  | .full => .otherWrite

def Failure.reason : Failure → String
  | .pipe => "Broken pipe (os error 32)"
  | .full => "No space left on device (os error 28)"

def readThread (bs : ByteArray) : Option Nat := do
  let text ← String.fromUTF8? bs
  let digits := ((text.toList.drop "\nthread 'main' (".length).splitOn ')').headD []
  ClockWire.decimal digits

theorem thread_read (n : Nat) (why : String) (bounded : n < 2^64) :
    readThread (diagnostic n why) = some n := by
  have h := ClockWire.digit_separated n ')' (by decide)
  unfold readThread diagnostic
  have text (s : String) : String.fromUTF8? s.toUTF8 = some s := (MatchJSON.utf8_iff ..).mpr rfl
  simp only [text,Bind.bind,Option.bind_some,String.toList_append,
    Nat.toString_eq_repr,Nat.toList_repr]
  simp only [List.append_assoc]
  rw [← String.length_toList (s := "\nthread 'main' ("),List.drop_left]
  change ClockWire.decimal (((Nat.toDigits 10 n ++ ')' :: _).splitOn ')').headD []) = some n
  rw [List.splitOn_append_cons_self_of_not_mem h]
  exact ClockWire.decimal_roundtrip bounded

theorem distinct_causes (n : Nat) :
    diagnostic n Failure.pipe.reason ≠ diagnostic n Failure.full.reason := by
  intro h
  unfold diagnostic at h
  have eq := String.toByteArray_inj.mp h
  simp only [String.append_left_inj, String.append_right_inj] at eq
  exact (by decide : Failure.pipe.reason ≠ Failure.full.reason) eq

def hook (bs : ByteArray) : Option (Nat × Failure) := do
  let n ← readThread bs
  guard (0 < n ∧ n < 2^64)
  if bs = diagnostic n Failure.pipe.reason then
    return (n,.pipe)
  guard (bs = diagnostic n Failure.full.reason)
  return (n,.full)

theorem hook_exact (bs : ByteArray) (n : Nat) (f : Failure) :
    hook bs = some (n,f) ↔ 0 < n ∧ n < 2^64 ∧ bs = diagnostic n f.reason := by
  constructor
  · intro h
    unfold hook at h
    obtain ⟨tid,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    have bound : 0 < tid ∧ tid < 2^64 := by
      by_contra bad
      simp only [guard,ite_eq_right bad,reduceCtorEq] at ok
    split at h
    · rename_i pipe
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨bound.1,bound.2,pipe⟩
    · obtain ⟨_,good,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨bound.1,bound.2,?_⟩
      by_contra bad
      simp only [guard,ite_eq_right bad,reduceCtorEq] at good
  · rintro ⟨pos,bound,rfl⟩
    unfold hook
    rw [thread_read n _ bound]
    simp only [guard,pos,bound,and_self,↓reduceIte,Bind.bind,Option.bind_some,pure]
    cases f with
    | pipe => simp
    | full => simp [(distinct_causes n).symm]

theorem hook_unique {a b : Nat} {f g : Failure}
    (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (same : diagnostic a f.reason = diagnostic b g.reason) : a = b ∧ f = g :=
  Prod.mk.inj (Option.some.inj (((hook_exact _ a f).mpr ⟨ha.1,ha.2,rfl⟩).symm.trans
    ((hook_exact _ b g).mpr ⟨hb.1,hb.2,same⟩)))

inductive Profile where
  | returned
  | stdout (thread : Nat) (failure : Failure)
  | silent
  deriving DecidableEq, Repr

def Profile.thread : Profile → Nat
  | .stdout tid _ => tid
  | _ => 0

def Profile.hook : Profile → Hook
  | .silent => .stderrUnavailable
  | _ => .stderrAvailable

def Profile.service (p : Profile) (silent : Failure) : Emit.Service := fun site _ =>
  match p,site with
  | .returned,_ => .delivered
  | .stdout _ _,.diagnostic => .delivered
  | .stdout _ f,_ => .abort f.fault 0
  | .silent,.diagnostic => .abort silent.fault 0
  | .silent,_ => .delivered

def classify (n : Native) : Option Profile :=
  if 0 ≤ n.status ∧ n.status ≤ 255 then some .returned
  else if n.status = -6 then
    if n.err = ByteArray.empty then some .silent
    else if n.out = ByteArray.empty then
      (hook n.err).map fun (tid,f) => .stdout tid f
    else none
  else none

theorem returned_iff (n : Native) :
    classify n = some .returned ↔ 0 ≤ n.status ∧ n.status ≤ 255 := by
  unfold classify
  split
  · simp_all
  · rename_i notExit
    simp only [notExit]
    split <;> simp
    split <;> simp

theorem silent_iff (n : Native) :
    classify n = some .silent ↔ n.status = -6 ∧ n.err = ByteArray.empty := by
  unfold classify
  split
  · rename_i returned
    have h : n.status ≠ -6 := by omega
    simp [h]
  · by_cases h : n.status = -6
    · by_cases e : n.err = ByteArray.empty
      · simp [h,e]
      · simp [h,e]
    · simp [h]

theorem stdout_iff (n : Native) (tid : Nat) (f : Failure) :
    classify n = some (.stdout tid f) ↔
      n.status = -6 ∧ n.out = ByteArray.empty ∧ 0 < tid ∧ tid < 2^64 ∧
        n.err = diagnostic tid f.reason := by
  unfold classify
  split
  · rename_i returned
    have h : n.status ≠ -6 := by omega
    simp [h]
  · by_cases h : n.status = -6
    · by_cases e : n.err = ByteArray.empty
      · have no : ¬(0 < tid ∧ tid < 2^64 ∧ n.err = diagnostic tid f.reason) := by
          rw [← hook_exact,e]
          have hx : String.fromUTF8? ByteArray.empty = some "" := (MatchJSON.utf8_iff ..).mpr rfl
          have nil : ClockWire.decimal [] = none := by
            cases he : ClockWire.decimal [] with
            | none => rfl
            | some v => exact (Nat.toDigits_ne_nil ((ClockWire.decimal_iff.mp he).2.symm)).elim
          have emp : readThread ByteArray.empty = none := by
            unfold readThread
            rw [hx]
            simp [nil]
          simp [hook,emp]
        simp [h,e] at no ⊢
        grind
      · by_cases out : n.out = ByteArray.empty
        · simp only [h,e,out,↓reduceIte,true_and]
          rw [← hook_exact]
          cases hook n.err with
          | none => simp
          | some p => cases p; simp
        · simp [h,e,out]
    · simp [h]

theorem same_service (p : Profile) (h : p ≠ .silent) (a b : Failure) :
    p.service a = p.service b := by
  cases p with
  | silent => contradiction
  | _ => funext s v; cases s <;> rfl

theorem hidden_reason (out : ByteArray) (f : Failure) :
    CommandTranscript.observe (.stopped .config) 0 ⟨.abort f.fault,out,ByteArray.empty⟩ =
      some ⟨-6,out,ByteArray.empty⟩ := by
  cases f <;> rfl

end RegexRel.SourceRelation.Checked.DeviceProfile
