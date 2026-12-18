module

public import RegexRel.RegSyntax

@[expose] public section
namespace RegexRel.RegPrefix

open RegFile RegInstr
open RustNfaMatch (Key)
open MirLocals (Context maxWord)

/-- The clock token supplies the next sample after the successful poll.
All live-ins are explicit. Unmentioned scratch locals are uninitialized. -/
def seed (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) : Store
  | 1 => some (.graph c.g c.slots)
  | 3 => some (.config c.cap)
  | 4 => some (.timer (c.nanos (i+1)))
  | 7 => some (.key cur)
  | 8 => some (.keys seen)
  | 13 => some (.word i)
  | 20 => some (.scalar a)
  | _ => none

abbrev tickAt := tick RegSyntax.code

def inc (s : Store) (i : Nat) :=
  write (write s 36 (.pair (i+1) false)) 36 (.word (i+1))

def ready (s : Store) (i : Nat) :=
  let u := write (clear (inc s i) 36) 13 (.word (i+1))
  write (write u 39 (.ptr false 7)) 38 (.slice 7)

def moved (s : Store) (i : Nat) (k : Key) := write (ready s i) 37 (.key k)

theorem check_add {s : Store} {i} (h : s 13 = some (.word i)) (ok : i < maxWord) :
    tickAt 20 s = some (21,inc s i) := by
  have bound : i+1 < 2^64 := by unfold maxWord at ok; omega
  have e : exec (.addOne 36 (.copy 13)) s = some (write s 36 (.pair (i+1) false)) := by
    simp only [exec,fetch,h,Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Nat.mod_eq_of_lt bound,decide_eq_false (Nat.not_le.mpr bound)]
  change ((exec (.addOne 36 (.copy 13)) s).bind (many [])).bind
    (fun u => leave (.checked 36 13 21) u) = _
  rw [e]
  rfl

theorem rejects_overflow {s : Store} (h : s 13 = some (.word maxWord)) : tickAt 20 s = none := by
  have e : exec (.addOne 36 (.copy 13)) s = some (write s 36 (.pair 0 true)) := by
    simp [exec,fetch,h,maxWord]
  change ((exec (.addOne 36 (.copy 13)) s).bind (many [])).bind
    (fun u => leave (.checked 36 13 21) u) = _
  rw [e]
  rfl

variable (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar)

theorem reference :
    let s := seed c cur seen i a
    tickAt 21 (inc s i) = some (22,ready s i) ∧
    ready s i 13 = some (.word (i+1)) ∧ ready s i 36 = none ∧
    ready s i 38 = some (.slice 7) ∧ deref (ready s i) (.slice 7) = some (.key cur) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem step_result :
    let s := seed c cur seen i a
    tickAt 22 (ready s i) =
      (RustNfaStep.step c.g c.slots cur a).bind fun k => some (23,moved s i k) := by
  intro s
  change (((RustNfaStep.step c.g c.slots cur a).bind fun k =>
    some (write (ready s i) 37 (.key k))).bind (many [])).bind (leave (.jump 23)) = _
  cases RustNfaStep.step c.g c.slots cur a <;> rfl

theorem step_iff (k : Key) :
    let s := seed c cur seen i a
    tickAt 22 (ready s i) = some (23,moved s i k) ↔
      SliceReplay.original.move c.g c.slots cur a = some k := by
  intro s
  rw [step_result,SliceReplay.move_eq,MatchClosureStep.move_eq]
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := Option.bind_eq_some_iff.mp h
    have eq := congrArg (fun p : Point => p.2 37) (Option.some.inj e)
    change some (Val.key v) = some (Val.key k) at eq
    cases eq
    exact hv
  · intro h
    rw [h]
    rfl

end RegexRel.RegPrefix
