module

public import RegexRel.SourceMatch.Resource.FrontendLifetime

/-! The decoded compiler supplies the primitive order and operands at its own
exact logical reserve. Replaying those operations against a smaller admission
policy exposes a certified partial arena at the first denied operation. The
admission policy models resource refusal before publication of the operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CompilerRefusal

open RustNfaArena (Arena Resources edgeCount)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustParserRecursive (Parsed)
open SourceMatch.Resource.FrontendLifetime.Compiler
  (resident cloneBytes old)
open MatchRelC2Compile.Trace (Storage History Fragment)
open Build (Write)

set_option maxHeartbeats 2000000

structure Attempt (rs : Resources) where
  before : Storage rs
  after : Storage rs
  operation : Write

def Attempt.Valid (a : Attempt rs) : Prop :=
  match a.operation with
  | .state id => allocate rs a.before.arena = some (id,a.after.arena)
  | .epsilon src dst => appendEpsilon rs a.before.arena src dst = some a.after.arena
  | .transition src dst label => appendTransition rs a.before.arena src dst label = some a.after.arena

/-- The accumulator keeps the originally decoded call order. Each command
has both sides of its write and the still-owned prefix before the write. -/
def ordered {rs : Resources} {arena : Arena} : History rs arena → List (Attempt rs) → List (Attempt rs)
  | .start, tail => tail
  | @History.state _ before after prior id ran, tail =>
    ordered prior (⟨⟨before,prior⟩,⟨after,.state prior id ran⟩,.state id⟩ :: tail)
  | @History.epsilon _ before after prior src dst ran, tail =>
    ordered prior (⟨⟨before,prior⟩,⟨after,.epsilon prior src dst ran⟩,.epsilon src dst⟩ :: tail)
  | @History.transition _ before after prior src dst label ran, tail =>
    ordered prior (⟨⟨before,prior⟩,⟨after,.transition prior src dst label ran⟩,
      .transition src dst label⟩ :: tail)

def attempts {rs : Resources} (s : Storage rs) : List (Attempt rs) := ordered s.history []

private theorem ordered_valid {rs : Resources} {arena : Arena} (h : History rs arena)
    (tail : List (Attempt rs)) (valid : ∀ a ∈ tail, a.Valid) : ∀ a ∈ ordered h tail, a.Valid := by
  induction h generalizing tail with
  | start => exact valid
  | state prev id ran ih =>
    apply ih
    intro a found
    rcases List.mem_cons.mp found with rfl | h
    · exact ran
    · exact valid _ h
  | epsilon prev src dst ran ih =>
    apply ih
    intro a found
    rcases List.mem_cons.mp found with rfl | h
    · exact ran
    · exact valid _ h
  | transition prev src dst label ran ih =>
    apply ih
    intro a found
    rcases List.mem_cons.mp found with rfl | h
    · exact ran
    · exact valid _ h

theorem attempts_valid {rs : Resources} (s : Storage rs) :
    ∀ a ∈ attempts s, a.Valid := ordered_valid s.history [] (by simp)

private theorem ordered_append {rs : Resources} {arena : Arena} (h : History rs arena)
    (tail : List (Attempt rs)) : ordered h tail = ordered h [] ++ tail := by
  induction h generalizing tail with
  | start => rfl
  | state prev id ran ih => rw [ordered, ordered, ih, ih [_]]; simp only [List.append_assoc,List.singleton_append]
  | epsilon prev src dst ran ih => rw [ordered, ordered, ih, ih [_]]; simp only [List.append_assoc,List.singleton_append]
  | transition prev src dst label ran ih => rw [ordered, ordered, ih, ih [_]]; simp only [List.append_assoc,List.singleton_append]

private theorem split_last {xs prior later : List α} {a z : α}
    (split : xs ++ [z] = prior ++ a :: later) :
    (∃ rest, xs = prior ++ a :: rest) ∨ (a = z ∧ prior = xs) := by
  induction xs generalizing prior with
  | nil =>
    cases prior with
    | nil => right; simp_all
    | cons head tail => cases tail <;> simp_all
  | cons head tail ih =>
    cases prior with
    | nil =>
      have same : head = a := (List.cons.inj split).1
      left
      exact ⟨tail,by simp [same]⟩
    | cons x rest =>
      obtain ⟨same,suffix⟩ := List.cons.inj split
      rcases ih suffix with ⟨after,eq⟩ | ⟨eq,prefixEq⟩
      · left
        exact ⟨after,by simp [same,eq]⟩
      · right
        exact ⟨eq,by simp [same,prefixEq]⟩

/-- Entries preceding a denied operation are exactly the commands that made
its still-owned arena. The operation's target arena is never published. -/
theorem attempts_prefix {rs : Resources} (s : Storage rs) {prior later : List (Attempt rs)}
    {a : Attempt rs} (split : attempts s = prior ++ a :: later) :
    attempts a.before = prior := by
  obtain ⟨arena,h⟩ := s
  induction h generalizing prior later with
  | start => simp [attempts,ordered] at split
  | state prev id ran ih
  | epsilon prev src dst ran ih
  | transition prev src dst label ran ih =>
    simp only [attempts,ordered] at split
    rw [ordered_append] at split
    rcases split_last split with ⟨rest,earlier⟩ | ⟨rfl,rfl⟩
    · exact ih earlier
    · rfl

theorem attempts_terminal {rs : Resources} (s : Storage rs) (nonempty : attempts s ≠ []) :
    ∃ a ∈ attempts s, a.after = s := by
  obtain ⟨arena,h⟩ := s
  cases h with
  | start => exact (nonempty rfl).elim
  | state prev id ran
  | epsilon prev src dst ran
  | transition prev src dst label ran =>
    simp only [attempts,ordered]
    rw [ordered_append]
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_singleton_self _)),rfl⟩

def ceiling : Nat := 2^63

def allowed (room bytes : Nat) : Bool := decide (bytes ≤ room ∧ bytes < ceiling)

structure Policy where
  slots : Resources
  room : Nat
  held : Nat

inductive Reason where
  | argument (bytes : Nat)
  | stateSlots (requested : Nat)
  | stateWidth (requested : Nat)
  | edgeSlots (requested : Nat)
  | relocation (bytes : Nat)
  deriving DecidableEq, Repr

def Attempt.argument (a : Attempt rs) (p : Policy) : Nat :=
  p.held + (resident a.before.arena + cloneBytes a.operation)

def Attempt.relocation (a : Attempt rs) (p : Policy) : Nat :=
  p.held + (resident a.after.arena + old a.before.arena a.operation)

def Attempt.blocked (p : Policy) (a : Attempt rs) : Option Reason :=
  if !allowed p.room (a.argument p) then some (.argument (a.argument p))
  else if p.slots.stateSlots < a.after.arena.length then some (.stateSlots a.after.arena.length)
  else if p.slots.wordMax < a.after.arena.length then some (.stateWidth a.after.arena.length)
  else if p.slots.edgeSlots < edgeCount a.after.arena then some (.edgeSlots (edgeCount a.after.arena))
  else if !allowed p.room (a.relocation p) then some (.relocation (a.relocation p))
  else none

theorem blocked_none {p : Policy} {a : Attempt rs} :
    a.blocked p = none ↔
      (a.argument p ≤ p.room ∧ a.argument p < ceiling) ∧
      a.after.arena.length ≤ p.slots.stateSlots ∧ a.after.arena.length ≤ p.slots.wordMax ∧
      edgeCount a.after.arena ≤ p.slots.edgeSlots ∧
      (a.relocation p ≤ p.room ∧ a.relocation p < ceiling) := by
  by_cases arg : a.argument p ≤ p.room ∧ a.argument p < ceiling
  · by_cases count : p.slots.stateSlots < a.after.arena.length
    · simp [Attempt.blocked,allowed,arg,count,Nat.not_le.mpr count]
    · by_cases width : p.slots.wordMax < a.after.arena.length
      · simp [Attempt.blocked,allowed,arg,count,width,Nat.not_le.mpr width]
      · by_cases edges : p.slots.edgeSlots < edgeCount a.after.arena
        · simp [Attempt.blocked,allowed,arg,count,width,edges,Nat.not_le.mpr edges]
        · by_cases fit : a.relocation p ≤ p.room ∧ a.relocation p < ceiling <;>
            simp [Attempt.blocked,allowed,arg,count,width,edges,fit,
              Nat.not_lt.mp count,Nat.not_lt.mp width,Nat.not_lt.mp edges]
  · simp [Attempt.blocked,allowed,arg]

def first (p : Policy) (s : Storage rs) : Option (Attempt rs) :=
  (attempts s).find? fun a => (a.blocked p).isSome

theorem first_spec {p : Policy} {s : Storage rs} {a : Attempt rs} :
    first p s = some a ↔
      ∃ prior later, attempts s = prior ++ a :: later ∧
        (∀ b ∈ prior, b.blocked p = none) ∧ (a.blocked p).isSome = true := by
  rw [first,List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨bad,prior,later,split,ok⟩
    refine ⟨prior,later,split,?_,bad⟩
    intro b hb
    have checked := ok b hb
    cases h : b.blocked p <;> simp_all
  · rintro ⟨prior,later,split,ok,bad⟩
    exact ⟨bad,prior,later,split,fun b hb => by simp [ok b hb]⟩

theorem first_prefix {p : Policy} {s : Storage rs} {a : Attempt rs}
    (stop : first p s = some a) :
    a.Valid ∧ (∀ b ∈ attempts a.before, b.blocked p = none) ∧
      (a.blocked p).isSome = true := by
  obtain ⟨prior,later,split,ok,bad⟩ := first_spec.mp stop
  have member : a ∈ attempts s := by simp [split]
  exact ⟨attempts_valid s a member,attempts_prefix s split ▸ ok,bad⟩

theorem first_admitted {p : Policy} {s : Storage rs} :
    first p s = none ↔ ∀ a ∈ attempts s, a.blocked p = none := by
  simp [first,List.find?_eq_none]

theorem admitted_resident {p : Policy} {s : Storage rs}
    (paid : first p s = none) (nonempty : attempts s ≠ []) :
    s.arena.length ≤ p.slots.stateSlots ∧ s.arena.length ≤ p.slots.wordMax ∧
      edgeCount s.arena ≤ p.slots.edgeSlots ∧ p.held + resident s.arena ≤ p.room ∧
      p.held + resident s.arena < ceiling := by
  obtain ⟨a,member,terminal⟩ := attempts_terminal s nonempty
  obtain ⟨_,states,width,edges,room,signed⟩ :=
    blocked_none.mp ((first_admitted.mp paid) a member)
  rw [← terminal]
  have byRelocation : p.held + resident a.after.arena ≤ a.relocation p := by simp [Attempt.relocation]
  exact ⟨states,width,edges,byRelocation.trans room,byRelocation.trans_lt signed⟩

private theorem empty_attempts {rs : Resources} (s : Storage rs) (empty : attempts s = []) :
    s.arena = [] := by
  obtain ⟨arena,h⟩ := s
  cases h with
  | start => rfl
  | state prev id ran
  | epsilon prev src dst ran
  | transition prev src dst label ran =>
    simp only [attempts,ordered] at empty
    rw [ordered_append] at empty
    simp at empty

theorem denied_before_slots {p : Policy} {s : Storage rs} {a : Attempt rs}
    (stop : first p s = some a) :
    a.before.arena.length ≤ p.slots.stateSlots ∧ a.before.arena.length ≤ p.slots.wordMax ∧
      edgeCount a.before.arena ≤ p.slots.edgeSlots := by
  have prefixPaid : first p a.before = none := first_admitted.mpr (first_prefix stop).2.1
  by_cases nonempty : attempts a.before ≠ []
  · obtain ⟨states,width,edges,_⟩ := admitted_resident prefixPaid nonempty
    exact ⟨states,width,edges⟩
  · have empty := empty_attempts a.before (Classical.not_not.mp nonempty)
    simp [empty,edgeCount]

/-- A byte refusal distinguishes the still-owned clone from relocation. A
denied relocation charges coexistence, while cleanup owns only the prior
arena and, if its reservation passed, the not-yet-installed label. -/
def Attempt.pending (p : Policy) (a : Attempt rs) : Nat :=
  if allowed p.room (a.argument p) then cloneBytes a.operation else 0

theorem relocation_overlap {p : Policy} {a : Attempt rs} {bytes : Nat}
    (blocked : a.blocked p = some (.relocation bytes)) :
    a.pending p = cloneBytes a.operation ∧
      bytes = p.held + (resident a.after.arena + old a.before.arena a.operation) ∧
      allowed p.room bytes = false := by
  unfold Attempt.blocked at blocked
  split at blocked
  · cases blocked
  · rename_i arg
    have pass : allowed p.room (a.argument p) = true := by
      cases h : allowed p.room (a.argument p) <;> simp_all
    split at blocked
    · cases blocked
    · split at blocked
      · cases blocked
      · split at blocked
        · cases blocked
        · split at blocked
          · rename_i refused
            have h : a.relocation p = bytes := Reason.relocation.inj (Option.some.inj blocked)
            refine ⟨by simp [Attempt.pending,pass],h.symm,?_⟩
            cases h' : allowed p.room (a.relocation p) <;> simp_all
          · cases blocked

theorem collect_exact (tree : Parsed) {mir : String} {program : Compiler.Program}
    (decoded : Compiler.decode mir = some program) :
    (ArenaPlan.collect (ArenaPlan.reserve tree) tree).map Fragment.graph =
      Compiler.fromExpr program (ArenaPlan.reserve tree) tree.expr := by
  rw [← ArenaPlan.compiler_replay decoded .left]
  cases ArenaPlan.collect (ArenaPlan.reserve tree) tree with
  | none => rfl
  | some f => simp [ArenaPlan.materialize_exact]

/-- The tape generator requires no supplied whole-graph reserve. Its exact
logical plan is executable, with state width checked against the selected ABI. -/
theorem collect_computed {cfg : MatchRelG3RawNfa.NativeConfig} {pattern : String}
    {tree : Parsed} (parsed : Parse.run cfg pattern = .ok tree)
    (width : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax) :
    ∃ f, ArenaPlan.collect (ArenaPlan.reserve tree) tree = some f := by
  have admitted : RustNfaCompile.SourceAdmissible (ArenaPlan.reserve tree).wordMax tree.expr :=
    (MatchRelG3RawNfa.native_parse_sound cfg pattern tree ((Parse.run_ok ..).mp parsed)).1
  have envelope : RustNfaCompile.BuildEnvelope (ArenaPlan.reserve tree) [] tree.expr := by
    change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
    simpa [ArenaPlan.reserve,RustNfaArena.edgeCount] using width
  obtain ⟨g,ok,_⟩ := RustNfaCompile.from_expr_contract (ArenaPlan.reserve tree) tree.expr admitted envelope
  rw [← Build.fromExpr_eq Build.witness] at ok
  unfold Build.fromExpr at ok
  unfold ArenaPlan.collect
  exact ⟨_,(Option.bind_eq_some_iff.mp ok).choose_spec.1⟩

end RegexRel.SourceMatch.Trust.CompilerRefusal
