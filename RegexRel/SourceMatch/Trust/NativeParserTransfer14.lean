module

public import RegexRel.SourceMatch.Trust.NativeParserPop14

/-! Executable call/return wiring. The body receives the actual callee
stack and returns its projected result. Neither arm reads a proposed
return value from the caller. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserTransfer14

open NativeFrame14 (init enter)
open NativeParserFrame14
open NativeParserStack14
open NativeParserPop14
open NativeRepeatReturn14 (Value AtomResult copyable)

variable {ρ ε σ : Type}

def entry (b cap : Nat) (s : Store ρ ε) (r : ρ) : Option (Store ρ ε) := do
  let frame ← enter (repeatFrame b) s [.self r]
  let before ← init cap (repeatFrame b) frame 88 (.flag false)
  push cap (repeatFrame b) (atomFrame b) copyable before [1]

def descend (b cap : Nat) (a : Store ρ ε) (lo : Nat) : Option (Store ρ ε) := do
  let start ← init cap (atomFrame b) a 2 (.word lo)
  push cap (atomFrame b) (classFrame b) copyable start [1,2]

abbrev Body (ρ ε σ : Type) := Store ρ ε → Option (σ × AtomResult ε)

def call (b cap : Nat) (s : Store ρ ε) (r : ρ) (start : Option Nat) (body : Body ρ ε σ) :
    Option (σ × Store ρ ε) := do
  let a ← entry b cap s r
  match start with
  | none =>
    let (out,v) ← body a
    let t ← pop cap (repeatFrame b) (atomFrame b) (publish (atomFrame b) a v) 4
    return (out,t)
  | some lo =>
    let c ← descend b cap a lo
    let (out,v) ← body c
    let t ← returnClass cap b (publish (classFrame b) c v)
    return (out,t)

def callee (b : Nat) (s : Store ρ ε) (r : ρ) : Option Nat → Store ρ ε
  | none => atomIn b s r
  | some lo => classIn b s r lo

variable {b cap : Nat} {s : Store ρ ε} {r : ρ} {start : Option Nat} {body : Body ρ ε σ}

theorem entry_eq (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) :
    entry b cap s r = some (atomIn b s r) := by
  obtain ⟨entered,initFlag,pushed,_⟩ := atom_entry room fresh r
  simp [entry,entered,initFlag,pushed]

theorem descend_eq (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) (lo : Nat) :
    descend b cap (atomIn b s r) lo = some (classIn b s r lo) := by
  obtain ⟨initByte,pushed,_⟩ := class_entry room fresh r lo
  simp [descend,initByte,pushed]

theorem executes (room : classRoom b cap) (fresh : VacantAbove b cap s)
    {out : σ} {v : AtomResult ε} (ran : body (callee b s r start) = some (out,v)) :
    ∃ t, call b cap s r start body = some (out,t) ∧ Restored b cap s t r v := by
  cases start with
  | none =>
    obtain ⟨t,popped,ok⟩ := direct room fresh r v
    simp only [callee] at ran
    exact ⟨t,by simp [call,entry_eq room fresh,ran,popped],ok⟩
  | some lo =>
    obtain ⟨t,popped,ok⟩ := nested room fresh r lo v
    simp only [callee] at ran
    exact ⟨t,by simp [call,entry_eq room fresh,descend_eq room fresh,ran,popped],ok⟩

theorem blocked (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (failed : body (callee b s r start) = none) :
    call b cap s r start body = none := by
  cases start <;> simp only [callee] at failed <;>
    simp [call,entry_eq room fresh,descend_eq room fresh,failed]

end RegexRel.SourceMatch.Trust.NativeParserTransfer14
