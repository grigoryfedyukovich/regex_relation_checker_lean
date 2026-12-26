module

public import RegexRel.SourceRelation.Checked.InvocationSound

/-! Integrity relative to an invocation. An independent verifier may pin
the three environmental inputs. A different consistent observation alone
cannot say which command the user intended to check. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Record

open SourceMatch

variable {f : Files} {r r' : Log} {v v' : Verdict}

theorem unique_inputs (a : check f r = some v) (b : check f r' = some v')
    (argv : r.argv = r'.argv) (clock : r.clock = r'.clock)
    (receipt : r.receipt = r'.receipt) : r = r' ∧ v = v' := by
  obtain ⟨d,_,p,_,out,err,exit⟩ := check_iff.mp a
  obtain ⟨d',_,p',_,out',err',exit'⟩ := check_iff.mp b
  rw [argv,clock] at p
  have same := Option.some.inj (p.symm.trans p')
  subst v'
  rw [receipt] at out err exit
  have h₁ := d.trans d'.symm
  have h₂ := out.trans out'.symm
  have h₃ := err.trans err'.symm
  have h₄ := Option.some.inj (exit.symm.trans exit')
  cases r
  cases r'
  simp only at argv clock receipt h₁ h₂ h₃ h₄
  exact ⟨by congr,rfl⟩

theorem reject_output (ok : check f r = some v) (argv : r.argv = r'.argv)
    (clock : r.clock = r'.clock) (length : r.stdout.size = r'.stdout.size)
    (changed : r.stdout ≠ r'.stdout) : check f r' = none := by
  cases b : check f r' with
  | none => rfl
  | some v' => exact (changed (unique ok b argv clock length).1).elim

theorem reject_digest (mismatch : r.digests ≠ manifest) : check f r = none := by
  cases h : check f r with
  | none => rfl
  | some => exact (mismatch (check_iff.mp h).1).elim

theorem reject_clock (backwards : r.clock.valid = false) : check f r = none := by
  cases h : check f r with
  | none => rfl
  | some => exact Bool.noConfusion (backwards.symm.trans (check_iff.mp h).2.1)

structure Expected where
  argv : List String
  ticks : Array Nat
  receipt : Emit.Receipt

def inputs (r : Log) : Expected := ⟨r.argv,r.clock.ticks,r.receipt⟩

def checkAt (f : Files) (e : Expected) (r : Log) : Option Verdict :=
  if r.argv = e.argv ∧ r.clock.ticks = e.ticks ∧ r.receipt = e.receipt then check f r else none

theorem checkAt_iff {e : Expected} : checkAt f e r = some v ↔ inputs r = e ∧ check f r = some v := by
  cases e
  simp [checkAt,inputs, and_assoc]

/-- With external invocation data fixed, any single or simultaneous
change of the record, including a change of length, is rejected. -/
theorem reject_altered (ok : check f r = some v) (changed : r' ≠ r) :
    checkAt f (inputs r) r' = none := by
  cases h : checkAt f (inputs r) r' with
  | none => rfl
  | some v' =>
    obtain ⟨same,other⟩ := checkAt_iff.mp h
    obtain ⟨args,when_,receipt⟩ := Expected.mk.inj same
    have clock : r'.clock = r.clock := by
      have ext : ∀ a b : Relation42.Time, a.ticks = b.ticks → a = b := by
        rintro ⟨a⟩ ⟨b⟩ eq
        exact congrArg _ eq
      exact ext _ _ when_
    exact (changed (unique_inputs other ok args clock receipt).1).elim

/-- Recomputing hashes cannot repair a failed semantic check. Every
successful path through the record loader produces a guard certificate. -/
theorem reject_bad_guards (bad : Trust.GuardAdmission10.admit Fix04.PublicPin.pinBodies = false)
    (sources : ProcessPin.Files) (library command supplementary : ByteArray)
    (libLayout cliLayout : String) :
    load sources library command supplementary libLayout cliLayout = none := by
  cases load sources library command supplementary libLayout cliLayout with
  | none => rfl
  | some files =>
    exact (Trust.GuardRefinement10.impossible files.cert.relation.frontend.live.guards bad).elim

theorem reject_bad_callers (bad : Trust.CallerAdmission11.admit Fix04.PublicPin.pinBodies = false)
    (sources : ProcessPin.Files) (library command supplementary : ByteArray)
    (libLayout cliLayout : String) :
    load sources library command supplementary libLayout cliLayout = none := by
  cases load sources library command supplementary libLayout cliLayout with
  | none => rfl
  | some files => exact Bool.noConfusion (files.cert.callers.admitted.symm.trans bad)

theorem reject_bad_semantics (bad : Trust.SemanticAdmission12.admit Fix04.PublicPin.pinBodies = false)
    (sources : ProcessPin.Files) (library command supplementary : ByteArray)
    (libLayout cliLayout : String) :
    load sources library command supplementary libLayout cliLayout = none := by
  cases load sources library command supplementary libLayout cliLayout with
  | none => rfl
  | some files => exact Bool.noConfusion (files.cert.semantic.admitted.symm.trans bad)

theorem reject_bad_exit (bad : Trust.CommandExit13.admit Fix04.PublicPin.cliBodies = false)
    (sources : ProcessPin.Files) (library command supplementary : ByteArray)
    (libLayout cliLayout : String) :
    load sources library command supplementary libLayout cliLayout = none := by
  cases load sources library command supplementary libLayout cliLayout with
  | none => rfl
  | some files => exact Bool.noConfusion (files.cert.exitSemantic.admitted.symm.trans bad)

end RegexRel.SourceRelation.Checked.Record
