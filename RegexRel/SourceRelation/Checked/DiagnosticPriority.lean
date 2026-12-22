module

public import RegexRel.SourceRelation.Checked.OrderedArgumentStream

/-! Compatibility readers use the ordered prediction whenever its argv
profile applies. A mismatching observation cannot reopen an earlier route. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.DiagnosticPriority

open RecordCommand (Input)
open ClapRejection (Claim)

def legacy (p : FailureRoute.Program cli) (priorArgument limited : Bool)
    (x : Input) : Option Claim :=
  if priorArgument then ArgumentStream.check p limited x else ClapStream.check p limited x

def check (p : FailureRoute.Program cli) (priorArgument limited : Bool)
    (x : Input) : Option Claim :=
  if (ClapArgumentOrder.selected p x.probe x.files x.args).isSome then
    OrderedArgumentStream.check p limited x
  else legacy p priorArgument limited x

variable {p : FailureRoute.Program cli} {x : Input} {priorArgument limited : Bool} {c : Claim}

theorem prioritized (sel : ClapArgumentOrder.selected p x.probe x.files x.args = some c) :
    check p priorArgument limited x = OrderedArgumentStream.check p limited x := by
  simp [check, sel]

theorem legacy_preserved (outside : ClapArgumentOrder.selected p x.probe x.files x.args = none) :
    check p priorArgument limited x = legacy p priorArgument limited x := by
  simp [check, outside]

theorem check_iff : check p priorArgument limited x = some c ↔
    OrderedArgumentStream.check p limited x = some c ∨
      (ClapArgumentOrder.selected p x.probe x.files x.args = none ∧
        legacy p priorArgument limited x = some c) := by
  cases sel : ClapArgumentOrder.selected p x.probe x.files x.args with
  | none => simp [check, sel, OrderedArgumentStream.check]
  | some next => simp [check, sel]

theorem no_fallback (sel : ClapArgumentOrder.selected p x.probe x.files x.args = some c)
    (bad : OrderedArgumentStream.check p limited x = none) :
    check p priorArgument limited x = none :=
  (prioritized sel).trans bad

theorem competing_stderr_none (sel : ClapArgumentOrder.selected p x.probe x.files x.args = some c)
    {other : Claim} (observesOther : x.native = ClapRejection.expected other)
    (different : c.stderr.toUTF8 ≠ other.stderr.toUTF8) :
    check p priorArgument false x = none :=
  no_fallback sel (OrderedArgumentStream.competing_stderr_none sel observesOther different)

end RegexRel.SourceRelation.Checked.DiagnosticPriority
