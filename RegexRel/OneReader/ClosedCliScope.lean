import RegexRel.OneReader.MirRun

/-! Scope checked against the live CLI packet before entering the pinned
runner. The complete CLI body selects the admitted command and output
mode through its own switch instructions. -/

namespace RegexRel.OneReader.ClosedCli

def commandAllowed : Val → Bool
  | .node "Empty" [.str _]
  | .node "Match" [.str _,.str _]
  | .node "Overlap" [.str _,.str _]
  | .node "Includes" [.str _,.str _]
  | .node "Equivalent" [.str _,.str _] => true
  | _ => false

/-- Read the admitted scope from the actual typed Cli argument. The
backend, orientation, nested config source and command must agree with
the ordinary route; the report mode remains a native discriminant. -/
def mode : Val → Option Bool
  | .node "Cli"
      [.node "None" [],_,_,_,_,_,.bool json,.bool _,.bool false,_,_,
       .node "Automata" [],.node "Forward" [],.node "Automata" [],
       .node "None" [],.node "None" [],_,.node "Some" [command]] =>
    if commandAllowed command then some json else none
  | _ => none

/-- For an admitted packet, the command is one of the ordinary analysis
commands and its orientation and output flags agree with the live value. -/
theorem mode_supported {v : Val} {json : Bool} (scope : mode v = some json) :
    sub v [0] = some (.node "None" []) ∧
    sub v [6] = some (.bool json) ∧
    sub v [8] = some (.bool false) ∧
    sub v [11] = some (.node "Automata" []) ∧
    sub v [12] = some (.node "Forward" []) ∧
    sub v [13] = some (.node "Automata" []) ∧
    sub v [14] = some (.node "None" []) ∧
    sub v [15] = some (.node "None" []) ∧
    ∃ command, sub v [17,0] = some command ∧ commandAllowed command = true := by
  unfold mode at scope
  split at scope
  · rename_i _ _ _ _ _ parsed _ _ _ _ command
    split at scope
    · rename_i allowed
      have same : parsed = json := Option.some.inj scope
      subst json
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,command,rfl,allowed⟩
    · contradiction
  · contradiction

theorem mode_refuses_orientation {v : Val} {direction : String}
    (actual : sub v [12] = some (.node direction [])) (outside : direction ≠ "Forward") :
    mode v = none := by
  cases selects : mode v with
  | none => rfl
  | some json =>
    have forward := (mode_supported selects).2.2.2.2.1
    rw [actual] at forward
    have tag := Val.node.inj (Option.some.inj forward)
    exact False.elim (outside tag.1)

theorem mode_refuses_print_config {v : Val} (actual : sub v [8] = some (.bool true)) :
    mode v = none := by
  cases selects : mode v with
  | none => rfl
  | some json =>
    have falseFlag := (mode_supported selects).2.2.1
    rw [actual] at falseFlag
    cases falseFlag

theorem mode_refuses_unlisted_command {v command : Val} (actual : sub v [17,0] = some command)
    (unsupported : commandAllowed command = false) : mode v = none := by
  cases selects : mode v with
  | none => rfl
  | some json =>
    obtain ⟨chosen,read,allowed⟩ := (mode_supported selects).2.2.2.2.2.2.2.2
    have same := Option.some.inj (actual.symm.trans read)
    subst chosen
    rw [unsupported] at allowed
    contradiction

end RegexRel.OneReader.ClosedCli
