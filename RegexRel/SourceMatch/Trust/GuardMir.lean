module

public import RegexRel.SourceMatch.Fix04

/-! Structural admission for the Fix 04 guard bodies. The generated versioned
table supplies ordered instructions and successors. Admission also checks the
exact function header, uniqueness, body boundaries and the absence of hidden
basic blocks in the preamble. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.GuardMir

open RegexRel.SourceMatch.PublicPin (Body Bound)

def check (rows : List String) (starts : List Nat) : Bool :=
  starts.all fun first =>
    (Fix04.PublicPin.pinBodies.find? (·.first == first)).any (·.check rows)

theorem selected {rows : List String} {starts : List Nat} {first : Nat}
    (ok : check rows starts = true) (mem : first ∈ starts) :
    ∃ b, Fix04.PublicPin.pinBodies.find? (·.first == first) = some b ∧ Bound b rows := by
  have checked := List.all_eq_true.mp ok first mem
  cases h : Fix04.PublicPin.pinBodies.find? (·.first == first) with
  | none => simp [h] at checked
  | some b =>
    exact ⟨b, rfl, Body.check_iff.mp (by simpa [h] using checked)⟩

def depthConstant (rows : List String) : Option Nat := do
  let leader := "const MAX_GROUP_DEPTH: usize = const "
  let [line] := rows.filter (·.startsWith "const MAX_GROUP_DEPTH:") | none
  let ["", rest] := line.splitOn leader | none
  let [n, ""] := rest.splitOn "_usize;" | none
  n.toNat?

end RegexRel.SourceMatch.Trust.GuardMir
