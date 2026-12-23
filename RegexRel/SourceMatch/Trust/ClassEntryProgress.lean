module

public import RegexRel.SourceMatch.Trust.ClassEntry

/-! A completed class member advances the scalar cursor far enough to pay
for the next bb11 iteration. The opening delimiter and optional negation
both preserve the cursor's valid range. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassEntry

open RegexSourceLanguage (Policy)
open RustParserStream (peek)
open RustParserRecursive (nextChar)

theorem select_read (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) (member : Member)
    (selected : select im policy s seen i = .commit member) :
    RustParserClass.readItem s.state.input i = some (member.entry.1,member.next) := by
  have check := (select_observe im policy s seen i).symm
  rw [selected] at check
  unfold reference at check
  cases found : ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls)
      s.state seen i with
  | none =>
    rw [found] at check
    cases ClassCleanup.incomplete im policy s (!seen) i; contradiction
  | some entry =>
    obtain ⟨tok,next⟩ := entry
    rw [found] at check
    dsimp only at check
    cases interpreted : (ClassCleanup.member im policy s.state.input (!seen) i next tok).output with
    | error failure => rw [interpreted] at check; contradiction
    | ok value =>
      rw [interpreted] at check
      have same := Prod.mk.inj (Except.ok.inj check)
      rw [ClassRoute.controls_exact,ClassRoute.item_exact im.cls,ClassLoop.item_exact,
        MatchRelB2MirClassRefine.item_exact] at found
      rw [found,← same.1,← same.2]

theorem select_progress (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) (member : Member)
    (selected : select im policy s seen i = .commit member) :
    i < member.next ∧ member.next ≤ s.state.input.toList.length :=
  RustParserClass.item_progress _ _ _ _ (select_read im policy s seen i member selected)

theorem negation_progress (im : EscapeRoute.Image mir) (s : ClassRoute.Ready)
    (i : Nat) (opening : nextChar s.state.input i = some '[') (invert : Bool) (next : Nat)
    (entered : ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls)
      s.state i = some (invert,next)) :
    i < next ∧ next ≤ s.state.input.toList.length := by
  obtain ⟨e,first,_⟩ := Option.map_eq_some_iff.mp opening
  have enough := (RustParserStream.bump_success s.state.input i e first).2.1
  rw [ClassRoute.controls_exact,ClassRoute.negate_exact im.cls] at entered
  dsimp only at entered
  have equal := Prod.mk.inj (Option.some.inj entered)
  by_cases negated : ClassLoop.negated ClassLoop.control s.state.input i = true
  · have second : ∃ caret, peek s.state.input (i+1) = some caret := by
      cases after : peek s.state.input (i+1) with
      | none =>
        simp [ClassLoop.negated,ClassLoop.control,after] at negated
      | some caret => exact ⟨caret,rfl⟩
    obtain ⟨caret,seen⟩ := second
    have bound := (RustParserStream.bump_success s.state.input (i+1) caret seen).2.1
    rw [negated] at equal
    have cursor : i + 2 = next := equal.2
    omega
  · rw [ite_eq_right negated] at equal
    omega

end RegexRel.SourceMatch.Trust.ClassEntry
