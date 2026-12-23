module

public import RegexRel.SourceMatch.Trust.ClassEntryProgress
public import RegexRel.SourceMatch.Trust.ClassScannerStorage

/-! Record the initialized locals at the selected member continuation.
A successful unit keeps one atom, while a successful range keeps both. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassEntry

open RegexSourceLanguage (Policy)

inductive Reached : Read → Prop where
  | leftFailure (issue : Issue) : Reached (.error 32 issue .empty)
  | rightFailure (issue : Issue) (left : ParserReleases.ClassAtom) :
      Reached (.error 50 issue (.left left))
  | nonLiteral (issue : Issue) (left right : ParserReleases.ClassAtom) :
      Reached (.error 55 issue (.both left right))
  | reversed (issue : Issue) (left right : ParserReleases.ClassAtom) :
      Reached (.error 64 issue (.both left right))
  | unit (tok : RegexSourceLanguage.ClassToken) (left : ParserReleases.ClassAtom) (next : Nat) :
      Reached (.commit ⟨(.unit tok,left.set),next,left,none⟩)
  | range (a b : RegexSourceLanguage.ClassToken) (value : CharClass)
      (left right : ParserReleases.ClassAtom) (next : Nat) :
      Reached (.commit ⟨(.range a b,value),next,left,some right⟩)

theorem select_reached (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : Reached (select im policy s seen i) := by
  unfold select
  split
  · unfold incomplete
    dsimp only
    split
    · exact .leftFailure _
    · split
      · exact .leftFailure _
      · exact .rightFailure _ _
  · rename_i tok next _
    cases tok with
    | unit tok =>
      unfold complete
      dsimp only
      split
      · exact .leftFailure _
      · exact .unit _ _ _
    | range a b =>
      unfold complete
      dsimp only
      split
      · exact .leftFailure _
      · split
        · exact .rightFailure _ _
        · split
          · exact .range _ _ _ _ _ _
          · rename_i hit _
            cases hit.why <;> first | exact .nonLiteral _ _ _ | exact .reversed _ _ _

theorem select_typed (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) (member : Member)
    (read : select im policy s seen i = .commit member) :
    ClassScannerStorage.Typed policy member.entry := by
  have check := select_observe im policy s seen i
  rw [read] at check
  unfold reference at check
  split at check
  · contradiction
  · rename_i tok k _
    cases interpreted : (ClassCleanup.member im policy s.state.input (!seen) i k tok).output with
    | error hit => rw [interpreted] at check; contradiction
    | ok result =>
      rw [interpreted] at check
      rw [(Prod.mk.inj (Except.ok.inj check)).1]
      exact ClassScannerStorage.member_typed _ _ _ _ _ _ _ _ interpreted

inductive Legacy where
  | error (fault : ParserSites.Fault) (owned : List RecursiveCleanup.Owner)
  | member (entry : RegexSourceLanguage.ClassItem × CharClass) (next : Nat)

def Read.legacy : Read → Legacy
  | .error _ issue owned => .error issue.source owned.owners
  | .commit member => .member member.entry member.next

def Legacy.ofView (view : Except ParserSites.Fault ((RegexSourceLanguage.ClassItem × CharClass) × Nat))
    (owners : List RecursiveCleanup.Owner) : Legacy :=
  match view with
  | .error fault => .error fault owners
  | .ok (entry,next) => .member entry next

theorem Read.legacy_view (read : Read) : read.legacy = Legacy.ofView read.observe read.owners := by
  cases read <;> rfl

def legacySelect (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : Legacy :=
  match ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
  | none =>
    let (fault,owned) := ClassCleanup.incomplete im policy s (!seen) i
    .error fault owned
  | some (tok,k) =>
    let called := ClassCleanup.member im policy s.state.input (!seen) i k tok
    match called.output with
    | .error hit => .error ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩
        called.temporary
    | .ok value => .member (tok,value) k

theorem select_legacy (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : (select im policy s seen i).legacy = legacySelect im policy s seen i := by
  unfold select legacySelect
  cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
  | none =>
    obtain ⟨view,owners⟩ := incomplete_exact im policy s (!seen) i
    rw [Read.legacy_view,view,owners]
    cases ClassCleanup.incomplete im policy s (!seen) i
    rfl
  | some pair =>
    obtain ⟨tok,k⟩ := pair
    obtain ⟨view,owners⟩ := complete_exact im policy s (!seen) i k tok
    rw [Read.legacy_view,view,owners]
    dsimp only
    cases (ClassCleanup.member im policy s.state.input (!seen) i k tok).output <;> rfl

end RegexRel.SourceMatch.Trust.ClassEntry
