module

public import RegexRel.SourceMatch.Trust.ClassFramesCore
public import RegexRel.SourceMatch.Trust.ClassEntryReach

/-! The initialized locals determine the release blocks used by each
failure or replacement. The returned trace preserves their order. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassFramesInventory

open ClassFramesCore (Pending Scan refusedFailure replace ofFault)
open ClassEntry (Issue Owned Member)
open ClassUnionStorage (Buffer)

inductive FailureSite : Nat → Owned → List (Nat × Nat) → Prop where
  | eof : FailureSite 14 .empty [(75,9)]
  | left : FailureSite 32 .empty [(75,9)]
  | right (l : ParserReleases.ClassAtom) : FailureSite 50 (.left l) [(74,34),(75,9)]
  | nonLiteral (l r : ParserReleases.ClassAtom) :
      FailureSite 55 (.both l r) [(73,53),(74,34),(75,9)]
  | reversed (l r : ParserReleases.ClassAtom) :
      FailureSite 64 (.both l r) [(73,53),(74,34),(75,9)]

theorem failure (start pc count : Nat) (acc : Buffer) (issue : Issue) (owned : Owned)
    (drops : List (Nat × Nat)) (site : FailureSite pc owned drops) :
    refusedFailure ParserReleases.canonical start pc count acc issue owned =
      some ⟨[],[],⟨[⟨.characterClass,start,pc,drops⟩],
        (ClassCleanup.rejectClass ClassCleanup.canonical "" start count
          owned.owners issue.source : RecursiveCleanup.Run RustParserClass.ClassWalk).events⟩,
        .error (ofFault issue.source) (fun _ => issue.source)⟩ := by
  cases site <;> rfl

theorem failure_reached (issue : Issue) (pc : Nat) (owned : Owned)
    (site : ClassEntry.Reached (.error pc issue owned)) : ∃ drops, FailureSite pc owned drops := by
  cases site
  · exact ⟨_,.left⟩
  · exact ⟨_,.right _⟩
  · exact ⟨_,.nonLiteral _ _⟩
  · exact ⟨_,.reversed _ _⟩

theorem replace_unit (start count : Nat) (req : Pending) (next : Buffer)
    (token : RegexSourceLanguage.ClassToken) (left : ParserReleases.ClassAtom) (cursor : Nat) :
    replace ParserReleases.canonical start count req ⟨(.unit token,left.set),cursor,left,none⟩ next =
      some (next,⟨[⟨.characterClass,start,70,[(70,9),(72,34)]⟩],
        [⟨.drop,70,ClassCleanup.accumulator count⟩,
         ⟨.transfer,71,ClassCleanup.accumulator (count+1)⟩,⟨.drop,72,ClassCleanup.left⟩]⟩) := rfl

theorem replace_range (start count : Nat) (req : Pending) (next : Buffer)
    (a b : RegexSourceLanguage.ClassToken) (value : CharClass)
    (left right : ParserReleases.ClassAtom) (cursor : Nat) :
    replace ParserReleases.canonical start count req ⟨(.range a b,value),cursor,left,some right⟩ next =
      some (next,⟨[⟨.characterClass,start,66,[(66,9),(67,91),(68,53),(72,34)]⟩],
        [⟨.drop,66,ClassCleanup.accumulator count⟩,⟨.transfer,67,ClassCleanup.accumulator (count+1)⟩,
         ⟨.drop,67,ClassCleanup.range⟩,⟨.drop,68,ClassCleanup.right⟩,⟨.drop,72,ClassCleanup.left⟩]⟩) := rfl

theorem replacement (start count : Nat) (req : Pending) (next : Buffer)
    (m : ClassEntry.Member) (site : ClassEntry.Reached (.commit m)) :
    ∃ history, replace ParserReleases.canonical start count req m next = some (next,history) ∧
      ClassCleanup.commit ClassCleanup.canonical m.entry.1 count = some history.events ∧
      history.returns.all (fun event => event.pc == 66 || event.pc == 70) = true ∧
      ∀ event ∈ history.returns, event.routine = .characterClass := by
  cases site
  · refine ⟨_,replace_unit _ _ _ _ _ _ _,rfl,rfl,?_⟩
    intro event present
    cases List.mem_singleton.mp present
    rfl
  · refine ⟨_,replace_range _ _ _ _ _ _ _ _ _ _,rfl,rfl,?_⟩
    intro event present
    cases List.mem_singleton.mp present
    rfl

end RegexRel.SourceMatch.Trust.ClassFramesInventory
