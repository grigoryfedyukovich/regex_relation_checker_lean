module
public import RegexRel.SourceMatch.Trust.JournalStack

/-! The class context identifies the source cursor even when its
preparation fails before the first successful publication. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalClass
open Journal (Receipt Halt Context walk context)
open ParserClassTimeline (classCall Cut)
open SiteSteps (Env)
variable {mir : String}

def enter (c : Env mir) (parents : List Context) (i : Nat) (k : Unit → Receipt α) :=
  walk c.fails (.member i :: parents) (c.cost (classCall i)) k

theorem observe (c : Env mir) (parents : List Context) (i : Nat) (k : Unit → Receipt α) :
    (enter c parents i k).erase = SiteAtom.reserve c i (fun _ => (k ()).erase) := by
  rw [enter,Journal.erase_walk,SiteAtom.reserve_exact,Env.walk_exact,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem rejected_union (c : Env mir) (parents : List Context) (i block slots bytes : Nat)
    (failed : (c.cost (classCall i)).find? c.fails = some (.union i block slots bytes))
    (k : Unit → Receipt α) :
    c.bytes < bytes ∧
    enter c parents i k =
      ⟨(c.cost (classCall i)).takeWhile (fun op => !c.fails op),
        .error ⟨.union i block slots bytes,.member i :: .member i :: parents⟩⟩ := by
  obtain ⟨_,_,bad,_⟩ := Journal.split_first c.fails _ _ failed
  exact ⟨of_decide_eq_true bad,Journal.stopped _ _ _ _ failed k⟩

theorem rejected_publication (c : Env mir) (parents : List Context) (i : Nat)
    (cut : ClassPublicationTimeline.Cut)
    (failed : (c.cost (classCall i)).find? c.fails = some (.close i cut))
    (k : Unit → Receipt α) :
    c.bytes < cut.bytes ∧
    enter c parents i k =
      ⟨(c.cost (classCall i)).takeWhile (fun op => !c.fails op),
        .error ⟨.close i cut,.publish i :: .member i :: parents⟩⟩ := by
  obtain ⟨_,_,bad,_⟩ := Journal.split_first c.fails _ _ failed
  exact ⟨of_decide_eq_true bad,Journal.stopped _ _ _ _ failed k⟩
end RegexRel.SourceMatch.Trust.JournalClass
