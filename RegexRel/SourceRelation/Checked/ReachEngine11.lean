module

public import RegexRel.SourceMatch.Trust.Reach

/-! MIR call and callback extraction for the canonical relation routes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Reach11

open SourceMatch
open SourceMatch.Trust
open Reach (Target)

abbrev Body := PublicPin.Body

structure Row where
  first : Nat
  parent : Option Nat
  targets : List Target

def Row.operations (row : Row) : List String :=
  row.targets.filterMap fun
    | .operation name => some name
    | _ => none

/-- Rust prints trait-qualified promotions with spaces in the path. -/
def traitPromotions (line : String) : List String :=
  ((Reach.splitChars "const ".toList line.toList).drop 1).filterMap fun rest => do
    guard (rest.head? == some '<')
    let stem :: suffix :: _ := Reach.splitChars "::promoted[".toList rest | none
    guard (stem.any Char.isWhitespace)
    let number := suffix.takeWhile Char.isDigit
    guard (!number.isEmpty && suffix[number.length]? == some ']')
    return String.ofList stem ++ "::promoted[" ++ String.ofList number ++ "]"

/-- A direct call, an explicit closure or function item, and a promoted
constant all retain their individual edges. Callbacks passed implicitly by
library trait resolution are supplied by the operation's hook table. -/
def blockTargets (resolve : String → List Target) (reference : String → List Target)
    (block : PublicPin.Block) : List Target :=
  let resolveRef (target : Target) :=
    match target with
    | .unresolved name => reference name
    | other => [other]
  let term := block.terminator
  let calls := match Reach.assignments term with
    | some name => resolve name ++ (Reach.functionRefs name).flatMap resolveRef
    | none => if Reach.control term then [] else [.unresolved term]
  calls ++ (block.statements ++ [term]).flatMap fun line =>
    (Reach.closureRefs line ++ Reach.promotedRefs line).flatMap resolveRef ++
      (traitPromotions line).flatMap reference

def checkRow (bodyAt : Nat → Option Body) (bodyTargets : Body → List Target) (row : Row) :
    Bool :=
  match bodyAt row.first with
  | some body => (bodyTargets body).eraseDups == row.targets
  | none => false

theorem checkRow_sound {bodyAt : Nat → Option Body} {bodyTargets : Body → List Target}
    {row : Row} (ok : checkRow bodyAt bodyTargets row = true) :
    ∃ body, bodyAt row.first = some body ∧
      ∀ target, target ∈ bodyTargets body ↔ target ∈ row.targets := by
  unfold checkRow at ok
  split at ok
  · rename_i body lookup
    have targets := beq_iff_eq.mp ok
    exact ⟨body, lookup, fun target => by rw [← targets, List.mem_eraseDups]⟩
  · contradiction

/-- Each predecessor must appear earlier in the table and actually contain
the indicated edge. A row without a predecessor must be an entry. -/
def checkTree (roots : List Nat) (prior : List Row) : List Row → Bool
  | [] => true
  | row :: rest =>
    let rooted := match row.parent with
      | none => roots.contains row.first
      | some source => prior.any fun p =>
          p.first == source && p.targets.contains (.body row.first)
    rooted && checkTree roots (row :: prior) rest

/-- A coverage statement for all transitive descendants of any entry in
the selected MIR projection. -/
inductive Reached (roots : List Nat) (bodyAt : Nat → Option Body)
    (bodyTargets : Body → List Target) : Nat → Prop where
  | entry {first} : first ∈ roots → Reached roots bodyAt bodyTargets first
  | call {first next body} :
      Reached roots bodyAt bodyTargets first →
      bodyAt first = some body → .body next ∈ bodyTargets body →
      Reached roots bodyAt bodyTargets next

theorem checkTree_sound {roots : List Nat} {bodyAt : Nat → Option Body}
    {bodyTargets : Body → List Target} {route prior : List Row}
    (rowsValid : ∀ row ∈ route ++ prior, checkRow bodyAt bodyTargets row = true)
    (known : ∀ row ∈ prior, Reached roots bodyAt bodyTargets row.first)
    (ok : checkTree roots prior route = true) :
    ∀ row ∈ route, Reached roots bodyAt bodyTargets row.first := by
  induction route generalizing prior with
  | nil => simp
  | cons head tail ih =>
    simp only [checkTree, Bool.and_eq_true] at ok
    obtain ⟨headOk, tailOk⟩ := ok
    have reachesHead : Reached roots bodyAt bodyTargets head.first := by
      cases h : head.parent with
      | none =>
        exact .entry (by simpa [h] using headOk)
      | some source =>
        simp only [h, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at headOk
        obtain ⟨p, priorMem, _, edge⟩ := headOk
        obtain ⟨b, lookup, targets⟩ := checkRow_sound
          (rowsValid p (List.mem_append_right _ priorMem))
        exact .call (known p priorMem) lookup ((targets _).mpr (List.contains_iff_mem.mp edge))
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact reachesHead
    · have tailValid : ∀ p ∈ tail ++ head :: prior, checkRow bodyAt bodyTargets p = true := by
        intro p pMem
        rcases List.mem_append.mp pMem with pTail | pPrior
        · exact rowsValid p (List.mem_append_left _ (List.mem_cons_of_mem _ pTail))
        · rcases List.mem_cons.mp pPrior with h | old
          · exact rowsValid p (List.mem_append_left _ (List.mem_cons.mpr (.inl h)))
          · exact rowsValid p (List.mem_append_right _ old)
      have knownTail : ∀ p ∈ head :: prior, Reached roots bodyAt bodyTargets p.first := by
        intro p pMem
        rcases List.mem_cons.mp pMem with rfl | old
        · exact reachesHead
        · exact known p old
      exact ih tailValid knownTail tailOk row tailMem

end RegexRel.SourceRelation.Checked.Reach11
