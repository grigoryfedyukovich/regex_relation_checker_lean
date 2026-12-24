module

public import RegexRel.SourceMatch.Trust.LiveBuild

/-! Allocation and release effects describe the live objects of a build.
The prior arena stays with the builder until the last check of a write.
At that check the pending label moves into the published arena. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

open CompilerRefusal (Attempt Policy)
open MatchRelC2Compile.Trace (Storage)
open RustNfaArena (Arena)
open RustAstAdapter (Expr CheckedSet)
open RustParserRecursive (Parsed)

inductive Owner where
  | tree (expression : Expr) (next bytes : Nat)
  | arena (contents : Arena)
  | argument (label : CheckedSet)
  deriving DecidableEq

def treeOwner (p : Policy) (tree : Parsed) : Owner := .tree tree.expr tree.next p.held

def clone : Build.Write → List Owner
  | .transition _ _ label => if label.val.isEmpty then [] else [.argument label]
  | _ => []

def BuildCut.owners (p : Policy) (tree : Parsed) (cut : BuildCut rs) : List Owner :=
  let pending := if cut.check = .argument then [] else clone cut.attempt.operation
  pending ++ [.arena cut.attempt.before.arena,treeOwner p tree]

def BuildCut.allocated (cut : BuildCut rs) : List Owner :=
  match cut.check with
  | .argument => clone cut.attempt.operation
  | .relocation => [.arena cut.attempt.after.arena]
  | _ => []

def BuildCut.released (cut : BuildCut rs) : List Owner :=
  match cut.check with
  | .relocation => clone cut.attempt.operation ++ [.arena cut.attempt.before.arena]
  | _ => []

def BuildCut.applyOwners (owned : List Owner) (cut : BuildCut rs) : List Owner :=
  cut.allocated ++ cut.released.foldl List.erase owned

private theorem release_prefix (own suffix : List Owner) :
    own.foldl List.erase (own ++ suffix) = suffix := by
  induction own with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append,List.foldl_cons,List.erase_cons_head] using ih

private theorem relocation_owners (p : Policy) (tree : Parsed) (a : Attempt rs) :
    (⟨a,.relocation⟩ : BuildCut rs).applyOwners ((⟨a,.relocation⟩ : BuildCut rs).owners p tree) =
      [.arena a.after.arena,treeOwner p tree] := by
  change [Owner.arena a.after.arena] ++
    (clone a.operation ++ [Owner.arena a.before.arena]).foldl List.erase
      (clone a.operation ++ [Owner.arena a.before.arena,treeOwner p tree]) = _
  have same : clone a.operation ++ [Owner.arena a.before.arena,treeOwner p tree] =
      (clone a.operation ++ [Owner.arena a.before.arena]) ++ [treeOwner p tree] := by
    simp [List.append_assoc]
  rw [same,release_prefix]
  rfl

private inductive OwnerFlow (p : Policy) (tree : Parsed) :
    List Owner → Plan (BuildCut (ArenaPlan.reserve tree)) α → Prop where
  | done (own out) : OwnerFlow p tree own (.done out)
  | issue {own cut resume} (same : cut.owners p tree = own)
      (later : OwnerFlow p tree (cut.applyOwners own) (resume ())) :
      OwnerFlow p tree own (.issue cut resume)

private theorem tracks_owners {p : Policy} {tree : Parsed} {finish : α → Storage (ArenaPlan.reserve tree)}
    {s : Storage (ArenaPlan.reserve tree)} {code : CompilerPrefix.Script (ArenaPlan.reserve tree) α}
    (tracked : CompilerRollback.Tracks finish s code) :
    OwnerFlow p tree [.arena s.arena,treeOwner p tree] (plan code) := by
  induction tracked with
  | absent s => exact .done _ _
  | value x => exact .done _ _
  | @step a resume appended later ih =>
    simp only [plan,BuildCut.expand,checks,List.map_cons,List.map_nil,Plan.walk]
    apply OwnerFlow.issue
    · rfl
    apply OwnerFlow.issue
    · rfl
    apply OwnerFlow.issue
    · rfl
    apply OwnerFlow.issue
    · rfl
    apply OwnerFlow.issue
    · rfl
    change OwnerFlow p tree
      ((⟨a,.relocation⟩ : BuildCut _).applyOwners ((⟨a,.relocation⟩ : BuildCut _).owners p tree)) _
    rw [relocation_owners]
    exact ih

private theorem OwnerFlow.denial {p : Policy} {tree : Parsed} {own : List Owner}
    {code : Plan (BuildCut (ArenaPlan.reserve tree)) α} (flow : OwnerFlow p tree own code)
    {paid : List (BuildCut (ArenaPlan.reserve tree))} {cut : BuildCut (ArenaPlan.reserve tree)}
    (refused : code.run (BuildCut.denied p) = ⟨paid,.error (.denied cut)⟩) :
    paid.foldl BuildCut.applyOwners own = cut.owners p tree := by
  induction flow generalizing paid with
  | done own out => cases out <;> cases refused
  | @issue own here resume same later ih =>
    cases h : here.denied p with
    | true =>
      simp only [Plan.run,h,↓reduceIte,Receipt.mk.injEq,Except.error.injEq,Fault.denied.injEq] at refused
      obtain ⟨rfl,rfl⟩ := refused
      exact same.symm
    | false =>
      cases ran : (resume ()).run (BuildCut.denied p) with
      | mk prior out =>
        simp only [Plan.run,h,Bool.false_eq_true,↓reduceIte,ran,Receipt.prepend,
          List.singleton_append,Receipt.mk.injEq] at refused
        obtain ⟨rfl,rfl⟩ := refused
        exact ih ran

def Event.applyOwners (p : Policy) (owned : List Owner) : Event → List Owner
  | .parse _ | .size .. => owned
  | .tree parsed => treeOwner p parsed :: owned
  | .openArena => .arena [] :: owned
  | .build _ cut => cut.applyOwners owned

/-- The inventory reconstructed by the paid prefix is exactly the cleanup
inventory at the rejected check. A paid argument remains owned through
each subsequent check up to publication of the proposed arena. -/
theorem live_owners {p : Policy} {parsePaidCuts : List ParserClassTimeline.Cut} {tree : Parsed}
    {paid : List Event} {cut : BuildCut (ArenaPlan.reserve tree)}
    (stopped : continueBuild p parsePaidCuts tree = ⟨paid,.error (.denied (.build tree cut))⟩) :
    paid.foldl (Event.applyOwners p) [] = cut.owners p tree := by
  cases ran : build p tree with
  | mk localPaid out =>
    cases out with
    | ok graph => simp [continueBuild,ran,Receipt.tag,Receipt.prepend,Except.mapError] at stopped
    | error fault =>
      cases fault with
      | invalidDomain =>
        simp [continueBuild,ran,Receipt.tag,Receipt.prepend,Except.mapError,Fault.map] at stopped
      | denied localCut =>
        simp only [continueBuild,ran,Receipt.tag,Receipt.prepend,Except.mapError,Fault.map,
          Receipt.mk.injEq,Except.error.injEq,Fault.denied.injEq] at stopped
        obtain ⟨rfl,same⟩ := stopped
        have cut_eq : localCut = cut := by cases same; rfl
        subst localCut
        have localOwners := (tracks_owners (p := p) (CompilerRollback.for_tree_tracks tree)).denial ran
        have parserReleased : (parsePaidCuts.map Event.parse).foldl (Event.applyOwners p) [] = [] := by
          induction parsePaidCuts with
          | nil => rfl
          | cons c cs ih => exact ih
        rw [List.append_assoc,List.foldl_append,parserReleased,List.cons_append,List.singleton_append,
          List.foldl_cons,List.foldl_cons,List.foldl_map]
        exact localOwners

end RegexRel.SourceMatch.Trust.LiveBuild
