module

public import RegexRel.SourceMatch.Trust.LiveBuildOwners
public import RegexRel.SourceMatch.Trust.SizeCheck

/-! The size program consumes the returned tree before initializing the
builder. A rejected depth or state limit leaves the parsed value live and
reports the typed size error at that check. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

open CompilerRefusal (Policy)
open RustParserRecursive (Parsed)

abbrev SizedFragment (tree : Parsed) := Nat × MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)

def sizePlan (cap : Nat) (tree : Parsed) (count : Except Size.Refusal Nat) : Plan Event (SizedFragment tree) :=
  .issue (.size cap count) fun _ =>
    match count with
    | .error _ => .done none
    | .ok n => .issue .openArena fun _ =>
      (((plan (CompilerPrefix.forTree tree)).mapCuts (Event.build tree)).mapValue fun f => (n,f))

def continueSized {rows : List String} (size : SizeCheck.Program rows) (cap : Nat)
    (p : Policy) (paid : List ParserClassTimeline.Cut) (tree : Parsed) : Receipt Event (SizedFragment tree) :=
  ((sizePlan cap tree (size.run tree.expr cap)).run (Event.denied (fun _ => 0) 0 p)).prepend
    (paid.map Event.parse ++ [.tree tree])

def sizedReference {rows : List String} (size : SizeCheck.Program rows) (cap : Nat)
    (parse : List ParserClassTimeline.Cut) (tree : Parsed) : List Event :=
  parse.map Event.parse ++ .tree tree :: (sizePlan cap tree (size.run tree.expr cap)).reference

theorem size_plan_limits (limits : ParserAllocation.Site → Nat) (bytes : Nat) (p : Policy)
    (cap : Nat) (tree : Parsed) (count : Except Size.Refusal Nat) :
    (sizePlan cap tree count).run (Event.denied limits bytes p) =
      (sizePlan cap tree count).run (Event.denied (fun _ => 0) 0 p) := by
  cases count with
  | error => rfl
  | ok n =>
    simp only [sizePlan,Plan.run,Event.denied,Bool.false_eq_true,↓reduceIte,
      Plan.run_mapValue,Plan.run_mapCuts]

theorem sized_first_denial {rows : List String} (size : SizeCheck.Program rows) (cap : Nat)
    (limits : ParserAllocation.Site → Nat) (bytes : Nat) (p : Policy)
    (parsePaid : List ParserClassTimeline.Cut) (tree : Parsed)
    (admitted : ∀ c ∈ parsePaid, ParserClassTimeline.denied limits bytes c = false)
    (paid : List Event) (cut : Event) :
    continueSized size cap p parsePaid tree = ⟨paid,.error (.denied cut)⟩ ↔
      FirstDenial (Event.denied limits bytes p) (sizedReference size cap parsePaid tree) paid cut := by
  let prior := parsePaid.map Event.parse ++ [.tree tree]
  let code := Plan.walk prior fun _ => sizePlan cap tree (size.run tree.expr cap)
  let deny := Event.denied limits bytes p
  have good : ∀ c ∈ prior, deny c = false := by
    intro c found
    rcases List.mem_append.mp found with parsed | transferred
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp parsed
      exact admitted q mem
    · obtain rfl := List.mem_singleton.mp transferred
      rfl
  have run : code.run deny = continueSized size cap p parsePaid tree := by
    dsimp only [code,deny]
    rw [Plan.run_walk_admitted _ _ _ good,size_plan_limits]
    rfl
  have schedule : code.reference = sizedReference size cap parsePaid tree := by
    dsimp only [code]
    rw [Plan.reference_walk]
    simp [prior,sizedReference,List.append_assoc]
  rw [← run,← schedule]
  exact Plan.first_denial deny code paid cut

theorem size_refused {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (p : Policy)
    (paid : List ParserClassTimeline.Cut) (tree : Parsed) {reason : Size.Refusal}
    (stopped : Size.required tree.expr cap = .error reason) :
    continueSized size cap p paid tree =
      ⟨paid.map Event.parse ++ [.tree tree],.error (.denied (.size cap (.error reason)))⟩ := by
  simp [continueSized,size.run_eq,stopped,sizePlan,Plan.run,Event.denied,Receipt.prepend]

theorem size_admitted {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (p : Policy)
    (paid : List ParserClassTimeline.Cut) (tree : Parsed) {n : Nat}
    (counted : Size.required tree.expr cap = .ok n) :
    continueSized size cap p paid tree =
      (((build p tree).tag (Event.build tree)).map (n,·)).prepend
        (paid.map Event.parse ++ [.tree tree,.size cap (.ok n),.openArena]) := by
  simp only [continueSized,size.run_eq,counted,sizePlan,Plan.run,Event.denied,
    Bool.false_eq_true,↓reduceIte,Plan.run_mapValue,Plan.run_mapCuts]
  simp [Receipt.prepend,List.append_assoc,build]

theorem sized_graph {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (p : Policy)
    (parsePaid : List ParserClassTimeline.Cut) (tree : Parsed) {n : Nat}
    {f : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)}
    (finished : (continueSized size cap p parsePaid tree).output = .ok (n,f)) :
    Size.required tree.expr cap = .ok n ∧ Build.run (ArenaPlan.reserve tree) tree = some f.graph := by
  cases result : Size.required tree.expr cap with
  | error fault => simp [size_refused size cap p parsePaid tree result] at finished
  | ok count =>
    rw [size_admitted size cap p parsePaid tree result] at finished
    cases built : (build p tree).output with
    | error fault => simp [Receipt.prepend,Receipt.tag,Receipt.map,Except.mapError,Except.map,built] at finished
    | ok fragment =>
      simp only [Receipt.prepend,Receipt.tag,Receipt.map,built,Except.mapError,Except.map,
        Except.ok.injEq,Prod.mk.injEq] at finished
      obtain ⟨rfl,rfl⟩ := finished
      exact ⟨rfl,built_graph built⟩

theorem size_live_owners {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (p : Policy)
    (parsePaid : List ParserClassTimeline.Cut) (tree : Parsed) {reason : Size.Refusal}
    (stopped : Size.required tree.expr cap = .error reason) :
    ((continueSized size cap p parsePaid tree).paid.foldl (Event.applyOwners p) []) = [treeOwner p tree] := by
  rw [size_refused size cap p parsePaid tree stopped]
  simp only [List.foldl_append,List.foldl_map]
  have cleared : parsePaid.foldl (fun xs cut => Event.applyOwners p xs (.parse cut)) [] = [] := by
    induction parsePaid with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [cleared]
  rfl

theorem sized_live_owners {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (p : Policy)
    (parsePaid : List ParserClassTimeline.Cut) (tree : Parsed)
    {paid : List Event} {cut : BuildCut (ArenaPlan.reserve tree)}
    (stopped : continueSized size cap p parsePaid tree = ⟨paid,.error (.denied (.build tree cut))⟩) :
    paid.foldl (Event.applyOwners p) [] = cut.owners p tree := by
  cases result : Size.required tree.expr cap with
  | error fault =>
    simp [size_refused size cap p parsePaid tree result] at stopped
  | ok n =>
    rw [size_admitted size cap p parsePaid tree result] at stopped
    cases built : build p tree with
    | mk localPaid out =>
      cases out with
      | ok graph => simp [built,Receipt.tag,Receipt.map,Receipt.prepend,Except.mapError,Except.map] at stopped
      | error fault =>
        cases fault with
        | invalidDomain =>
          simp [built,Receipt.tag,Receipt.map,Receipt.prepend,Except.mapError,Except.map,Fault.map] at stopped
        | denied localCut =>
          simp only [built,Receipt.tag,Receipt.map,Receipt.prepend,Except.mapError,Except.map,
            Fault.map,Receipt.mk.injEq,Except.error.injEq,Fault.denied.injEq] at stopped
          obtain ⟨rfl,same⟩ := stopped
          have cut_eq : localCut = cut := by cases same; rfl
          subst localCut
          have ordinary : continueBuild p parsePaid tree =
              ⟨(parsePaid.map Event.parse ++ [.tree tree,.openArena]) ++ localPaid.map (Event.build tree),
                .error (.denied (.build tree cut))⟩ := by
            simp [continueBuild,built,Receipt.tag,Receipt.prepend,Except.mapError,Fault.map]
          simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,Event.applyOwners] using live_owners ordinary

end RegexRel.SourceMatch.Trust.LiveBuild
