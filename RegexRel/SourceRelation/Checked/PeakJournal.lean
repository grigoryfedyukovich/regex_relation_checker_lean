module

public import RegexRel.SourceRelation.Checked.PeakFrontPlan

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open RustSearchMachine (stateCount)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {cfg : NativeConfig} {q : QueryInput} {x : Request} {ms cap : Nat}
  {b : Prepared} {pin : Canonical.Capture}


open FrontendStorage (ast)
open SourceMatch.Resource

/-- Enumerate the complete M18 reference schedule, including each
argument, capacity and relocation check. No budget test truncates it. -/
def compilerEvents (held : Nat) (tree : Parsed) : List Nat :=
  let p : CompilerRefusal.Policy := ⟨ArenaPlan.reserve tree,wordMax,held⟩
  (LiveBuild.plan (CompilerPrefix.forTree tree)).reference.map (builderCutBytes p)

theorem compilerEvents_le {s : String} {tree : Parsed} (parsed : Guarded.parse cfg s = .ok tree)
    (fits : stateCost wordMax tree.expr ≤ cfg.cap.toNat) (small : cfg.cap.toNat ≤ 2^20)
    (held n : Nat) (visit : n ∈ compilerEvents held tree) :
    n ≤ held + moveBytes (stateCost wordMax tree.expr) := by
  have room := Size.space_of_state_le (tree := tree) fits small
  have valid : ArenaPlan.space (ArenaPlan.reserve tree) tree = true :=
    (ArenaPlan.space_iff ..).mpr ⟨rfl,⟨le_rfl,room.1.2.1,le_rfl⟩,room.2⟩
  obtain ⟨frag,collected,_,_,bounded⟩ := FrontendLifetime.Compiler.planned_cuts
    ((Parse.run_ok ..).mpr (Guarded.parse_ok parsed)) valid
  obtain ⟨cut,reference,rfl⟩ := List.mem_map.mp visit
  rw [LiveBuild.plan_reference,CompilerPrefix.for_tree_schedule tree collected] at reference
  obtain ⟨a,inTrace,expanded⟩ := List.mem_flatMap.mp reference
  have same : a = cut.attempt := by
    obtain ⟨c,_,eq⟩ := List.mem_map.mp (show cut ∈ LiveBuild.checks.map (⟨a,·⟩) from expanded)
    exact congrArg LiveBuild.BuildCut.attempt eq
  exact (builder_cut_planned _ (same ▸ inTrace) bounded).trans
    (Nat.add_le_add_left (peakBytes_le le_rfl) _)

/-- The transfer and size checks own all the syntax trees. During a
second build the first arena stays resident at its settled charge. -/
def buildMoments (q : QueryInput) : List Nat :=
  let trees := ast q
  match q with
  | .single a => [trees,trees] ++ compilerEvents trees (FrontendStorage.tree a)
  | .paired _ a b =>
    let first := FrontendStorage.tree a
    let both := trees + Build.plannedBytes (ArenaPlan.reserve first) first
    [trees,trees,trees] ++ compilerEvents trees first ++ [both] ++
      compilerEvents both (FrontendStorage.tree b)

theorem buildMoments_le (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q ms)
    (n : Nat) (visit : n ∈ buildMoments q) :
    n ≤ builderBytes (inputBytes x) (leftStates q) (rightStates q) := by
  have trees := (read_reserves read).2
  have first := builder_left_fit (l := leftStates q) (r := rightStates q) trees
  have start := (Nat.le_add_right _ _).trans first
  obtain ⟨left,right⟩ := state_widths adm
  clear adm
  cases x with
  | empty s =>
    unfold Guarded.read at read
    cases a : Guarded.parse cfg s with
    | error => simp [a] at read
    | ok t =>
      simp only [a,Except.ok.injEq] at read
      subst q
      simp only [buildMoments,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at visit
      rcases visit with (rfl | rfl) | h
      · exact start
      · exact start
      · exact (compilerEvents_le a left scope.cap.2 _ _ h).trans first
  | pair k l r =>
    unfold Guarded.read at read
    cases a : Guarded.parse cfg l with
    | error => simp [a] at read
    | ok t =>
      cases b : Guarded.parse cfg r with
      | error => simp [a,b] at read
      | ok u =>
        simp only [a,b,Except.ok.injEq] at read
        subst q
        have last := builder_right_fit (r := stateCost wordMax u.expr) le_rfl trees
          (plannedBytes_le (rs := ArenaPlan.reserve t) (tree := t) (n := stateCost wordMax t.expr) le_rfl)
        simp only [buildMoments,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at visit
        rcases visit with (((rfl | rfl | rfl) | h) | rfl) | h
        · exact start
        · exact start
        · exact start
        · exact (compilerEvents_le a left scope.cap.2 _ _ h).trans first
        · exact (Nat.le_add_right _ _).trans last
        · exact (compilerEvents_le b right scope.cap.2 _ _ h).trans last

end RegexRel.SourceRelation.Checked.Peak
