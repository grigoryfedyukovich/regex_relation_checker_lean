module

public import RegexRel.MatchRelG3CliRouteTable
public import RegexRel.SourceMatch.PublicCases
public import RegexRel.SourceMatch.Config
public import RegexRel.SourceMatch.ReportTamper

/-!
# Differential corpus for built-in Match

The rows cross the full decoded selection space with both alphabets.
The first ten fixtures also run against the unedited library. The last
four depend on the supplied clock, including a tie at the terminal read.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin.Cases

open RegexConfig (Selection)
open MatchRelG3CliInnerAliases (decodedSelections backends inners orientations)
open MatchRelG3RawNfa (NativeConfig)

def matrix : List (Selection × Alphabet) := decodedSelections ×ˢ ([.ascii,.unicode] : List Alphabet)

theorem selections_unique : decodedSelections.Nodup := by
  have bs : backends.Nodup := by decide
  have is : inners.Nodup := by decide
  have os : orientations.Nodup := by decide
  apply List.nodup_flatMap.mpr
  constructor
  · intro b _
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact os.map (by intro x y h; exact congrArg Selection.orientation h)
    · refine is.imp ?_
      intro i j ne s left right
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨p,_,h⟩ := List.mem_map.mp right
      exact ne (congrArg Selection.inner h.symm)
  · refine bs.imp ?_
    intro b c ne s left right
    obtain ⟨i,_,l⟩ := List.mem_flatMap.mp left
    obtain ⟨j,_,r⟩ := List.mem_flatMap.mp right
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨p,_,h⟩ := List.mem_map.mp r
    exact ne (congrArg Selection.backend h.symm)

theorem matrix_size : matrix.length = 324 := by
  rw [matrix, List.length_product, MatchRelG3CliInnerAliases.route_counts.1]
  rfl

theorem once (s : Selection) (a : Alphabet) : matrix.count (s,a) = 1 := by
  have unique : matrix.Nodup := selections_unique.product (by decide)
  have hit : (s,a) ∈ matrix :=
    List.mem_product.mpr ⟨MatchRelG3CliInnerAliases.all_decoded_choices s, by cases a <;> simp⟩
  rw [unique.count, ite_eq_left hit]

structure Fixture where
  pattern : String
  subject : String
  cap : UInt64
  tie : Nat

def ordinary : List Fixture :=
  [⟨"ab","ab",8,99⟩, ⟨"a","ba",1,99⟩, ⟨"a","ba",2,99⟩, ⟨"a*","aaaa",1,99⟩,
   ⟨"a*|a*b|a*b","aaa",1,99⟩, ⟨"a{2","a",8,99⟩, ⟨"a^","a",8,99⟩,
   ⟨"雪|🌊","🌊",8,99⟩, ⟨"","",1,99⟩, ⟨"ab","ac",8,99⟩]

def timed : List Fixture :=
  [⟨"ab","ab",1,0⟩, ⟨"a","ba",2,1⟩, ⟨"a","ab",2,1⟩, ⟨"ab","ab",8,2⟩]

def fixtures (controlled : Bool) := if controlled then ordinary ++ timed else ordinary

def Fixture.config (f : Fixture) (a : Alphabet) (controlled : Bool) : NativeConfig :=
  { alphabet := a, cap := f.cap, deadline := if controlled then 1 else 18446744073709551615,
    repeatLimit := 4 }

theorem observation_counts :
    (matrix ×ˢ fixtures false).length = 3240 ∧
    (matrix ×ˢ fixtures true).length = 4536 := by
  rw [List.length_product, List.length_product, matrix_size]
  exact ⟨rfl,rfl⟩

/-- One fixture for each kind of public return, preserving native row order. -/
def cliFixtures : List (Fixture × Nat) :=
  (fixtures true).zipIdx.filter fun pair => [0,1,5,6,9,10].contains pair.2

theorem cli_observation_count :
    (matrix ×ˢ (cliFixtures ×ˢ [true,false])).length = 3888 := by
  rw [List.length_product, List.length_product, matrix_size]
  rfl

theorem valid_config (f : Fixture) (b : Bool) (a : Alphabet) (h : f ∈ fixtures b) :
    RegexConfig.ValidConfig (f.config a b).values := by
  have positive : (fixtures b).all (fun x => decide (0 < x.cap.toNat)) = true := by
    cases b <;> decide +kernel
  simp only [RegexConfig.ValidConfig, NativeConfig.values, Fixture.config]
  refine ⟨by decide, of_decide_eq_true (List.all_eq_true.mp positive f h), by decide, ?_⟩
  cases b <;> decide

theorem clock_valid (f : Fixture) (b : Bool) (h : f ∈ fixtures b) :
    (Public.Cases.time f.tie).Valid f.subject.length := by
  apply Public.Cases.valid
  have small : (fixtures b).all (fun x => decide (x.subject.length < 2^64)) = true := by
    cases b <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp small f h)

def reversed (s : String) := String.ofList s.toList.reverse

/-- In the mutant, replay accepts the decision on the original subject.
Its successful validation still exposes the reversed value. This makes a
separate check of the returned witness necessary. -/
theorem leaked_witness_survives (m : MatchRelA4Matches.Methods) (timing : MatchJSON.Measured)
    (g : RustNfaArena.Nfa) (slots : Nat) (s : String) (r : MatchReport.Record)
    (played : Report.replay m slots g s = some true) (different : reversed s ≠ s)
    (room : (MatchReport.commitCheck r timing.validationMs).total < 2^128) :
    let draft := {r with verdict := .yes, witness := some (MatchReport.makeWitness (reversed s))}
    let checked := MatchReport.commitCheck draft timing.validationMs
    Report.validate m timing g slots s draft = some (checked, .ok ()) ∧
      checked.witness = some (MatchReport.makeWitness (reversed s)) ∧
      checked.witness ≠ some (MatchReport.makeWitness s) := by
  intro draft checked
  refine ⟨?_, rfl, ?_⟩
  · rw [Report.matched_replay m timing g slots s draft true rfl played]
    exact ite_eq_left room
  · change some (MatchReport.makeWitness (reversed s)) ≠ some (MatchReport.makeWitness s)
    simp only [ne_eq, Option.some.injEq, MatchReport.witness_inj]
    exact different

end RegexRel.SourceMatch.Builtin.Cases
