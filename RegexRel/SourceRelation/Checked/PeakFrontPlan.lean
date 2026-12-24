module

public import RegexRel.SourceRelation.Checked.PeakCounts
public import RegexRel.SourceRelation.Checked.PeakBuilder
public import RegexRel.SourceRelation.Checked.PeakFrontend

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


open SourceMatch.Resource (parserBytes)
open FrontendStorage (ast parsePeak buildPeak tree)

def frontReserve (bytes left right : Nat) : Nat :=
  max (frontendBound bytes) (builderBytes bytes left right)

theorem frontReserve_width {bytes l r : Nat} (input : bytes ≤ 2 * 2^20)
    (left : l ≤ 2^20) (right : r ≤ 2^20) :
    frontReserve bytes l r < 2^60 :=
  max_lt (frontendBound_width input) (builderBytes_width input left right)

theorem payload_le_parserBound {s : String} {bytes : Nat} (le : s.utf8ByteSize ≤ bytes) :
    parserBytes s ≤ parserBound bytes :=
  ((parser_payload_le_input s).trans (parserPayloadBound_mono le)).trans (Nat.le_add_right _ _)

/-- The first pattern is still owned during parsing of the second. -/
theorem read_reserves (read : Guarded.read cfg x = .ok q) :
    parsePeak x q ≤ frontendBound (inputBytes x) ∧ ast q ≤ builderTreesBytes (inputBytes x) := by
  cases x with
  | empty text =>
    unfold Guarded.read at read
    cases parsed : Guarded.parse cfg text with
    | error e => simp [parsed] at read
    | ok tree =>
      simp only [parsed, Except.ok.injEq] at read
      subst q
      exact ⟨(payload_le_parserBound (s := text) le_rfl).trans (Nat.le_add_left _ _),
        builder_tree_bytes ((Parse.run_ok ..).mpr (Guarded.parse_ok parsed))⟩
  | pair kind left right =>
    unfold Guarded.read at read
    cases l : Guarded.parse cfg left with
    | error e => simp [l] at read
    | ok first =>
      cases r : Guarded.parse cfg right with
      | error e => simp [l,r] at read
      | ok second =>
        simp only [l,r,Except.ok.injEq] at read
        subst q
        have h := input_contains (.pair kind left right)
        have hl := h left (by simp [Guarded.texts])
        have hr := h right (by simp [Guarded.texts])
        exact ⟨max_le ((payload_le_parserBound hl).trans (Nat.le_add_left _ _))
          (Nat.add_le_add ((guarded_ast_le l).trans (astBound_mono hl)) (payload_le_parserBound hr)),
          builder_trees_bytes ((Parse.run_ok ..).mpr (Guarded.parse_ok l))
            ((Parse.run_ok ..).mpr (Guarded.parse_ok r))⟩

theorem build_reserve (cap : Nat) (q : QueryInput) :
    buildPeak (Size.arena cap) q ≤
      max (moveBytes (leftStates q)) (graphBytes (leftStates q) + moveBytes (rightStates q)) := by
  cases q with
  | single a =>
    exact le_max_of_le_left (peakBytes_le (rs := Size.arena cap) (tree := tree a) le_rfl)
  | paired k a d =>
    exact max_le_max (peakBytes_le (rs := Size.arena cap) (tree := tree a) le_rfl)
      (Nat.add_le_add (plannedBytes_le (rs := Size.arena cap) (tree := tree a) le_rfl)
        (peakBytes_le (rs := Size.arena cap) (tree := tree d) le_rfl))

theorem front_check (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q ms) :
    FrontendStorage.guard (Size.arena cfg.cap.toNat) x q
      (frontReserve (inputBytes x) (leftStates q) (rightStates q)) = true := by
  obtain ⟨l,r⟩ := state_widths adm
  obtain ⟨parse,trees⟩ := read_reserves read
  exact (FrontendStorage.guard_iff ..).mpr ⟨frontend_static scope adm,
    (frontReserve_width (input_width scope) (l.trans scope.cap.2) (r.trans scope.cap.2)).trans
      (by decide), max_le_max parse (Nat.add_le_add trees (build_reserve _ q))⟩

theorem front_covered (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q ms)
    (built : prepare (Size.arena cfg.cap.toNat) q = some b) :
    FrontendStorage.Covered (Size.arena cfg.cap.toNat) x q b
      (frontReserve (inputBytes x) (leftStates q) (rightStates q)) := by
  obtain ⟨other,ran,covered⟩ := FrontendStorage.sound (cfg := cfg)
    (Guarded.read_model read) (front_check scope read adm)
  cases Option.some.inj (ran.symm.trans built)
  exact covered

end RegexRel.SourceRelation.Checked.Peak
