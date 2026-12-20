module

public import RegexRel.SourceMatch.PublicPinBodies
public import RegexRel.SourceMatch.PublicPinFiles

/-!
# Admission of the pinned public Match route

A successful load witnesses both exact executable projections, checks all
basic-block references, verifies the selected source spans and carries the
existing M7 load result unchanged. The inventory includes the unused arms
of shared dispatchers. Pinning an arm does not assert that the route takes
that arm. Identity of the full build inputs is separately checked by the
fresh emission procedure.
-/

@[expose] public section
namespace RegexRel.SourceMatch.PublicPin

/-- The pinned terminators use `bb` only as a basic block label prefix.
A missing numeral in a reference is a failed check. -/
def Block.destinations (op : Block) : List (Option Nat) :=
  ((op.terminator.splitOn "bb").drop 1).map fun tail =>
    (tail.takeWhile Char.isDigit).copy.toNat?

def Body.closed (b : Body) : Bool :=
  b.blocks.all fun op => op.destinations.all fun
    | some i => i < b.blocks.length
    | none => false

theorem Body.closed_iff {b : Body} :
    b.closed = true ↔ ∀ op ∈ b.blocks, ∀ t ∈ op.destinations,
      ∃ i, t = some i ∧ i < b.blocks.length := by
  simp only [closed, List.all_eq_true]
  constructor
  · intro ok op mem t dest
    have h := ok op mem t dest
    cases t <;> simp_all
  · intro ok op mem t dest
    obtain ⟨i, rfl, lt⟩ := ok op mem t dest
    simpa using lt

def verifyFiles (f : Files) : Bool :=
  files.all fun file =>
    NfaPin.checkSource file.spans (file.read f) && file.identical f

def Verified (f : Files) : Prop :=
  ∀ a ∈ files, NfaPin.checkSource a.spans (a.read f) = true ∧
    (a.read f).size = a.size ∧ Digest.sha256 (a.read f) = a.digest

theorem files_iff {f} : verifyFiles f = true ↔ Verified f := by
  simp only [verifyFiles, Verified, List.all_eq_true, Bool.and_eq_true, File.identical_iff]

def load (f : Files) : Option MatchRelA1MirDecode.Lookup :=
  if checkImage f.nfa.mir pinBodies && checkImage f.cli cliBodies &&
      (pinBodies ++ cliBodies).all Body.closed && verifyFiles f then
    NfaPin.load f.nfa
  else none

theorem load_iff {f : Files} {p} :
    load f = some p ↔
      Image f.nfa.mir pinBodies ∧ Image f.cli cliBodies ∧
      (∀ b ∈ pinBodies ++ cliBodies, b.closed = true) ∧
      Verified f ∧ NfaPin.load f.nfa = some p := by
  simp only [load, Bool.and_eq_true, image_iff, List.all_eq_true, files_iff, and_assoc]
  split
  · rename_i h
    simp only [Bool.and_eq_true, image_iff, List.all_eq_true, files_iff, and_assoc] at h
    exact ⟨fun ok => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ok⟩, fun x => x.2.2.2.2⟩
  · rename_i h
    simp only [Bool.and_eq_true, image_iff, List.all_eq_true, files_iff, and_assoc] at h
    exact ⟨fun no => by contradiction, fun x => False.elim
      (h ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)⟩

theorem nfa_bound {files : Files} {p} (ok : load files = some p) :
    NfaPin.load files.nfa = some p := (load_iff.mp ok).2.2.2.2

theorem library_bound {f : Files} {p} (ok : load f = some p) :
    Image f.nfa.mir pinBodies := (load_iff.mp ok).1

theorem cli_bound {f : Files} {p} (ok : load f = some p) :
    Image f.cli cliBodies := (load_iff.mp ok).2.1

theorem file_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    (a.read f).size = a.size ∧ Digest.sha256 (a.read f) = a.digest :=
  ((load_iff.mp ok).2.2.2.1 a mem).2

theorem source_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    ∃ s : String, a.read f = s.toUTF8 ∧ ∀ t ∈ a.spans,
      Artifact.join (((Artifact.rows s).drop (t.first - 1)).take t.count) ++ "\n" = t.text :=
  NfaPin.source_checked ((load_iff.mp ok).2.2.2.1 a mem).1

theorem target_bound {f : Files} {p} (ok : load f = some p) {b : Body}
    (inside : b ∈ pinBodies ++ cliBodies) {op : Block} (mem : op ∈ b.blocks)
    {dest} (ref : dest ∈ op.destinations) :
    ∃ i target, dest = some i ∧ b.blocks[i]? = some target := by
  have closed := (load_iff.mp ok).2.2.1 b inside
  obtain ⟨i, h, lt⟩ := Body.closed_iff.mp closed op mem dest ref
  exact ⟨i, b.blocks[i], h, List.getElem?_eq_getElem lt⟩

theorem reject_file {f : Files} {a : File} (mem : a ∈ files)
    (changed : (a.read f).size ≠ a.size ∨ Digest.sha256 (a.read f) ≠ a.digest) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    obtain ⟨size, digest⟩ := file_bound h mem
    exact False.elim (changed.elim (· size) (· digest))

theorem reject_library {f : Files} {s : String} (utf8 : f.nfa.mir = s.toUTF8)
    {b : Body} (mem : b ∈ pinBodies) (bad : ¬ Bound b (Artifact.rows s)) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have image := library_bound h
    rw [utf8] at image
    exact False.elim (bad (image.read mem))

theorem reject_cli {f : Files} {s : String} (utf8 : f.cli = s.toUTF8)
    {b : Body} (mem : b ∈ cliBodies) (bad : ¬ Bound b (Artifact.rows s)) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have image := cli_bound h
    rw [utf8] at image
    exact False.elim (bad (image.read mem))

end RegexRel.SourceMatch.PublicPin
