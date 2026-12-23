module

public import RegexRel.SourceMatch.Fix04.PublicPinFiles
public import RegexRel.SourceMatch.Fix04.BuiltinPinFiles
public import RegexRel.SourceMatch.Fix04.ProcessPinFiles
public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.SourceMatch.Fix04.BuiltinPinBodies
public import RegexRel.SourceMatch.Fix04.ProcessPinBodies

/-!
# Fix 04 artifact admission

These loaders bind the Fix 04 Rust sources and relocated MIR projections.
The earlier proof statements retain their original pin family while the
decoders for changed bodies are rebased.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Fix04

open RegexRel.SourceMatch.PublicPin (Body Image checkImage image_iff)
open MatchRelA1MirDecode (Lookup)

namespace PublicPin

def verify (f : RegexRel.SourceMatch.PublicPin.Files) : Bool :=
  (files.all fun a => a.identical f && NfaPin.checkSource a.spans (a.read f)) &&
    checkImage f.nfa.mir pinBodies && checkImage f.cli cliBodies &&
    (pinBodies ++ cliBodies).all Body.closed

def load (f : RegexRel.SourceMatch.PublicPin.Files) : Option Lookup :=
  if verify f then NfaPin.load f.nfa else none

theorem load_iff {f : RegexRel.SourceMatch.PublicPin.Files} {p : Lookup} :
    load f = some p ↔ verify f = true ∧ NfaPin.load f.nfa = some p := by
  unfold load
  split <;> simp_all

theorem nfa_bound {f : RegexRel.SourceMatch.PublicPin.Files} {p : Lookup} (ok : load f = some p) :
    NfaPin.load f.nfa = some p := (load_iff.mp ok).2

theorem images {f : RegexRel.SourceMatch.PublicPin.Files} {p : Lookup} (ok : load f = some p) :
    Image f.nfa.mir pinBodies ∧ Image f.cli cliBodies := by
  have h := (load_iff.mp ok).1
  simp only [verify, Bool.and_eq_true, image_iff] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem file_bound {f : RegexRel.SourceMatch.PublicPin.Files} {p : Lookup} (ok : load f = some p)
    {a : RegexRel.SourceMatch.PublicPin.File} (mem : a ∈ files) :
    (a.read f).size = a.size ∧ RegexRel.SourceMatch.PublicPin.Digest.sha256 (a.read f) = a.digest := by
  have h := (load_iff.mp ok).1
  simp only [verify, Bool.and_eq_true, List.all_eq_true] at h
  exact RegexRel.SourceMatch.PublicPin.File.identical_iff.mp (h.1.1.1 a mem).1

theorem reject_file {f : RegexRel.SourceMatch.PublicPin.Files} {a : RegexRel.SourceMatch.PublicPin.File} (mem : a ∈ files)
    (changed : (a.read f).size ≠ a.size ∨
      RegexRel.SourceMatch.PublicPin.Digest.sha256 (a.read f) ≠ a.digest) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    obtain ⟨size, digest⟩ := file_bound h mem
    exact False.elim (changed.elim (· size) (· digest))

end PublicPin

namespace BuiltinPin

def verify (f : RegexRel.SourceMatch.BuiltinPin.Files) : Bool :=
  checkImage f.publicFiles.nfa.mir pinBodies && pinBodies.all Body.closed &&
    files.all (·.check f)

def load (f : RegexRel.SourceMatch.BuiltinPin.Files) : Option Lookup :=
  if verify f then PublicPin.load f.publicFiles else none

theorem load_iff {f : RegexRel.SourceMatch.BuiltinPin.Files} {p : Lookup} :
    load f = some p ↔ verify f = true ∧ PublicPin.load f.publicFiles = some p := by
  unfold load
  split <;> simp_all

theorem image {f : RegexRel.SourceMatch.BuiltinPin.Files} {p : Lookup} (ok : load f = some p) :
    Image f.publicFiles.nfa.mir pinBodies := by
  have h := (load_iff.mp ok).1
  simp only [verify, Bool.and_eq_true, image_iff] at h
  exact h.1.1

end BuiltinPin

namespace ProcessPin

def verify (f : RegexRel.SourceMatch.ProcessPin.Files) : Bool :=
  checkImage f.builtin.publicFiles.nfa.mir pinBodies &&
    checkImage f.builtin.publicFiles.cli cliBodies &&
    (pinBodies ++ cliBodies).all Body.closed && files.all (·.check f)

def load (f : RegexRel.SourceMatch.ProcessPin.Files) : Option Lookup :=
  if verify f then BuiltinPin.load f.builtin else none

theorem load_iff {f : RegexRel.SourceMatch.ProcessPin.Files} {p : Lookup} :
    load f = some p ↔ verify f = true ∧ BuiltinPin.load f.builtin = some p := by
  unfold load
  split <;> simp_all

theorem public_bound {f : RegexRel.SourceMatch.ProcessPin.Files} {p : Lookup} (ok : load f = some p) :
    PublicPin.load f.builtin.publicFiles = some p :=
  (BuiltinPin.load_iff.mp (load_iff.mp ok).2).2

theorem reject_file {f : RegexRel.SourceMatch.ProcessPin.Files}
    {a : RegexRel.SourceMatch.PublicPin.File} (mem : a ∈ PublicPin.files)
    (changed : (a.read f.builtin.publicFiles).size ≠ a.size ∨
      RegexRel.SourceMatch.PublicPin.Digest.sha256 (a.read f.builtin.publicFiles) ≠ a.digest) :
    load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have accepted := public_bound h
    rw [PublicPin.reject_file mem changed] at accepted
    contradiction

theorem images {f : RegexRel.SourceMatch.ProcessPin.Files} {p : Lookup} (ok : load f = some p) :
    Image f.builtin.publicFiles.nfa.mir pinBodies ∧ Image f.builtin.publicFiles.cli cliBodies := by
  have h := (load_iff.mp ok).1
  simp only [verify, Bool.and_eq_true, image_iff] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

end ProcessPin

end RegexRel.SourceMatch.Fix04
