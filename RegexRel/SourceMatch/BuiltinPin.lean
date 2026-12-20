module

public import RegexRel.SourceMatch.BuiltinPinBodies
public import RegexRel.SourceMatch.BuiltinPinFiles

/-!
# Pinned input for all built-in Match workers

The original public pin and the extension inspect the same MIR bytes. This
loader leaves the decoded lookup program untouched. In addition it requires
the executable blocks of the residual workers, the reversal path, backend
metadata and their support routines, with their corresponding source files.
A successful check binds artifact identities and instruction text. Resolving
dynamically dispatched calls still requires the frontend interpretation.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin

open PublicPin (Body Block Bound Image)

def allPin : List Body := PublicPin.pinBodies ++ pinBodies

def allCli : List Body := PublicPin.cliBodies

def load (f : Files) : Option MatchRelA1MirDecode.Lookup :=
  if PublicPin.checkImage f.publicFiles.nfa.mir pinBodies &&
      pinBodies.all Body.closed && files.all (·.check f) then
    PublicPin.load f.publicFiles
  else none

theorem load_iff {f : Files} {p} :
    load f = some p ↔
      Image f.publicFiles.nfa.mir pinBodies ∧
      (∀ b ∈ pinBodies, b.closed = true) ∧
      (∀ a ∈ files, a.check f = true) ∧ PublicPin.load f.publicFiles = some p := by
  unfold load
  split
  · rename_i h
    simp only [Bool.and_eq_true, PublicPin.image_iff, List.all_eq_true, and_assoc] at h
    exact ⟨fun ok => ⟨h.1, h.2.1, h.2.2, ok⟩, fun x => x.2.2.2⟩
  · rename_i h
    simp only [Bool.and_eq_true, PublicPin.image_iff, List.all_eq_true, and_assoc] at h
    exact ⟨fun no => by contradiction, fun x => False.elim (h ⟨x.1, x.2.1, x.2.2.1⟩)⟩

theorem public_bound {f : Files} {p} (h : load f = some p) :
    PublicPin.load f.publicFiles = some p := (load_iff.mp h).2.2.2

theorem nfa_bound {f : Files} {p} (ok : load f = some p) :
    NfaPin.load f.publicFiles.nfa = some p := PublicPin.nfa_bound (public_bound ok)

theorem library_bound {f : Files} {p} (ok : load f = some p) :
    Image f.publicFiles.nfa.mir allPin := by
  obtain ⟨t, eq, extra⟩ := (load_iff.mp ok).1
  have old := PublicPin.library_bound (public_bound ok)
  rw [eq] at old
  exact ⟨t, eq, fun b hb => (List.mem_append.mp hb).elim (fun h => old.read h) (extra b)⟩

theorem cli_bound {f : Files} {p} (ok : load f = some p) :
    Image f.publicFiles.cli allCli := PublicPin.cli_bound (public_bound ok)

theorem file_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    (a.read f).size = a.size ∧ PublicPin.Digest.sha256 (a.read f) = a.digest := by
  obtain ⟨size, _, digest⟩ := File.check_iff.mp ((load_iff.mp ok).2.2.1 a mem)
  exact ⟨size, digest⟩

theorem source_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    ∃ s : String, a.read f = s.toUTF8 ∧ ∀ t ∈ a.spans,
      Artifact.join (((Artifact.rows s).drop (t.first - 1)).take t.count) ++ "\n" = t.text :=
  File.text ((load_iff.mp ok).2.2.1 a mem)

theorem target_bound {f : Files} {p} (ok : load f = some p) {b : Body}
    (inside : b ∈ allPin ++ allCli) {op : Block} (mem : op ∈ b.blocks)
    {dest} (ref : dest ∈ op.destinations) :
    ∃ i target, dest = some i ∧ b.blocks[i]? = some target := by
  have old := PublicPin.target_bound (public_bound ok) (b := b)
  rcases List.mem_append.mp inside with lib | cli
  · rcases List.mem_append.mp lib with prior | extra
    · exact old (List.mem_append.mpr (.inl prior)) mem ref
    · have closed := (load_iff.mp ok).2.1 b extra
      obtain ⟨i, h, lt⟩ := Body.closed_iff.mp closed op mem dest ref
      exact ⟨i, b.blocks[i], h, List.getElem?_eq_getElem lt⟩
  · exact old (List.mem_append.mpr (.inr cli)) mem ref

theorem reject_public {f : Files} (bad : PublicPin.load f.publicFiles = none) :
    load f = none := by
  unfold load
  split <;> simp [bad]

theorem reject_file {f : Files} {a : File} (mem : a ∈ files)
    (changed : (a.read f).size ≠ a.size ∨ PublicPin.Digest.sha256 (a.read f) ≠ a.digest) :
    load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    obtain ⟨size, digest⟩ := file_bound h mem
    exact False.elim (changed.elim (· size) (· digest))

theorem reject_library {f : Files} {s : String} (utf8 : f.publicFiles.nfa.mir = s.toUTF8)
    {b : Body} (mem : b ∈ allPin) (bad : ¬ Bound b (Artifact.rows s)) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have image := library_bound h
    rw [utf8] at image
    exact False.elim (bad (image.read mem))

end RegexRel.SourceMatch.BuiltinPin
