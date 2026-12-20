module

public import RegexRel.SourceMatch.ProcessPinBodies
public import RegexRel.SourceMatch.ProcessPinFiles

/-!
# Pinned process entry, rendering and exit policy

The checks extend the same pair of compiler emissions as the built-in worker
gate. They inspect the argument helpers, generated Clap adapters, serializers,
text and timing formatting, JSON patching and CI policy. Their success fixes
the instruction text. The interpretation of these instructions and the
behavior of system and library services remain separate assumptions.
-/

@[expose] public section
namespace RegexRel.SourceMatch.ProcessPin

open PublicPin (Body Block Bound Image)

def allPin : List Body := BuiltinPin.allPin ++ pinBodies

def allCli : List Body := BuiltinPin.allCli ++ cliBodies

def load (f : Files) : Option MatchRelA1MirDecode.Lookup :=
  if PublicPin.checkImage f.builtin.publicFiles.nfa.mir pinBodies && PublicPin.checkImage f.builtin.publicFiles.cli cliBodies &&
      (pinBodies ++ cliBodies).all Body.closed && files.all (·.check f) then
    BuiltinPin.load f.builtin
  else none

theorem load_iff {f : Files} {p} :
    load f = some p ↔
      Image f.builtin.publicFiles.nfa.mir pinBodies ∧ Image f.builtin.publicFiles.cli cliBodies ∧
      (∀ b ∈ pinBodies ++ cliBodies, b.closed = true) ∧
      (∀ a ∈ files, a.check f = true) ∧ BuiltinPin.load f.builtin = some p := by
  simp only [load, Bool.and_eq_true, PublicPin.image_iff, List.all_eq_true, and_assoc]
  split
  · rename_i h
    simp only [Bool.and_eq_true, PublicPin.image_iff, List.all_eq_true, and_assoc] at h
    exact ⟨fun ok => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ok⟩, fun x => x.2.2.2.2⟩
  · rename_i h
    simp only [Bool.and_eq_true, PublicPin.image_iff, List.all_eq_true, and_assoc] at h
    exact ⟨fun no => by contradiction, fun x => False.elim
      (h ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)⟩

theorem builtin_bound {f : Files} {p} (ok : load f = some p) :
    BuiltinPin.load f.builtin = some p := (load_iff.mp ok).2.2.2.2

theorem public_bound {f : Files} {p} (ok : load f = some p) :
    PublicPin.load f.builtin.publicFiles = some p := BuiltinPin.public_bound (builtin_bound ok)

theorem nfa_bound {f : Files} {p} (ok : load f = some p) :
    NfaPin.load f.builtin.publicFiles.nfa = some p := BuiltinPin.nfa_bound (builtin_bound ok)

theorem library_bound {f : Files} {p} (ok : load f = some p) :
    Image f.builtin.publicFiles.nfa.mir allPin := by
  obtain ⟨t, eq, extra⟩ := (load_iff.mp ok).1
  have prior := BuiltinPin.library_bound (builtin_bound ok)
  rw [eq] at prior
  exact ⟨t, eq, fun b mem => (List.mem_append.mp mem).elim (fun h => prior.read h) (extra b)⟩

theorem cli_bound {f : Files} {p} (ok : load f = some p) :
    Image f.builtin.publicFiles.cli allCli := by
  obtain ⟨t, eq, extra⟩ := (load_iff.mp ok).2.1
  have prior := BuiltinPin.cli_bound (builtin_bound ok)
  rw [eq] at prior
  exact ⟨t, eq, fun b mem => (List.mem_append.mp mem).elim (fun h => prior.read h) (extra b)⟩

theorem file_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    (a.read f).size = a.size ∧ PublicPin.Digest.sha256 (a.read f) = a.digest := by
  obtain ⟨size, _, digest⟩ := File.check_iff.mp ((load_iff.mp ok).2.2.2.1 a mem)
  exact ⟨size, digest⟩

theorem source_bound {f : Files} {p} (ok : load f = some p) {a : File} (mem : a ∈ files) :
    ∃ s : String, a.read f = s.toUTF8 ∧ ∀ t ∈ a.spans,
      Artifact.join (((Artifact.rows s).drop (t.first - 1)).take t.count) ++ "\n" = t.text :=
  File.text ((load_iff.mp ok).2.2.2.1 a mem)

theorem target_bound {f : Files} {p} (ok : load f = some p) {b : Body}
    (inside : b ∈ allPin ++ allCli) {op : Block} (mem : op ∈ b.blocks)
    {dest} (ref : dest ∈ op.destinations) :
    ∃ i target, dest = some i ∧ b.blocks[i]? = some target := by
  have old := BuiltinPin.target_bound (builtin_bound ok) (b := b)
  by_cases prior : b ∈ BuiltinPin.allPin ++ BuiltinPin.allCli
  · exact old prior mem ref
  have extension : b ∈ pinBodies ++ cliBodies := by
    rcases List.mem_append.mp inside with lib | cli
    · rcases List.mem_append.mp lib with prev | extra
      · exact False.elim (prior (List.mem_append.mpr (.inl prev)))
      · exact List.mem_append.mpr (.inl extra)
    · rcases List.mem_append.mp cli with prev | extra
      · exact False.elim (prior (List.mem_append.mpr (.inr prev)))
      · exact List.mem_append.mpr (.inr extra)
  have closed := (load_iff.mp ok).2.2.1 b extension
  obtain ⟨i, h, lt⟩ := Body.closed_iff.mp closed op mem dest ref
  exact ⟨i, b.blocks[i], h, List.getElem?_eq_getElem lt⟩

theorem reject_builtin {f : Files} (bad : BuiltinPin.load f.builtin = none) :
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

theorem reject_library {f : Files} {s : String} (utf8 : f.builtin.publicFiles.nfa.mir = s.toUTF8)
    {b : Body} (mem : b ∈ allPin) (bad : ¬ Bound b (Artifact.rows s)) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have image := library_bound h
    rw [utf8] at image
    exact False.elim (bad (image.read mem))

theorem reject_cli {f : Files} {s : String} (utf8 : f.builtin.publicFiles.cli = s.toUTF8)
    {b : Body} (mem : b ∈ allCli) (bad : ¬ Bound b (Artifact.rows s)) : load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have image := cli_bound h
    rw [utf8] at image
    exact False.elim (bad (image.read mem))

theorem run_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli16620 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[2]? = some PublicPin.cli16620 from rfl))))⟩

theorem config_error_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli17882 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[12]? = some PublicPin.cli17882 from rfl))))⟩

theorem validation_error_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli17939 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[13]? = some PublicPin.cli17939 from rfl))))⟩

theorem toml_error_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli17996 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[14]? = some PublicPin.cli17996 from rfl))))⟩

theorem json_error_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli18055 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[15]? = some PublicPin.cli18055 from rfl))))⟩

theorem config_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli18639 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[16]? = some PublicPin.cli18639 from rfl))))⟩

theorem overrides_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli18704 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[17]? = some PublicPin.cli18704 from rfl))))⟩

theorem error_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli19168 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[18]? = some PublicPin.cli19168 from rfl))))⟩

theorem main_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound PublicPin.cli16388 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inl
    (List.mem_of_getElem? (show PublicPin.cliBodies[20]? = some PublicPin.cli16388 from rfl))))⟩

theorem command_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli274 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[0]? = some cli274 from rfl))))⟩

theorem args_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli346 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[2]? = some cli346 from rfl))))⟩

theorem subcommand_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli8870 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[50]? = some cli8870 from rfl))))⟩

theorem reserved_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli15152 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[89]? = some cli15152 from rfl))))⟩

theorem expand_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli15191 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[90]? = some cli15191 from rfl))))⟩

theorem rewrite_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli15689 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[94]? = some cli15689 from rfl))))⟩

theorem strip_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli16003 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[96]? = some cli16003 from rfl))))⟩

theorem tokenize_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli16070 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[98]? = some cli16070 from rfl))))⟩

theorem patch_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli18819 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[99]? = some cli18819 from rfl))))⟩

theorem timing_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli19058 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[100]? = some cli19058 from rfl))))⟩

theorem text_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli19536 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[101]? = some cli19536 from rfl))))⟩

theorem policy_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound cli20787 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := cli_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show cliBodies[110]? = some cli20787 from rfl))))⟩

theorem report_bound {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.nfa.mir = text.toUTF8 ∧
      Bound pin69034 (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := library_bound ok
  exact ⟨text, eq, yes _ (List.mem_append.mpr (.inr
    (List.mem_of_getElem? (show pinBodies[13]? = some pin69034 from rfl))))⟩

end RegexRel.SourceMatch.ProcessPin
