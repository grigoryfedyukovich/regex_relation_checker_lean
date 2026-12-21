module

public import RegexRel.SourceRelation.Checked.SourceDelivery

/-! A literal one-site source edit relative to the admitted original.
The two CLI captures have distinct envelope identities. Source equality is
checked independently of the external manifest and identifier strings. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.PinDelta

open SourceMatch RelationEvidence

def original : String := "        if let Some(start) = text.rfind(TIMING_PLACEHOLDER) {"

def guarded : String :=
  "        if let Some(start) = text.rfind(TIMING_PLACEHOLDER)\n            .filter(|_| cli.stats || report.verdict == Verdict::Unknown)\n        {"

/-- Exactly one site must match. Preserve every byte outside it. -/
def edit (src : String) : Option String :=
  match src.splitOn original with
  | [before,after] => some (before ++ guarded ++ after)
  | _ => none

theorem edit_iff (src candidate : String) :
    edit src = some candidate ↔
      ∃ before after, src.splitOn original = [before,after] ∧ candidate = before ++ guarded ++ after := by
  constructor
  · intro h
    unfold edit at h
    split at h
    · rename_i left right eq
      exact ⟨left,right,eq,(Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨left,right,eq,rfl⟩
    simp [edit,eq]

def update (files : ProcessPin.Files) (main cli : String) : ProcessPin.Files :=
  let pub := {files.builtin.publicFiles with main := main.toUTF8, cli := cli.toUTF8}
  ⟨{files.builtin with publicFiles := pub}⟩

/-- The library is the original one. No changes to the validator, parser,
other backends or shared source artifacts are admitted via this interface. -/
structure Candidate (pin : Canonical.Capture) where
  before : String
  main : String
  cli : String
  exactSource : pin.files.builtin.publicFiles.main = before.toUTF8
  amended : edit before = some main

def load (pin : Canonical.Capture) (before main cli library : String) :
    Option (Candidate pin) :=
  if h : pin.files.builtin.publicFiles.main = before.toUTF8 then
    if library = pin.mir then
      if k : edit before = some main then some ⟨before,main,cli,h,k⟩ else none
    else none
  else none

variable {pin : Canonical.Capture} {before main cli library : String} {c : Candidate pin}

theorem load_iff :
    load pin before main cli library = some c ↔
      c.before = before ∧ c.main = main ∧ c.cli = cli ∧ library = pin.mir := by
  constructor
  · intro h
    unfold load at h
    split at h
    · split at h
      · rename_i eq
        split at h
        · cases h
          exact ⟨rfl,rfl,rfl,eq⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    cases c with
    | mk a b d src fixed => simp [load,src,fixed]

theorem changed_library (h : library ≠ pin.mir) : load pin before main cli library = none := by
  simp [load,h]

theorem rebind (a b : Candidate pin) (same : a.before = b.before) : a.main = b.main :=
  Option.some.inj (a.amended.symm.trans (same.symm ▸ b.amended))

theorem one_site (a : Candidate pin) :
    ∃ left right, a.before.splitOn original = [left,right] ∧
      a.main = left ++ guarded ++ right ∧
      (update pin.files a.main a.cli).builtin.publicFiles.nfa.mir = pin.mir.toUTF8 := by
  obtain ⟨left,right,split,edited⟩ := (edit_iff _ _).mp a.amended
  exact ⟨left,right,split,edited,pin.same⟩

/-- Opaque wire identifiers for the external manifest and two MIR files.
The source identifier is the SHA-256 of the candidate manifest. -/
def pins : Schema.PinBinding :=
  ⟨"30b6a9f488bbe3c7a6739e191018a92f47c4370d6f7080683c84cd5e17d67f43",
    "415a276cf0046ed99c85d227a07698430ec788b53f1d6e26cce1ce9931dd91be",
    "fcae8b153332440157902f0049ee4b49b9180bd4e10bea735e1c5ce530399b7b"⟩

def previous : Schema.PinBinding :=
  ⟨"23d3cd08c6a346771c76a879b63e042841ee2a4c",pins.libraryMir,
    "1b5c6d186679c8a9563f9a7af8f0928491a70c81b6a18c04d73ff64b9bcf1e83"⟩

def authority (limits : Schema.Limits) : SourceDelivery.Authority := ⟨1,pins,limits⟩

theorem distinct : previous ≠ pins := by decide +kernel

end RegexRel.SourceRelation.Checked.PinDelta
