module

public import RegexRel.SourceRelation.Checked.ConfigSnapshot

/-! Read failures precede overrides. A successfully read document with
invalid limits still reaches the override stores. No admitted file invokes
the external TOML error renderer. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ConfigDiagnostics

open SourceMatch ConfigSnapshot
open MatchRelG3ConfigFile (Failure ParseFailure)
open MatchRelG3CliEndpoint (Input)
open DiagnosticRoute (ReadError)
open MatchRelG3Config (capturedValidation)

set_option maxHeartbeats 900000

inductive Problem : Snapshot → Option String → String → ReadError Unit → Prop where
  | absent (p) : Problem (.missing p) (some p) p (.io ())
  | invalid (o bs) (bad : ¬ bs.IsValidUTF8) :
      Problem (.file (o.getD ConfigReceipt.localPath) bs) o (o.getD ConfigReceipt.localPath) .invalidUtf8

theorem read_error {x path p e} (problem : Problem x path p e) :
    allowed x path = true ∧
    Config.load x.files.service path =
      ⟨probeCalls path ++ [.read p],.error (.read p e)⟩ := by
  cases problem with
  | absent p => exact ⟨by simp [allowed,addresses,ConfigSnapshot.supported],missing_load p⟩
  | invalid path bs bad =>
    have gate : allowed (.file (path.getD ConfigReceipt.localPath) bs) path = true := by
      simp [allowed,addresses,ConfigSnapshot.supported,String.fromUTF8?,bad]
    exact ⟨gate,invalid_read gate bad⟩

theorem alternatives {x : Snapshot} {path : Option String} (valid : allowed x path = true) :
    (∃ c, Raw x path c) ∨ ∃ p e, Problem x path p e := by
  cases x with
  | defaults =>
    have h : path = none := by simpa [allowed,addresses,ConfigSnapshot.supported] using valid
    exact .inl ⟨_,.inl ⟨rfl,h,rfl⟩⟩
  | missing p =>
    have h : path = some p := by simpa [allowed,addresses,ConfigSnapshot.supported] using valid
    subst path
    exact .inr ⟨_,_,.absent p⟩
  | file p bs =>
    have eq := (selected_file valid).1
    cases read : String.fromUTF8? bs with
    | none =>
      subst p
      have bad : ¬ bs.IsValidUTF8 := by intro h; simp [String.fromUTF8?,h] at read
      exact .inr ⟨_,_,.invalid path bs bad⟩
    | some s =>
      have same : bs = s.toUTF8 := (MatchJSON.utf8_iff ..).mp read
      subst bs
      obtain ⟨fields,c,h⟩ := (typed_file p s).mp (Bool.and_eq_true_iff.mp valid).2
      exact .inl ⟨c,.inr ⟨p,s,fields,rfl,eq,h,ConfigDocument.no_duplicate h,
        ((ConfigDocument.decode_iff ..).mp h).2⟩⟩

theorem read_exclusive {x path p e c} (bad : Problem x path p e) (ok : Raw x path c) : False := by
  have read := ((load_iff ..).mpr ok).2
  rw [(read_error bad).2] at read
  contradiction

theorem apply_stores {x : Snapshot} {input : Input} {c : RegexConfig.Config}
    (got : Raw x input.options.explicit c) :
    input.resolve x.files.service =
      (RegexConfig.validate (Config.writes input.options.flags c)).mapError Failure.validation := by
  rw [← Config.resolved_eq]
  unfold Config.resolved
  rw [((load_iff ..).mpr got).2]
  change (capturedValidation.run (Config.writes input.options.flags c)).mapError Failure.validation = _
  rw [MatchRelG3Config.captured_validation]


theorem rejected_iff (x : Snapshot) (input : Input) (failure : Failure (ReadError Unit) Unit) :
    allowed x input.options.explicit = true ∧ input.resolve x.files.service = .error failure ↔
    (∃ p e, Problem x input.options.explicit p e ∧ failure = .read p e) ∨
    ∃ c e, Raw x input.options.explicit c ∧
      RegexConfig.validate (Config.writes input.options.flags c) = .error e ∧ failure = .validation e := by
  constructor
  · rintro ⟨gate,fail⟩
    rcases alternatives gate with ⟨c,raw⟩ | ⟨p,e,bad⟩
    · rw [apply_stores raw] at fail
      cases h : RegexConfig.validate (Config.writes input.options.flags c) with
      | ok => rw [h] at fail; contradiction
      | error e =>
        rw [h] at fail
        exact .inr ⟨c,e,raw,h,(Except.error.inj fail).symm⟩
    · rw [← Config.resolved_eq, Config.resolved,(read_error bad).2] at fail
      exact .inl ⟨p,e,bad,(Except.error.inj fail).symm⟩
  · rintro (⟨p,e,bad,rfl⟩ | ⟨c,e,raw,fail,rfl⟩)
    · obtain ⟨gate,read⟩ := read_error bad
      refine ⟨gate,?_⟩
      rw [← Config.resolved_eq,Config.resolved,read]
      rfl
    · refine ⟨((load_iff ..).mpr raw).1,?_⟩
      rw [apply_stores raw,fail]
      rfl

theorem no_toml_error (input : Input) {x : Snapshot} (gate : allowed x input.options.explicit = true)
    (p : String) (e : ParseFailure Unit) : input.resolve x.files.service ≠ .error (.parse p e) := by
  intro failed
  rcases (rejected_iff ..).mp ⟨gate,failed⟩ with ⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩ <;> contradiction

theorem independent_display (input : Input) {x : Snapshot} (gate : allowed x input.options.explicit = true)
    (left right : ParseFailure Unit → String) :
    Config.startup input x.files.service (x.files.format left) =
      Config.startup input x.files.service (x.files.format right) := by
  unfold Config.startup
  rw [Config.resolved_eq]
  cases h : input.resolve x.files.service with
  | ok => rfl
  | error err =>
    cases err with
    | parse p e => exact absurd h (no_toml_error input gate p e)
    | validation | read => rfl

end RegexRel.SourceRelation.Checked.ConfigDiagnostics
