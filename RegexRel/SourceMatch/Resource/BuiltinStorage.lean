module

public import RegexRel.SourceMatch.Resource.BuiltinResidual
public import RegexRel.SourceMatch.BuiltinQualified

/-! Row bounds for the selected operand of the pinned Match wrapper.
The certificate describes the two-map realization of the same routed
expression, string and worker-clock supply. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchOrient (mode send orient)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)
open MatchRelD1MirInit (antimirovInitial)
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3Domain (Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchConfig (Job)
open Public (Time)
open RegexConfig (Selection)

variable {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
  {j : Job} {r : Receipt} {t : Time} {cfg : NativeConfig} {sel : Selection}

theorem routed_derivative_rows (detail : Builtin.Detail files ext j t cfg sel r)
    (domain : Public.Domain j.rs t cfg j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .derivative) :
    let m := mode sel.orientation
    let s := send m j.subject
    let e := orient m r.analysis.tree.expr
    let start := Reg.fromExpr e
    let q := cfg.request j.pattern j.subject
    let config := Anti.config q
    ∃ out, Residual.Certificate .brzozowski Residual.reg Residual.edge
      (Residual.derivativeRule Builtin.hashes.derivative) start s config t.worker
      (derivativeRouteCharge start s) out ∧
      (derivativeRows start s config.cap).Covers (Residual.tables out.live out.memo) ∧
      MatchOrient.receive m (Brzo.answer t.worker e s q) = r.analysis.raw := by
  dsimp only
  let m := mode sel.orientation
  let s := send m j.subject
  let e := orient m r.analysis.tree.expr
  let q := cfg.request j.pattern j.subject
  have width : (sourceWord s).length < 2^64 := by
    rw [show s = send m j.subject from rfl, MatchOrient.send_length, ← MatchSubjectIdentity.source_length]
    exact domain.scalarWidth
  obtain ⟨out,cert,rows⟩ := derivative_row_certificate Builtin.hashes.derivative
    (Reg.fromExpr e) (Reg.fromExpr_normal e) s (Anti.config q) t.worker
    (by change (sourceWord s).length ≤ 2^64 - 1; omega)
  have fired := detail.worker
  rw [detail.oriented.dispatches, selected] at fired
  change (Brzo.run Builtin.hashes t.worker e s q).map (MatchOrient.receive m) = _ at fired
  rw [Brzo.result Builtin.hashes t.worker e s q width, Option.map_some] at fired
  exact ⟨out,cert,rows,Option.some.inj fired⟩

theorem routed_partial_rows (detail : Builtin.Detail files ext j t cfg sel r)
    (domain : Public.Domain j.rs t cfg j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .antimirov) :
    let m := mode sel.orientation
    let s := send m j.subject
    let e := orient m r.analysis.tree.expr
    let start := Reg.fromExpr e
    let form := antimirovInitial start (Reg.fromExpr_normal e)
    let q := cfg.request j.pattern j.subject
    let config := Anti.config q
    ∃ out, Residual.Certificate .antimirov Residual.form Residual.edge
      (Residual.formRule Builtin.hashes.partials) form s config t.worker
      (partialRouteCharge form s) out ∧
      (partialRows form s config.cap).Covers (Residual.tables out.live out.memo) ∧
      MatchOrient.receive m (Anti.raw t.worker e s q) = r.analysis.raw := by
  dsimp only
  let m := mode sel.orientation
  let s := send m j.subject
  let e := orient m r.analysis.tree.expr
  let q := cfg.request j.pattern j.subject
  have bytes : s.utf8ByteSize < 2^64 :=
    (Orient.send_bytes m j.subject).trans_lt (domain.subjectBytes.trans (by decide))
  have width := Anti.width_of_bytes s q bytes
  obtain ⟨out,cert,rows⟩ := partial_row_certificate Builtin.hashes.partials
    (Reg.fromExpr e) (Reg.fromExpr_normal e) s (Anti.config q) t.worker width
  have fired := detail.worker
  rw [detail.oriented.dispatches, selected] at fired
  change (Anti.run Builtin.hashes t.worker e s q).map (MatchOrient.receive m) = _ at fired
  rw [(antimirov_source_complete Builtin.hashes t.worker e s q bytes).returned, Option.map_some] at fired
  exact ⟨out,cert,rows,Option.some.inj fired⟩

end RegexRel.SourceMatch.Resource
