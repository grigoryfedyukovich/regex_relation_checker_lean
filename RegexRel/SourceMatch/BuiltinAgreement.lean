module

public import RegexRel.SourceMatch.Builtin

/-! A definite answer from either execution identifies membership. The two
jobs need not use the same worker, layout, clock, cap, deadline or configuration files. -/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}

namespace Builtin

def Definite (y : MatchReport.Record) : Prop :=
  y.verdict = .yes ∨ y.verdict = .no

theorem agree {a b : MatchReport.Record} {x y m : Prop}
    (left : Answer x m a) (right : Answer y m b)
    (u : Definite a) (v : Definite b) : a.verdict = b.verdict := by
  have enough := right.definite.mp v
  cases u with
  | inl ok => exact ok.trans (right.yes.mpr ⟨enough,(left.yes.mp ok).2⟩).symm
  | inr ok => exact ok.trans (right.no.mpr ⟨enough,(left.no.mp ok).2⟩).symm

theorem Result.record {ext : RegexConfig.Error → String} {j : MatchConfig.Job}
    {sel : Selection} {y : MatchReport.Record}
    (h : Result files ext j t cfg sel (some (.ok (.inl y),[.graph,.expression]))) :
    Answer (Fit j.rs t cfg sel j.pattern j.subject) (Public.Member cfg j.pattern j.subject) y := by
  rcases h.branches with ⟨_,bad⟩ | ⟨r,⟨d,got⟩,_⟩
  · cases bad
  · unfold result at got
    cases got
    exact answer d.model d.args

theorem obtained (pin : BuiltinPin.load files = some p)
    (ready : Ready states edges t input fs fmt) {y : MatchReport.Record}
    (got : configured files states edges t input fs fmt =
      .ok (header,some (.ok (.inl y),[.graph,.expression]))) :
    ∃ c, Config.startup input fs fmt = .ok (c,header) ∧
      Answer (Fit (input.job fs states edges).rs t c input.options.selection
        input.pattern input.subject) (Public.Member c input.pattern input.subject) y := by
  cases h : Config.startup input fs fmt with
  | error err => rw [(failure ..).mpr h] at got; contradiction
  | ok pair =>
    obtain ⟨c,bytes⟩ := pair
    rw [selected _ _ _ _ h] at got
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (Except.ok.inj got)
    have res := selected_result pin h (ready _ _ h)
    rw [eq] at res
    exact ⟨c,rfl,res.record⟩

end Builtin

open Builtin (configured Ready Definite)

theorem builtin_definitive_agreement (pin : BuiltinPin.load files = some p)
    {a b : MatchReport.Record} {other : Input} {fs' : Services I' S'} {fmt' : Format I' S'}
    {states' edges' : Nat} {u : Time} {bytes : ByteArray}
    (left : Ready states edges t input fs fmt) (right : Ready states' edges' u other fs' fmt')
    (samePattern : input.pattern = other.pattern) (sameSubject : input.subject = other.subject)
    (policy : ∀ c d, Config.startup input fs fmt = .ok (c,header) →
      Config.startup other fs' fmt' = .ok (d,bytes) → c.policy = d.policy)
    (ra : configured files states edges t input fs fmt = .ok (header,some (.ok (.inl a),[.graph,.expression])))
    (rb : configured files states' edges' u other fs' fmt' = .ok (bytes,some (.ok (.inl b),[.graph,.expression])))
    (da : Definite a) (db : Definite b) : a.verdict = b.verdict := by
  obtain ⟨c,ca,va⟩ := Builtin.obtained pin left ra
  obtain ⟨d,cb,vb⟩ := Builtin.obtained pin right rb
  have mem : Public.Member c input.pattern input.subject = Public.Member d other.pattern other.subject := by
    rw [Public.Member,Public.Member,samePattern,sameSubject,policy c d ca cb]
  rw [mem] at va
  exact Builtin.agree va vb da db

end RegexRel.SourceMatch
