module

public import RegexRel.AnalysisGateway
public import RegexRel.SliceBundle

@[expose] public section
namespace RegexRel.AnalysisFiles

open SliceGrammar
open SliceBundle (segment)

structure Input where
  machine : SliceBundle.Input
  poll : String
  validator : String
  relation : String
  witness : String
  verdict : String
  status : String
  base : String
  unsupported : String
  route : String
  adapter : String
  identity : String
  deriving DecidableEq

def extract (charset nfa analysis report : String) : Input :=
  let a := analysis.splitOn "\n"
  let r := report.splitOn "\n"
  ⟨SliceBundle.extract charset nfa, segment a 233 303, segment a 1771 1790,
    segment r 6 11, segment r 40 49, segment r 22 31, segment a 1837 1899,
    segment a 2050 2103, segment a 2105 2151, segment a 1792 1835,
    segment a 220 228, segment a 305 344⟩

abbrev Code := SliceReplay.Code × AnalysisGateway.Program
def original : Code := (SliceReplay.original,AnalysisGateway.original)

def emit (p : Code) : Input :=
  ⟨SliceBundle.emit p.1, printCode AnalysisPoll.loopGrammar p.2.poll,
    printCode AnalysisValidate.validatorGrammar p.2.validator,
    printCode AnalysisReport.relationGrammar p.2.fields.1,
    printCode AnalysisReport.witnessGrammar p.2.fields.2.1,
    printCode AnalysisReport.verdictGrammar p.2.fields.2.2,
    printCode AnalysisDispatch.statusGrammar p.2.report.1,
    printCode AnalysisDispatch.baseGrammar p.2.report.2.1,
    printCode AnalysisDispatch.unsupportedGrammar p.2.report.2.2,
    printCode AnalysisGateway.routeGrammar p.2.route,
    printCode AnalysisGateway.adapterGrammar p.2.adapter,
    printCode AnalysisGateway.identityGrammar p.2.identity⟩

def parse (x : Input) : Option Code := do
  let m ← SliceBundle.parse x.machine
  let p ← decode AnalysisPoll.loopGrammar x.poll
  let v ← decode AnalysisValidate.validatorGrammar x.validator
  let r ← decode AnalysisReport.relationGrammar x.relation
  let w ← decode AnalysisReport.witnessGrammar x.witness
  let t ← decode AnalysisReport.verdictGrammar x.verdict
  let s ← decode AnalysisDispatch.statusGrammar x.status
  let b ← decode AnalysisDispatch.baseGrammar x.base
  let u ← decode AnalysisDispatch.unsupportedGrammar x.unsupported
  let e ← decode AnalysisGateway.routeGrammar x.route
  let a ← decode AnalysisGateway.adapterGrammar x.adapter
  let i ← decode AnalysisGateway.identityGrammar x.identity
  return (m,⟨p,v,(r,w,t),(s,b,u),e,a,i⟩)

theorem parse_iff (x : Input) (q : Code) : parse x = some q ↔ x = emit q := by
  constructor
  · intro h
    simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m,hm,p,hp,v,hv,r,hr,w,hw,t,ht,s,hs,b,hb,u,hu,e,he,a,ha,i,hi,rfl⟩ := h
    rw [SliceBundle.parse_iff] at hm
    rw [decode_iff] at hp hv hr hw ht hs hb hu he ha hi
    cases x
    simp_all only [emit]
  · rintro rfl
    have first := (SliceBundle.parse_iff (SliceBundle.emit q.1) q.1).mpr rfl
    simp only [parse, emit, first, roundtrip, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

def pinned := emit original

def load (x : Input) : Option Code := do
  let q ← parse x
  if q = original then some q else none

theorem load_iff (x : Input) (q : Code) : load x = some q ↔ x = pinned ∧ q = original := by
  constructor
  · intro h
    simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,hc,hq⟩ := h
    split at hq
    · rename_i eq
      subst c
      cases hq
      exact ⟨(parse_iff _ _).mp hc,rfl⟩
    · cases hq
  · rintro ⟨rfl,rfl⟩
    have ok := (parse_iff pinned original).mpr rfl
    simp [load,ok]

theorem refused {x : Input} (changed : x ≠ pinned) : load x = none := by
  cases h : load x with
  | none => rfl
  | some q => exact (changed ((load_iff x q).mp h).1).elim

theorem variant (q : Code) (diff : q ≠ original) :
    parse (emit q) = some q ∧ load (emit q) = none := by
  have ok := (parse_iff (emit q) q).mpr rfl
  exact ⟨ok,by simp [load,ok,diff]⟩

theorem preserves_machine {cs ns a r : String} {q : Code}
    (ok : load (extract cs ns a r) = some q) :
    SliceBundle.load (SliceBundle.extract cs ns) = some q.1 := by
  obtain ⟨bound,rfl⟩ := (load_iff _ _).mp ok
  exact (SliceBundle.load_iff _ _).mpr ⟨congrArg Input.machine bound,rfl⟩

end RegexRel.AnalysisFiles
