module

public import RegexRel.MatchJSON
public import RegexRel.MatchCLI
public import RegexRel.MatchLines
public import RegexRel.AnalysisContract
public import RegexRel.MatchSourceEntry
public import RegexRel.MirLoop

@[expose] public section

namespace RegexRel.MatchReport

open MatchJSON

inductive Code where
  | found | exhausted | limit | timeout | unsupported
  deriving DecidableEq, Repr

structure RawResult where
  code : Code
  witness : Option String
  relation : Option String
  visited : Nat
  generated : Nat
  analysis : Nat
  extraction : Nat
  deriving DecidableEq, Repr

def claim : Code → Option Bool
  | .found => some true
  | .exhausted => some false
  | _ => none

theorem claim_cases (k : Code) :
    (claim k = some true ↔ k = .found) ∧
    (claim k = some false ↔ k = .exhausted) ∧
    (claim k = none ↔ k = .limit ∨ k = .timeout ∨ k = .unsupported) := by
  cases k <;> simp [claim]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

structure Evidence where
  value : String
  relation : String
  codepoints : Nat
  deriving DecidableEq, Repr

def makeWitness (s : String) : Evidence := ⟨s,"in_language",s.toList.length⟩

theorem witness_spec (s : String) :
    makeWitness s = ⟨s,"in_language",s.length⟩ := by
  rw [makeWitness,String.length_toList]

theorem witness_inj {s t : String} : makeWitness s = makeWitness t ↔ s = t :=
  ⟨fun e => congrArg Evidence.value e,congrArg makeWitness⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

def chosen (r : RawResult) : Option Evidence :=
  if r.code = .found then r.witness.map makeWitness else none

theorem chosen_some (r : RawResult) (w : Evidence) :
    chosen r = some w ↔ r.code = .found ∧ ∃ s, r.witness = some s ∧ makeWitness s = w := by
  unfold chosen
  split <;> simp_all [Option.map_eq_some_iff]

theorem chosen_none (r : RawResult) :
    chosen r = none ↔ r.code ≠ .found ∨ r.witness = none := by
  unfold chosen
  split <;> simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

theorem chosen_value {r : RawResult} {w : Evidence} (h : chosen r = some w) :
    r.witness = some w.value ∧ w.relation = "in_language" ∧ w.codepoints = w.value.length := by
  obtain ⟨_,s,k,rfl⟩ := (chosen_some ..).mp h
  rw [witness_spec]
  exact ⟨k,rfl,rfl⟩

theorem chosen_exact (r : RawResult) (s : String) :
    chosen r = some (makeWitness s) ↔ r.code = .found ∧ r.witness = some s := by
  rw [chosen_some]
  simp only [witness_inj,exists_eq_right]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

theorem chosen_congr {r t : RawResult} (a : r.code = t.code)
    (b : r.code = .found → r.witness = t.witness) : chosen r = chosen t := by
  unfold chosen
  rw [← a]
  split
  · rw [b (by assumption)]
  · rfl

theorem relation_unused (r : RawResult) (v : Option String) :
    chosen {r with relation := v} = chosen r :=
  chosen_congr rfl (fun _ => rfl)

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

def Faithful (s : String) (r : RawResult) := r.code = .found → r.witness = some s

theorem faithful_iff (s : String) (r : RawResult) :
    Faithful s r ↔ chosen r = if r.code = .found then some (makeWitness s) else none := by
  by_cases k : r.code = .found
  · simp [Faithful,k,chosen_exact]
  · simp [Faithful,k,chosen_none]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

theorem faithful_unique {s t : String} {r : RawResult} (k : r.code = .found)
    (h : Faithful s r) (j : Faithful t r) : s = t :=
  Option.some.inj ((h k).symm.trans (j k))

theorem universal_faithful (r : RawResult) :
    (∀ s, Faithful s r) ↔ r.code ≠ .found := by
  constructor
  · intro h k
    have e := faithful_unique k (h "") (h "x")
    contradiction
  · exact fun k _ h => False.elim (k h)

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON

def Forward (s : String) (r : RawResult) :=
  r.code ≠ .unsupported ∧ r.extraction = 0 ∧
  r.witness = (if r.code = .found then some s else none) ∧
  r.relation = (if r.code = .found then some "in_language" else none)

theorem forward_faithful {r : RawResult} {s : String} (h : Forward s r) : Faithful s r := by
  intro k
  rw [h.2.2.1,ite_eq_left k]

theorem forward_pair {r : RawResult} {s : String} (h : Forward s r) :
    r.witness.isSome = r.relation.isSome ∧
    (r.witness = some s ↔ r.code = .found) := by
  rw [h.2.2.1,h.2.2.2]
  split <;> simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def verdictOf : Code → Status
  | .found => .yes
  | .exhausted => .no
  | _ => .unknown

theorem classifies (k : Code) :
    (verdictOf k = .yes ↔ k = .found) ∧
    (verdictOf k = .no ↔ k = .exhausted) ∧
    (verdictOf k = .unknown ↔ claim k = none) ∧ verdictOf k ≠ .unsupported := by
  cases k <;> simp [verdictOf,claim]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def ident : Code → String
  | .found => "match.yes"
  | .exhausted => "match.no"
  | .limit => "match.state_limit"
  | .timeout => "match.timeout"
  | .unsupported => "match.unsupported"

theorem ident_inj (a b : Code) : ident a = ident b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem not_frontend (k : Code) : ident k ≠ "RR_UNSUPPORTED" := by
  cases k <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def message : Code → String
  | .found => "input belongs to the language"
  | .exhausted => "input does not belong to the language"
  | .limit => "analysis reached the configured product-state limit"
  | .timeout => "analysis reached the configured timeout"
  | .unsupported => "this backend does not implement this entry point directly (internal error)"

theorem message_inj (a b : Code) : message a = message b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem internal_iff (k : Code) :
    verdictOf k = .unknown ∧ message k ≠ message .limit ∧ message k ≠ message .timeout ↔
      k = .unsupported := by
  cases k <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def reading : Status → Option Bool
  | .yes => some true
  | .no => some false
  | _ => none

theorem read_verdict (k : Code) : reading (verdictOf k) = claim k := by
  cases k <;> rfl

theorem same_verdict (k l : Code) :
    verdictOf k = verdictOf l ↔ claim k = claim l := by
  cases k <;> cases l <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

structure Parameters where
  cfg : Settings
  left : Nat
  parseMs : Nat
  buildMs : Nat

structure Record where
  verdict : Status
  witness : Option Evidence
  id : String
  detail : String
  input : Option String
  cfg : Settings
  counters : Counters
  phases : Phases
  total : Nat

def basePhases (p : Parameters) (r : RawResult) : Phases :=
  ⟨p.parseMs,p.buildMs,r.analysis,r.extraction,0⟩

def baseReport (p : Parameters) (r : RawResult) : Record :=
  ⟨verdictOf r.code,chosen r,ident r.code,message r.code,none,p.cfg,
    ⟨p.left,r.visited,r.generated⟩,basePhases p r,MatchJSON.sum (basePhases p r) 0⟩

theorem base_facts (p : Parameters) (r : RawResult) :
    (baseReport p r).input = none ∧
    (baseReport p r).phases.validate = 0 ∧
    (baseReport p r).total = p.parseMs + p.buildMs + r.analysis + r.extraction := by
  simp [baseReport,basePhases,MatchJSON.sum]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def attach (s : String) (x : Record) : Record :=
  if x.verdict = .no then {x with input := some s} else x

theorem last_subject (s t : String) (x : Record) :
    attach s (attach t x) = attach s x := by
  by_cases k : x.verdict = .no <;> simp [attach,k]

theorem attach_change (s : String) (x : Record) :
    attach s x ≠ x ↔ x.verdict = .no ∧ x.input ≠ some s := by
  unfold attach
  split
  · rename_i h
    rw [eq_true h,true_and]
    constructor
    · intro a b
      apply a
      rw [← b]
    · exact fun a b => a (congrArg Record.input b.symm)
  · simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def fromOutcome (p : Parameters) (s : String) (r : RawResult) := attach s (baseReport p r)

theorem assemble (p : Parameters) (s : String) (r : RawResult) :
    fromOutcome p s r =
      {baseReport p r with input := if r.code = .exhausted then some s else none} := by
  unfold fromOutcome attach
  simp only [show (baseReport p r).verdict = verdictOf r.code from rfl,(classifies r.code).2.1]
  split <;> rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem channels (p : Parameters) (s : String) (r : RawResult) :
    ((fromOutcome p s r).input = some s ↔ r.code = .exhausted) ∧
    (fromOutcome p s r).witness = chosen r ∧
    ((fromOutcome p s r).input = none ∨ (fromOutcome p s r).witness = none) := by
  rw [assemble]
  simp only [baseReport,chosen_none]
  split <;> simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem missing_payload (p : Parameters) (s : String) (r : RawResult) :
    let x := fromOutcome p s r
    claim r.code ≠ none ∧ x.witness = none ∧ x.input = none ↔
      r.code = .found ∧ r.witness = none := by
  dsimp only
  rw [assemble]
  cases k : r.code <;> simp [baseReport,chosen_none,k,claim]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem same_subject (p : Parameters) (s t : String) (r : RawResult) :
    fromOutcome p s r = fromOutcome p t r ↔ r.code ≠ .exhausted ∨ s = t := by
  rw [assemble,assemble]
  split
  · rename_i h
    simp only [h,ne_eq,not_true_eq_false,false_or]
    exact ⟨fun e => Option.some.inj (congrArg Record.input e),fun e => by rw [e]⟩
  · simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def observedData (x : Record) :=
  (x.counters.visited,x.counters.generated,x.phases.backend,x.phases.extract)

def backendData (r : RawResult) := (r.visited,r.generated,r.analysis,r.extraction)

theorem data_preserved (p : Parameters) (s : String) (r : RawResult) :
    observedData (fromOutcome p s r) = backendData r ∧
    (fromOutcome p s r).cfg = p.cfg ∧ (fromOutcome p s r).counters.left = p.left ∧
    (fromOutcome p s r).phases = basePhases p r := by
  rw [assemble]
  exact ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def Equivalent (a b : RawResult) :=
  a.code = b.code ∧ backendData a = backendData b ∧
  (a.code = .found → a.witness = b.witness)

theorem recover_equiv {p : Parameters} {s : String} {a b : RawResult}
    (h : fromOutcome p s a = fromOutcome p s b) : Equivalent a b := by
  have d := congrArg observedData h
  rw [(data_preserved ..).1,(data_preserved ..).1] at d
  rw [assemble,assemble] at h
  have k := (ident_inj a.code b.code).mp (congrArg Record.id h)
  refine ⟨k,d,fun e => ?_⟩
  have f : chosen a = chosen b := congrArg Record.witness h
  rw [chosen,chosen,ite_eq_left e,ite_eq_left (k.symm.trans e)] at f
  have z := congrArg (Option.map Evidence.value) f
  simpa [Option.map_map,Function.comp_def,makeWitness] using z

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem report_eq (p : Parameters) (s : String) (a b : RawResult) :
    fromOutcome p s a = fromOutcome p s b ↔ Equivalent a b := by
  refine ⟨recover_equiv,?_⟩
  rintro ⟨k,d,w⟩
  have c := chosen_congr k w
  simp only [backendData,Prod.mk.injEq] at d
  obtain ⟨u,v,x,y⟩ := d
  simp only [fromOutcome,baseReport,basePhases,c,k,u,v,x,y]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem forward_inj {p : Parameters} {s : String} {a b : RawResult}
    (x : Forward s a) (y : Forward s b)
    (e : fromOutcome p s a = fromOutcome p s b) : a = b := by
  obtain ⟨k,d,_⟩ := recover_equiv e
  have w : a.witness = b.witness := x.2.2.1.trans (by rw [k,← y.2.2.1])
  have t : a.relation = b.relation := x.2.2.2.trans (by rw [k,← y.2.2.2])
  simp only [backendData,Prod.mk.injEq] at d
  rcases a with ⟨_,_,_,_,_,_,_⟩
  rcases b with ⟨_,_,_,_,_,_,_⟩
  simp only [RawResult.mk.injEq]
  exact ⟨k,w,t,d⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def relabel (w : Evidence) := {w with relation := "in_language"}

theorem label_fixed (w : Evidence) :
    relabel w = w ↔ w.relation = "in_language" := by
  cases w
  simp [relabel,eq_comm]

theorem label_invariant (w : Evidence) :
    (relabel w).value = w.value ∧ (relabel w).codepoints = w.codepoints ∧
      relabel (relabel w) = relabel w := ⟨rfl,rfl,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem chosen_stable (r : RawResult) : (chosen r).map relabel = chosen r := by
  cases k : chosen r with
  | none => rfl
  | some w => exact congrArg some ((label_fixed w).mpr (chosen_value k).2.1)

theorem constructed_stable (p : Parameters) (s : String) (r : RawResult) :
    (fromOutcome p s r).witness.map relabel = (fromOutcome p s r).witness := by
  rw [(channels ..).2.1,chosen_stable]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def commitCheck (x : Record) (v : Nat) : Record :=
  let t := {x.phases with validate := v}
  {x with witness := x.witness.map relabel, phases := t, total := MatchJSON.sum t 0}

theorem write_result (x : Record) (v : Nat) :
    (commitCheck x v).phases.validate = v ∧
    (commitCheck x v).total = x.phases.parse + x.phases.build + x.phases.backend +
      x.phases.extract + v := ⟨rfl,rfl⟩

theorem check_overwrite (x : Record) (a b : Nat) :
    commitCheck (commitCheck x a) b = commitCheck x b := by
  simp only [commitCheck,Option.map_map]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

inductive Check where
  | skip | accept | conflict (claimed actual : Bool)
  deriving DecidableEq, Repr

def inspect (v : Status) (actual : Bool) : Check :=
  match reading v with
  | none => .skip
  | some b => if actual = b then .accept else .conflict b actual

theorem check_cases (v : Status) (a : Bool) :
    (inspect v a = .skip ↔ reading v = none) ∧
    (inspect v a = .accept ↔ reading v = some a) ∧
    (inspect v a = .conflict (!a) a ↔ reading v = some (!a)) := by
  cases v <;> cases a <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem conflict_iff (v : Status) (a b c : Bool) :
    inspect v a = .conflict b c ↔ reading v = some b ∧ a = c ∧ b ≠ c := by
  cases v <;> cases a <;> cases b <;> cases c <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def validate (actual : Bool) (cost : Nat) (x : Record) : Option Record :=
  match inspect x.verdict actual with
  | .skip => some x
  | .accept => some (commitCheck x cost)
  | .conflict _ _ => none

def agrees (k : Code) (a : Bool) := ∀ b, claim k = some b → a = b

theorem validation_domain (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat) :
    (validate a v (fromOutcome p s r)).isSome = true ↔ agrees r.code a := by
  rw [assemble]
  simp only [validate,baseReport,agrees]
  cases r.code <;> cases a <;> simp [inspect,reading,claim,verdictOf]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem failure_cases (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat) :
    validate a v (fromOutcome p s r) = none ↔
      (r.code = .found ∧ a = false) ∨ (r.code = .exhausted ∧ a = true) := by
  rw [assemble]
  simp only [validate,baseReport]
  cases r.code <;> cases a <;> simp [inspect,reading,verdictOf]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def afterCheck (p : Parameters) (s : String) (r : RawResult) (v : Nat) :=
  let x := fromOutcome p s r
  if (claim r.code).isSome then commitCheck x v else x

theorem validate_iff (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat)
    (x : Record) :
    validate a v (fromOutcome p s r) = some x ↔
      agrees r.code a ∧ afterCheck p s r v = x := by
  simp only [afterCheck,validate,show (fromOutcome p s r).verdict = verdictOf r.code by
    rw [assemble]; rfl,agrees]
  cases r.code <;> cases a <;> simp [inspect,reading,verdictOf,claim]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem skipped (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat)
    (h : claim r.code = none) :
    validate a v (fromOutcome p s r) = some (fromOutcome p s r) ∧
    (afterCheck p s r v).phases.validate = 0 := by
  rw [validate_iff]
  have z : afterCheck p s r v = fromOutcome p s r := by simp [afterCheck,h]
  rw [z]
  refine ⟨⟨?_,rfl⟩,?_⟩
  · simp [agrees,h]
  · rw [assemble]; rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def payloadView (x : Record) :=
  (x.verdict,x.witness,x.id,x.detail,x.input,x.cfg,x.counters)

theorem public_preserved (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    payloadView (afterCheck p s r v) = payloadView (fromOutcome p s r) := by
  unfold afterCheck
  split
  · simp only [payloadView,commitCheck,constructed_stable]
  · rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def charge (k : Code) (v : Nat) := if (claim k).isSome then v else 0

theorem validated_clock (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    let x := afterCheck p s r v
    x.phases = {basePhases p r with validate := charge r.code v} ∧
      x.total = (fromOutcome p s r).total + charge r.code v := by
  dsimp only [afterCheck,charge]
  rw [assemble]
  split <;> exact ⟨rfl,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem visible_cost (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    afterCheck p s r v = fromOutcome p s r ↔ charge r.code v = 0 := by
  constructor
  · intro h
    have c := (validated_clock p s r v).2
    rw [h] at c
    omega
  · intro h
    unfold afterCheck
    split
    · rename_i k
      simp only [charge,k,↓reduceIte] at h
      subst v
      unfold commitCheck
      simp only [constructed_stable]
      rw [assemble]
      rfl
    · rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem kept (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    (afterCheck p s r v).witness = chosen r ∧
    (afterCheck p s r v).input = (if r.code = .exhausted then some s else none) ∧
    (afterCheck p s r v).verdict = verdictOf r.code := by
  have k := public_preserved p s r v
  rw [assemble] at k
  simp only [payloadView,baseReport,Prod.mk.injEq] at k
  exact ⟨k.2.1,k.2.2.2.2.1,k.1⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem positive_iff {p : Parameters} {s : String} {r : RawResult} {a : Bool}
    {v : Nat} {x : Record} (ok : validate a v (fromOutcome p s r) = some x) :
    (x.verdict = .yes → x.witness = some (makeWitness s)) ↔ Faithful s r := by
  obtain ⟨_,rfl⟩ := (validate_iff ..).mp ok
  obtain ⟨w,_,k⟩ := kept p s r v
  rw [k,w,chosen_exact,(classifies ..).1]
  exact ⟨fun h e => (h e).2,fun h e => ⟨e,h e⟩⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def injected (w : Option String) : RawResult := ⟨.found,w,none,1,0,0,0⟩

theorem arbitrary_witness (p : Parameters) (s : String) (w : Option String) (v : Nat) :
    ∃ x, validate true v (fromOutcome p s (injected w)) = some x ∧
      x.verdict = .yes ∧ x.witness = w.map makeWitness ∧ x.input = none := by
  refine ⟨afterCheck p s (injected w) v,?_,rfl,?_,rfl⟩
  · rfl
  · exact (kept p s (injected w) v).1

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem absent_witness (p : Parameters) (s : String) (v : Nat) :
    ∃ x, validate true v (fromOutcome p s (injected none)) = some x ∧
      x.verdict = .yes ∧ x.witness = none ∧ x.input = none ∧
      ¬ Faithful s (injected none) := by
  obtain ⟨x,h,k,w,t⟩ := arbitrary_witness p s none v
  exact ⟨x,h,k,w,t,by simp [Faithful,injected]⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem wrong_witness (p : Parameters) (s t : String) (v : Nat) (ne : t ≠ s) :
    ∃ x w, validate true v (fromOutcome p s (injected (some t))) = some x ∧
      x.verdict = .yes ∧ x.witness = some w ∧ w.value ≠ s ∧
      w.relation = "in_language" ∧ w.codepoints = w.value.length := by
  obtain ⟨x,h,k,b,_⟩ := arbitrary_witness p s (some t) v
  exact ⟨x,makeWitness t,h,k,b,ne,rfl,by simp only [makeWitness,String.length_toList]⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def guardWitness (s : String) (x : Record) :=
  if x.verdict = .yes then
    if x.witness = some (makeWitness s) then some x else none
  else some x

theorem guard_pass (s : String) (x y : Record) :
    guardWitness s x = some y ↔ (x.verdict = .yes → x.witness = some (makeWitness s)) ∧ x = y := by
  unfold guardWitness
  split
  · split <;> simp_all
  · simp_all

theorem guard_reject (s : String) (x : Record) :
    guardWitness s x = none ↔ x.verdict = .yes ∧ x.witness ≠ some (makeWitness s) := by
  unfold guardWitness
  split
  · split <;> simp_all
  · simp_all

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def strictCheck (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat) :=
  (validate a v (fromOutcome p s r)).bind (guardWitness s)

theorem strict_iff (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat)
    (x : Record) :
    strictCheck p s r a v = some x ↔
      validate a v (fromOutcome p s r) = some x ∧ Faithful s r := by
  rw [strictCheck,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y,h,k⟩
    obtain ⟨b,rfl⟩ := (guard_pass ..).mp k
    exact ⟨h,(positive_iff h).mp b⟩
  · rintro ⟨h,b⟩
    exact ⟨x,h,(guard_pass ..).mpr ⟨(positive_iff h).mpr b,rfl⟩⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem strict_eq {s : String} {r : RawResult} (h : Faithful s r)
    (p : Parameters) (a : Bool) (v : Nat) :
    strictCheck p s r a v = validate a v (fromOutcome p s r) := by
  cases e : validate a v (fromOutcome p s r) with
  | none => rw [strictCheck,e]; rfl
  | some x => exact (strict_iff ..).mpr ⟨e,h⟩

theorem strict_forward {s : String} {r : RawResult} (h : Forward s r)
    (p : Parameters) (a : Bool) (v : Nat) :
    strictCheck p s r a v = validate a v (fromOutcome p s r) :=
  strict_eq (forward_faithful h) p a v

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem strict_diff (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v : Nat) :
    strictCheck p s r a v ≠ validate a v (fromOutcome p s r) ↔
      agrees r.code a ∧ ¬ Faithful s r := by
  have q := validation_domain p s r a v
  cases e : validate a v (fromOutcome p s r) with
  | none =>
    rw [e] at q
    rw [strictCheck,e,← q]
    simp
  | some x =>
    rw [e] at q
    rw [Ne,strict_iff,e,← q]
    simp

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem maximal_filter (s : String) (x : Record) (f : Record → Option Record)
    (unchanged : ∀ y, f x = some y → x = y)
    (safe : ∀ y, f x = some y → y.verdict = .yes → y.witness = some (makeWitness s)) :
    ∀ y, f x = some y → guardWitness s x = some y := by
  intro y e
  have k := unchanged y e
  subst y
  exact (guard_pass ..).mpr ⟨safe x e,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem repeated_filter (s : String) (x : Record) :
    (guardWitness s x).bind (guardWitness s) = guardWitness s x := by
  cases e : guardWitness s x with
  | none => rfl
  | some y =>
    have k := ((guard_pass ..).mp e).2
    subst y
    exact e

theorem negative_filter (s : String) (x : Record) (k : x.verdict = .no) :
    guardWitness s x = some x := by simp [guardWitness,k]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem both_answers (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    (validate true v (fromOutcome p s r)).isSome = true ∧
    (validate false v (fromOutcome p s r)).isSome = true ↔
    claim r.code = none := by
  rw [validation_domain,validation_domain]
  unfold agrees
  cases claim r.code with
  | none => simp
  | some b => cases b <;> simp

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem completion (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    ∃ a, validate a v (fromOutcome p s r) = some (afterCheck p s r v) := by
  refine ⟨(claim r.code).getD false,(validate_iff ..).mpr ⟨?_,rfl⟩⟩
  intro b h
  rw [h]
  rfl

theorem answer_independent {p : Parameters} {s : String} {r : RawResult} {v : Nat}
    {a b : Bool} {x y : Record} (u : validate a v (fromOutcome p s r) = some x)
    (w : validate b v (fromOutcome p s r) = some y) : x = y :=
  ((validate_iff ..).mp u).2.symm.trans ((validate_iff ..).mp w).2

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem recover_after {p : Parameters} {s : String} {a b : RawResult} {v w : Nat}
    (h : afterCheck p s a v = afterCheck p s b w) : Equivalent a b := by
  have t := congrArg payloadView h
  rw [public_preserved,public_preserved,assemble,assemble] at t
  simp only [payloadView,baseReport,Prod.mk.injEq] at t
  have u := congrArg Record.phases h
  rw [(validated_clock ..).1,(validated_clock ..).1] at u
  have k := (ident_inj ..).mp t.2.2.1
  have c := t.2.2.2.2.2.2
  refine ⟨k,?_,?_⟩
  · exact Prod.ext (congrArg Counters.visited c) (Prod.ext (congrArg Counters.generated c)
      (Prod.ext (congrArg Phases.backend u) (congrArg Phases.extract u)))
  · intro e
    have f := t.2.1
    rw [chosen,chosen,ite_eq_left e,ite_eq_left (k.symm.trans e)] at f
    simpa [Option.map_map,Function.comp_def,makeWitness] using congrArg (Option.map Evidence.value) f

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem unique_result {p : Parameters} {s : String} {a b : RawResult} {v w : Nat}
    (x : Forward s a) (y : Forward s b)
    (e : afterCheck p s a v = afterCheck p s b w) :
    a = b ∧ charge a.code v = charge b.code w := by
  have k := forward_inj x y ((report_eq p s a b).mpr (recover_after e))
  have t := congrArg (fun z : Record => z.phases.validate) e
  rw [(validated_clock ..).1,(validated_clock ..).1] at t
  exact ⟨k,t⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def asDecision (s : String) : Code → Option Decision
  | .found => some (.yes s)
  | .exhausted => some (.no s)
  | .limit => some (.unknown true)
  | .timeout => some (.unknown false)
  | .unsupported => none

theorem decision_domain (s : String) (k : Code) :
    (asDecision s k).isSome = true ↔ k ≠ .unsupported := by
  cases k <;> simp [asDecision]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def origin : Decision → Code
  | .yes _ => .found
  | .no _ => .exhausted
  | .unknown true => .limit
  | .unknown false => .timeout

def belongs (s : String) : Decision → Prop
  | .yes w | .no w => w = s
  | .unknown _ => True

theorem decode_decision (s : String) (k : Code) (d : Decision) :
    asDecision s k = some d ↔ origin d = k ∧ belongs s d := by
  cases k <;> cases d with
  | unknown b => cases b <;> simp [origin,asDecision,belongs]
  | _ => simp [origin,asDecision,belongs,eq_comm]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem verdict_origin (d : Decision) : verdictOf (origin d) = statusOf d := by
  cases d with
  | unknown b => cases b <;> rfl
  | _ => rfl

theorem recover_decision {s : String} {k l : Code} {a b : Decision}
    (u : asDecision s k = some a) (v : asDecision s l = some b)
    (h : ident k = ident l) : a = b := by
  have e := (ident_inj ..).mp h
  subst l
  exact Option.some.inj (u.symm.trans v)

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

def normalized (p : Parameters) (r : RawResult) (v render : Nat) (d : Decision) : Document :=
  ⟨⟨d,p.cfg,⟨p.left,r.visited,r.generated⟩,
    {basePhases p r with validate := charge r.code v}⟩,render⟩

theorem normalized_fields (p : Parameters) (s : String) (r : RawResult) (v u : Nat) (d : Decision) :
    let x := normalized p r v u d
    let y := afterCheck p s r v
    x.pre.counters = y.counters ∧ x.pre.phases = y.phases ∧ x.pre.settings = y.cfg ∧
    x.renderingMs = u := by
  have k := public_preserved p s r v
  rw [assemble] at k
  simp only [payloadView,baseReport,Prod.mk.injEq] at k
  exact ⟨k.2.2.2.2.2.2.symm,(validated_clock ..).1.symm,k.2.2.2.2.2.1.symm,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI

theorem report_total (p : Parameters) (s : String) (r : RawResult) (v u : Nat) (d : Decision) :
    MatchJSON.sum (normalized p r v u d).pre.phases u = (afterCheck p s r v).total + u := by
  rw [(validated_clock ..).2,assemble]
  rfl

theorem fits_duration (p : Parameters) (s : String) (r : RawResult) (v u : Nat) (d : Decision) :
    Fits128 (normalized p r v u d).pre.phases u ↔
      u < 2^128 - (afterCheck p s r v).total := by
  rw [Fits128,report_total p s]
  omega

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def core (x : Record) : MatchLines.CoreFields :=
  ⟨x.verdict,x.witness.map Evidence.value,⟨lit x.detail,x.input,none⟩⟩

theorem core_preserved (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    core (afterCheck p s r v) = core (fromOutcome p s r) := by
  have h := public_preserved p s r v
  simp only [payloadView,Prod.mk.injEq] at h
  simp only [core,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem core_iff (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (d : Decision) (h : asDecision s r.code = some d) :
    core (afterCheck p s r v) = MatchLines.normalFields d ↔ Faithful s r := by
  rw [core_preserved,assemble]
  cases k : r.code <;> simp only [k,asDecision,Option.some.injEq] at h
  all_goals try contradiction
  all_goals subst d
  all_goals simp [core,baseReport,verdictOf,chosen,k,Faithful,MatchLines.normalFields,
    message,MatchText.reason,Option.map_eq_some_iff,makeWitness]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem unrepresentable (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (k : r.code = .unsupported) (x : Reply) :
    core (afterCheck p s r v) ≠ MatchLines.fields x := by
  rw [core_preserved,assemble]
  intro e
  have f := congrArg MatchLines.CoreFields.verdict e
  have m := congrArg (fun y : MatchLines.CoreFields => y.diag.message) e
  cases x with
  | declined z => simp [core,baseReport,k,verdictOf,MatchLines.fields,MatchLines.issueFields] at f
  | normal z =>
    simp only [core,baseReport,k,verdictOf,MatchLines.fields] at f m
    cases a : z.pre.d with
    | yes w | no w => simp [a,MatchLines.normalFields] at f
    | unknown b =>
      rw [a] at m
      have t : lit (message .unsupported) = MatchText.reason b := m
      cases b <;> revert t <;> decide

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def stat (x : Record) : MatchLines.StatsFields :=
  ⟨x.counters.left,none,x.counters.visited,x.cfg.cap,x.counters.generated,x.cfg.timeout,none⟩

theorem stat_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat) (d : Decision) :
    stat (afterCheck p s r v) = MatchLines.statistics (.normal (normalized p r v u d)) := by
  have k := normalized_fields p s r v u d
  dsimp only at k
  rw [stat,← k.1,← k.2.2.1]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def attachedRows (f : Bool) (x : Record) :=
  if MatchLines.enabled f x.verdict then MatchLines.statsRows (stat x) else []

theorem attached_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (f : Bool) :
    attachedRows f (afterCheck p s r v) =
      MatchLines.footer f (.normal (normalized p r v u d)) := by
  have t := (decode_decision ..).mp h
  rw [attachedRows,stat_eq p s r v u d,(kept ..).2.2,← t.1,verdict_origin,
    MatchLines.footer,MatchLines.fields_verdict]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def reportRows (f : Bool) (x : Record) :=
  MatchLines.coreRows (core x) ++ attachedRows f x

theorem rows_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (f : Bool) :
    reportRows f (afterCheck p s r v) =
      MatchLines.rows f (.normal (normalized p r v u d)) := by
  rw [reportRows,attached_eq p s r v u d h,(core_iff p s r v d h).mpr b]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def initial (f : Bool) (x : Record) := MatchLines.writeRows (reportRows f x) ByteArray.empty

theorem initial_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (f : Bool) :
    initial f (afterCheck p s r v) =
      MatchLines.buffer f (.normal (normalized p r v u d)) := by
  rw [initial,rows_eq p s r v u d h b,MatchLines.buffer]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def choosePath (g f : Bool) (x : Record) : MatchLines.Path :=
  if g && !MatchLines.enabled f x.verdict then .bypass else
    match MatchBytes.rfind (initial f x) MatchLines.needle with
    | none => .miss
    | some i => .hit i

theorem path_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (g f : Bool) :
    choosePath g f (afterCheck p s r v) =
      MatchLines.route g f (.normal (normalized p r v u d)) := by
  rw [choosePath,initial_eq p s r v u d h b,MatchLines.route_eq,
    (kept ..).2.2,← ((decode_decision ..).mp h).1,verdict_origin]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def stamp (u : Nat) (x : Record) := MatchLines.refresh ⟨x.phases,0,x.total⟩ u

theorem stamp_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat) (d : Decision) :
    let x := afterCheck p s r v
    stamp u x = MatchLines.refreshReply (.normal (normalized p r v u d)) 0 x.total := by
  dsimp only
  rw [stamp,← (normalized_fields p s r v u d).2.1]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def traceRecord (g f : Bool) (u : Nat) (x : Record) : Option MatchLines.Trace := do
  let t ← stamp u x
  let action := choosePath g f x
  let dst ← MatchLines.applyPath (initial f x) t action
  return ⟨reportRows f x ++ [[]],initial f x,t,action,dst⟩

theorem trace_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (g f : Bool) :
    traceRecord g f u (afterCheck p s r v) =
      MatchLines.traceRun g f (.normal (normalized p r v u d)) 0 0 := by
  rw [MatchLines.old_independent g f _ 0 0 0 (afterCheck p s r v).total,
    traceRecord,MatchLines.traceRun,stamp_eq p s r v u d,
    rows_eq p s r v u d h b,initial_eq p s r v u d h b,path_eq p s r v u d h b]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem trace_domain (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (g f : Bool) :
    (∃ t, traceRecord g f u (afterCheck p s r v) = some t) ↔
      (afterCheck p s r v).total + u < 2^128 := by
  rw [trace_eq p s r v u d h b,MatchLines.trace_exists,← report_total p s r v u d]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def publishRecord (g f : Bool) (ci : CI) (u : Nat) (x : Record) :=
  (traceRecord g f u x).map (fun t => MatchCLI.report ci x.verdict t.result)

theorem publish_eq (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (d : Decision) (h : asDecision s r.code = some d) (b : Faithful s r) (g f : Bool) (ci : CI) :
    publishRecord g f ci u (afterCheck p s r v) =
      MatchLines.runLines g f ci (.result (.normal (normalized p r v u d))) := by
  rw [publishRecord,trace_eq p s r v u d h b,MatchLines.runLines,
    (kept ..).2.2,← ((decode_decision ..).mp h).1,verdict_origin]
  apply congrArg (fun fn => Option.map fn _)
  funext t
  exact (MatchLines.published ci (.normal (normalized p r v u d)) t).symm

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def runReport (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) :=
  (validate a v (fromOutcome p s r)).bind (publishRecord g f ci u)

theorem report_run (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) (k : agrees r.code a) :
    runReport p s r a v u g f ci = publishRecord g f ci u (afterCheck p s r v) := by
  rw [runReport,(validate_iff ..).mpr ⟨k,rfl⟩]
  rfl

theorem disagreement (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) (k : ¬ agrees r.code a) :
    runReport p s r a v u g f ci = none := by
  have h := validation_domain p s r a v
  cases e : validate a v (fromOutcome p s r) with
  | none => rw [runReport,e]; rfl
  | some x => rw [e] at h; exact (k (h.mp rfl)).elim

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem refine_run (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) (d : Decision) (h : asDecision s r.code = some d)
    (b : Faithful s r) (k : agrees r.code a) :
    runReport p s r a v u g f ci =
      MatchLines.runLines g f ci (.result (.normal (normalized p r v u d))) := by
  rw [report_run p s r a v u g f ci k,publish_eq p s r v u d h b]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem report_domain (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) (b : Forward s r) :
    (∃ y, runReport p s r a v u g f ci = some y) ↔
      agrees r.code a ∧ (afterCheck p s r v).total + u < 2^128 := by
  by_cases k : agrees r.code a
  · obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp ((decision_domain s r.code).mpr b.1)
    rw [refine_run p s r a v u g f ci d h (forward_faithful b) k,
      eq_true k,true_and,← report_total p s r v u d]
    simp only [MatchLines.explained_iff,MatchLines.lines_domain]
    rfl
  · rw [disagreement p s r a v u g f ci k]
    simp [k]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem missing_text (p : Parameters) (s : String) (v : Nat) :
    readText (initial false (afterCheck p s (injected none) v)) = some (lit "YES\n") := by
  rw [initial,MatchLines.decode_rows,reportRows,core_preserved,attachedRows,(kept ..).2.2]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem substituted_text (p : Parameters) (s t : String) (v : Nat) :
    readText (initial false (afterCheck p s (injected (some t)) v)) =
      some (MatchText.yesLead ++ (quoted t ++ ['\n'])) := by
  rw [initial,MatchLines.decode_rows,reportRows,core_preserved,attachedRows,(kept ..).2.2]
  change some (MatchLines.emit (MatchLines.coreRows (MatchLines.normalFields (.yes t)) ++ [])) = _
  rw [List.append_nil,MatchLines.yes_emit]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem compact_inj (p : Parameters) (s t w : String) (v : Nat) :
    initial false (afterCheck p s (injected (some t)) v) =
      initial false (afterCheck p s (injected (some w)) v) ↔ t = w := by
  constructor
  · intro e
    have k := congrArg readText e
    rw [substituted_text,substituted_text,Option.some.injEq,List.append_cancel_left_eq,
      quoted_split] at k
    exact k.1
  · rintro rfl
    rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem same_positive (p : Parameters) (s t : String) (w : Option String) (v : Nat) :
    afterCheck p s (injected w) v = afterCheck p t (injected w) v := by
  have e := (same_subject p s t (injected w)).mpr (.inl (by simp [injected]))
  simp only [afterCheck,e]

theorem no_subject_decoder (p : Parameters) (v : Nat) (read : ByteArray → String) :
    ¬ ∀ s : String, read (initial false (afterCheck p s (injected none) v)) = s := by
  intro k
  have a := k ""
  rw [same_positive p "" "a",k] at a
  contradiction

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem unsupported_pass (p : Parameters) (s : String) (r : RawResult)
    (k : r.code = .unsupported) (a : Bool) (v : Nat) :
    validate a v (fromOutcome p s r) = some (fromOutcome p s r) ∧
    (fromOutcome p s r).verdict = .unknown ∧
    (fromOutcome p s r).id = "match.unsupported" ∧
    (fromOutcome p s r).witness = none ∧ asDecision s r.code = none := by
  refine ⟨(skipped p s r a v (by rw [k]; rfl)).1,?_⟩
  rw [assemble]
  simp [baseReport,k,verdictOf,ident,chosen_none,asDecision]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

def strictRun (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) :=
  (strictCheck p s r a v).bind (publishRecord g f ci u)

theorem strict_output (p : Parameters) (s : String) (r : RawResult) (a : Bool) (v u : Nat)
    (g f : Bool) (ci : CI) (h : Forward s r) :
    strictRun p s r a v u g f ci = runReport p s r a v u g f ci := by
  rw [strictRun,strict_forward h,runReport]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaMatch (Stop)
def resultCode : Stop → Code
  | .decided true => .found
  | .decided false => .exhausted
  | .stateLimit _ => .limit
  | .timeout => .timeout

theorem stop_claim (k : Stop) (b : Bool) :
    claim (resultCode k) = some b ↔ k = .decided b := by
  cases k with
  | decided x => cases x <;> cases b <;> simp [resultCode,claim]
  | _ => simp [resultCode,claim]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaMatch (Stop)
theorem decision_of_stop (s : String) (k : Stop) :
    asDecision s (resultCode k) = some (decideStop s k) ∧
    ident (resultCode k) = MatchJSON.diagnostic (decideStop s k) ∧
    resultCode k ≠ .unsupported := by
  cases k with
  | decided b => cases b <;> simp [resultCode,decideStop,asDecision,ident,MatchJSON.diagnostic]
  | _ => simp [resultCode,decideStop,asDecision,ident,MatchJSON.diagnostic]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaMatch (Stop)
theorem agree_stop (k : Stop) (a : Bool) :
    agrees (resultCode k) a ↔ ∀ b, k = .decided b → a = b := by
  simp only [agrees,stop_claim]

theorem agree_of_answers (s : String) (k : Stop) (a : Bool) {member fits : Prop}
    (truth : a = true ↔ member)
    (answers : AnalysisContract.Answers (MatchJSON.verdict (decideStop s k)) member fits) :
    agrees (resultCode k) a := by
  rw [agree_stop]
  rintro b rfl
  cases b with
  | true => exact truth.mpr ((answers.1.mp rfl).1)
  | false =>
    have h := (answers.2.1.mp rfl).1
    exact Bool.eq_false_iff.mpr (fun e => h (truth.mp e))

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Nfa Resources)
open RustPublicParsedMatch (sourceWord)
open RegexSourceLanguage (Policy PatternLanguage)

def memberOf (p : Policy) (pat s : String) := sourceWord s ∈ PatternLanguage p pat.toList

theorem replay_source (p : Policy) (pat s : String) (z : RustParserRecursive.Parsed)
    (rs : Resources) (g : Nfa) (same : rs.wordMax = p.wordMax) (pos : 1 ≤ p.wordMax)
    (rep : p.maxRepeat ≤ p.wordMax) (parsed : RustParserAnchors.checkedWhole p pat = .ok z)
    (room : RustNfaCompile.BuildEnvelope rs [] z.expr)
    (built : RustNfaCompile.fromExpr rs z.expr = some g) :
    ∃ b k, MatchEarlyExit.replay g rs.stateSlots (sourceWord s) = some (b,k) ∧
      (b = true ↔ memberOf p pat s) ∧ k ≤ s.length ∧ (k < s.length → b = false) := by
  obtain ⟨g',build,wf,_,_,meaning⟩ :=
    RustParserSound.parsed_compilation p pat z rs same pos rep parsed room
  have e := Option.some.inj (built.symm.trans build)
  subst g'
  obtain ⟨b,k,h,y,le,_,_,early⟩ := MatchSubjectIdentity.replay_bytes wf rs.stateSlots wf.stateSlots s
  exact ⟨b,k,h,y.trans (((RustNfaArena.interpret g wf).accepts_iff_mathlib _).symm.trans
    (meaning _)),le,early⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Nfa)
open RustPublicParsedMatch (sourceWord)
def independently (g : Nfa) (slots : Nat) (s : String) (r : RawResult)
    (p : Parameters) (v : Nat) : Option Record :=
  let x := fromOutcome p s r
  match reading x.verdict with
  | none => some x
  | some _ => do
    let (b,_) ← MatchEarlyExit.replay g slots (sourceWord s)
    validate b v x

theorem skip_oracle (g : Nfa) (slots : Nat) (s : String) (r : RawResult)
    (p : Parameters) (v : Nat) (k : claim r.code = none) :
    independently g slots s r p v = some (fromOutcome p s r) := by
  have e : reading (fromOutcome p s r).verdict = none := by
    rw [assemble]
    exact (read_verdict r.code).trans k
  simp only [independently,e]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Nfa)
open RustPublicParsedMatch (sourceWord)
theorem replay_result {g : Nfa} {slots : Nat} {s : String} {b : Bool} {k : Nat}
    (h : MatchEarlyExit.replay g slots (sourceWord s) = some (b,k))
    (r : RawResult) (p : Parameters) (v : Nat) :
    independently g slots s r p v = validate b v (fromOutcome p s r) := by
  cases e : claim r.code with
  | none => rw [skip_oracle g slots s r p v e,(skipped p s r b v e).1]
  | some a =>
    have z : reading (fromOutcome p s r).verdict = some a := by
      rw [assemble]
      exact (read_verdict r.code).trans e
    simp only [independently,z,h,Option.bind_eq_bind,Option.bind_some]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Nfa)
open RustPublicParsedMatch (sourceWord)
theorem independent_check {g : Nfa} {slots : Nat} {s : String} {b : Bool} {k : Nat}
    (h : MatchEarlyExit.replay g slots (sourceWord s) = some (b,k))
    (r : RawResult) (p : Parameters) (v : Nat) (stop : RustNfaMatch.Stop)
    (code : r.code = resultCode stop) {member fits : Prop} (truth : b = true ↔ member)
    (ans : AnalysisContract.Answers (MatchJSON.verdict (decideStop s stop)) member fits) :
    independently g slots s r p v = some (afterCheck p s r v) := by
  rw [replay_result h,validate_iff]
  exact ⟨code.symm ▸ agree_of_answers s stop b truth ans,rfl⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RustNfaMatch (Report)
def lower (x : Raw) : RawResult :=
  ⟨resultCode x.status,x.witness,x.relation,x.visited,x.generated,x.analysisMs,0⟩

theorem lower_data (c : Context) (r : Report) :
    backendData (lower (MirLoop.expected c r)) =
      (r.position.seen.card,r.transitions,c.nanos r.polls / 1000000,0) := rfl

theorem lower_witness (s : String) (o : Raw) :
    Faithful s (lower o) ↔
      (o.status = .decided true → o.witness = some s) := by
  have k := (claim_cases (resultCode o.status)).1.symm.trans (stop_claim o.status true)
  simp only [Faithful,lower,k]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Context)
open RustNfaMatch (Report)
theorem forward_expected (c : Context) (r : Report) :
    Forward c.subject (lower (MirLoop.expected c r)) := by
  have k := (claim_cases (resultCode r.stop)).1.symm.trans (stop_claim r.stop true)
  refine ⟨(decision_of_stop c.subject r.stop).2.2,rfl,?_,?_⟩ <;>
    simp only [lower,MirLoop.expected,MirEntry.answer,decide_eq_true_eq,k]

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

theorem gateway_verdict (left cap timeout : Nat) (s : String) (r : RustNfaMatch.Report) :
    (AnalysisGateway.project left cap timeout s r).verdict =
      MatchJSON.verdict (decideStop s r.stop) := by
  have k := MatchJSON.gateway s ⟨false,cap,timeout,0,false⟩ left ⟨0,0,0,0,0⟩ r
  exact (congrArg AnalysisDispatch.Output.verdict k).symm

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
def params (policy : Policy) (c : Context) (m : Measured) : Parameters :=
  ⟨settings policy c.cap c.deadline,c.g.states.length,m.parsingMs,m.buildMs⟩

theorem charge_eq (m : Measured) (k : RustNfaMatch.Stop) :
    charge (resultCode k) m.validationMs = validationCost m k := by
  cases k with
  | decided b => cases b <;> rfl
  | _ => rfl

theorem measured_phases (policy : Policy) (c : Context) (m : Measured) (x : Raw) :
    {(basePhases (params policy c m) (lower x)) with
      validate := charge (lower x).code m.validationMs} = durations m x := by
  rw [show (lower x).code = resultCode x.status from rfl,charge_eq]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
theorem document_eq (policy : Policy) (c : Context) (m : Measured) (x : Raw) :
    normalized (params policy c m) (lower x) m.validationMs m.renderingMs
      (decideStop c.subject x.status) = materialize policy c m x := by
  rw [normalized,measured_phases]
  rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
def writtenReport (policy : Policy) (c : Context) (m : Measured) (o : Raw) :=
  afterCheck (params policy c m) c.subject (lower o) m.validationMs

theorem written_fields (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (h : Forward c.subject (lower o)) :
    let recd := writtenReport policy c m o
    let doc := materialize policy c m o
    core recd = MatchLines.fields (.normal doc) ∧
    stat recd = MatchLines.statistics (.normal doc) ∧
    recd.id = MatchJSON.diagnostic doc.pre.d ∧
    recd.total + m.renderingMs = elapsed (.result (.normal doc)) := by
  let p := params policy c m
  have z := decision_of_stop c.subject o.status
  have k := public_preserved p c.subject (lower o) m.validationMs
  rw [assemble] at k
  simp only [payloadView,Prod.mk.injEq] at k
  dsimp only
  rw [← document_eq]
  exact ⟨(core_iff p _ _ _ _ z.1).mpr (forward_faithful h),stat_eq ..,
    k.2.2.1.trans z.2.1,(report_total p c.subject (lower o) m.validationMs
      m.renderingMs (decideStop c.subject o.status)).symm⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
def inspectRaw (policy : Policy) (c : Context) (m : Measured) (o : Raw) :=
  independently c.g c.slots c.subject (lower o) (params policy c m) m.validationMs

def applyGuard (strict : Bool) (s : String) (x : Record) :=
  if strict then guardWitness s x else some x

def processRaw (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (strict g f : Bool) (ci : CI) :=
  ((inspectRaw policy c m o).bind (applyGuard strict c.subject)).bind
    (publishRecord g f ci m.renderingMs)

theorem guard_expected (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (b : Forward c.subject (lower o)) (strict : Bool) :
    applyGuard strict c.subject (writtenReport policy c m o) = some (writtenReport policy c m o) := by
  unfold applyGuard
  split
  · apply (guard_pass ..).mpr
    refine ⟨?_,rfl⟩
    unfold writtenReport
    obtain ⟨w,_,e⟩ := kept (params policy c m) c.subject (lower o) m.validationMs
    rw [w,e,chosen_exact,(classifies ..).1]
    exact fun k => ⟨k,forward_faithful b k⟩
  · rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
theorem raw_eq (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (b : Forward c.subject (lower o))
    (h : inspectRaw policy c m o = some (writtenReport policy c m o))
    (strict g f : Bool) (ci : CI) :
    processRaw policy c m o strict g f ci =
      MatchLines.runLines g f ci (.result (.normal (materialize policy c m o))) := by
  rw [processRaw,h,Option.bind_some,guard_expected policy c m o b,Option.bind_some,
    writtenReport,← document_eq]
  exact publish_eq _ _ _ _ _ _ (decision_of_stop c.subject o.status).1 (forward_faithful b) g f ci

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Context)
open RustNfaMatch (Report)
open RustPublicParsedMatch (sourceWord)
open RegexSourceLanguage (Policy)

def CertifiedReturn (policy : Policy) (c : Context) (o : MirLocals.Raw) :=
  Forward c.subject (lower o) ∧ ∀ m, inspectRaw policy c m o = some (writtenReport policy c m o)

theorem certify (policy : Policy) (c : Context) (r : Report) (b : Bool) (k : Nat)
    (run : MatchEarlyExit.replay c.g c.slots (sourceWord c.subject) = some (b,k))
    {member fits : Prop} (truth : b = true ↔ member)
    (ans : AnalysisContract.Answers
      (AnalysisGateway.project c.g.states.length c.cap c.deadline c.subject r).verdict member fits) :
    CertifiedReturn policy c (MirLoop.expected c r) := by
  rw [gateway_verdict] at ans
  exact ⟨forward_expected c r,fun m =>
    independent_check run _ (params policy c m) m.validationMs r.stop rfl truth ans⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
def Published (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (g f : Bool) (ci : CI) (y : Process) : Prop :=
  let x := writtenReport policy c m o
  let doc := materialize policy c m o
  inspectRaw policy c m o = some x ∧
  (x.verdict = .yes → x.witness = some (makeWitness c.subject)) ∧
  (x.verdict = .no → x.input = some c.subject) ∧
  core x = MatchLines.fields (.normal doc) ∧ stat x = MatchLines.statistics (.normal doc) ∧
  x.id = MatchJSON.diagnostic doc.pre.d ∧ x.total + m.renderingMs = elapsed (.result (.normal doc)) ∧
  ∃ t, traceRecord g f m.renderingMs x = some t ∧
    MatchLines.SoundTrace g f (.normal doc) t ∧
    (∀ i, t.action = .hit i → MatchLines.EditWitness t i) ∧
    MatchCLI.report ci x.verdict t.result = y

theorem written_payload (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (b : Forward c.subject (lower o)) :
    let x := writtenReport policy c m o
    (x.verdict = .yes → x.witness = some (makeWitness c.subject)) ∧
    (x.verdict = .no → x.input = some c.subject) := by
  dsimp only [writtenReport]
  have ⟨w,i,k⟩ := kept (params policy c m) c.subject (lower o) m.validationMs
  rw [w,i,k,chosen_exact,(classifies ..).1,(classifies ..).2.1]
  exact ⟨fun h => ⟨h,forward_faithful b h⟩,fun h => ite_eq_left h⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open MirLocals (Raw Context)
open RegexSourceLanguage (Policy)
theorem published (policy : Policy) (c : Context) (m : Measured) (o : Raw)
    (b : CertifiedReturn policy c o) (strict g f : Bool) (ci : CI) (y : Process)
    (h : processRaw policy c m o strict g f ci = some y) :
    Published policy c m o g f ci y := by
  have ⟨a,k⟩ := written_payload policy c m o b.1
  have ⟨u,w,i,j⟩ := written_fields policy c m o b.1
  refine ⟨b.2 m,a,k,u,w,i,j,?_⟩
  rw [processRaw,b.2 m,Option.bind_some,guard_expected policy c m o b.1,Option.bind_some,
    publishRecord,Option.map_eq_some_iff] at h
  obtain ⟨t,e,rfl⟩ := h
  refine ⟨t,e,?_,?_,rfl⟩
  all_goals
    rw [writtenReport,trace_eq _ _ _ _ m.renderingMs _ (decision_of_stop c.subject o.status).1
      (forward_faithful b.1),document_eq] at e
  · exact MatchLines.trace_sound e
  · exact fun _ h => MatchLines.edit_witness e h

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
def Linked (rs : Resources) (dbg : Bool) (clock : Nat → Nat) (q : Request) (z : Parsed) : Prop :=
  ∃ graph o, RustNfaCompile.fromExpr rs z.expr = some graph ∧
    tableEngine (context q rs dbg clock graph) = some o ∧
    CertifiedReturn q.policy (context q rs dbg clock graph) o

theorem link_accepted {cs ns a t text : String} (image : text = MirBlocks.listing)
    (rs : Resources) (dbg : Bool) (clock : Nat → Nat) (q : Request) (z : Parsed)
    (room : Admissible rs q) (parsed : RustParserAnchors.checkedWhole q.policy q.pattern = .ok z)
    (h : Accepted cs ns a t text dbg q.policy rs q.pattern q.subject q.cap q.deadline clock z) :
    Linked rs dbg clock q z := by
  rw [Admissible,parsed] at room
  obtain ⟨same,pos,rep,build,_⟩ := room
  obtain ⟨graph,_,_,r,_,built,_,_,ran,_,_,_,_,_,_,_,_,_,_,_,ans,_⟩ := h
  obtain ⟨b,k,check,truth,_⟩ :=
    replay_source _ _ q.subject z rs graph same pos rep parsed build built
  rw [listing_engine text image] at ran
  let c := context q rs dbg clock graph
  exact ⟨graph,MirLoop.expected c r,built,ran,certify q.policy c r b k check truth ans⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
open AnalysisFiles (extract pinned)
def Ready (rs : Resources) (dbg : Bool) (clock : Nat → Nat) (q : Request) :=
  ∀ z, ParserSites.parse q.policy q.pattern = .ok z → Linked rs dbg clock q z

theorem ready (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (rs : Resources) (dbg : Bool)
    (clock : Nat → Nat) (q : Request) (room : Admissible rs q) : Ready rs dbg clock q := by
  intro z parsed
  have h := ParserSites.acceptance cs ns a t text ok image dbg rs q clock room z parsed
  exact link_accepted image rs dbg clock q z room ((ParserSites.parse_ok ..).mp parsed) h.1

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
def executeReport (engine : Engine) (rs : Resources) (dbg : Bool) (clock : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (strict g f : Bool) : Option Process :=
  match ParserSites.parse q.policy q.pattern with
  | .error e => MatchLines.runLines g f ci (rejectedBy q m e.report)
  | .ok z => do
    let graph ← RustNfaCompile.fromExpr rs z.expr
    let c := context q rs dbg clock graph
    let o ← engine c
    processRaw q.policy c m o strict g f ci

theorem early_eq (engine : Engine) (rs : Resources) (dbg : Bool) (clock : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (strict g f : Bool)
    (rejected : ∀ z, ParserSites.parse q.policy q.pattern ≠ .ok z) :
    executeReport engine rs dbg clock q m ci strict g f =
      MatchLines.executeLines engine rs dbg clock q m ci g f := by
  cases e : ParserSites.parse q.policy q.pattern with
  | ok z => exact (rejected z e).elim
  | error w =>
    rw [executeReport,MatchLines.executeLines,ParserSites.prepareAt,e]
    rfl

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
theorem execution_eq {rs : Resources} {dbg : Bool} {clock : Nat → Nat} {q : Request}
    (h : Ready rs dbg clock q) (m : Measured) (ci : CI) (strict g f : Bool) :
    executeReport tableEngine rs dbg clock q m ci strict g f =
      MatchLines.executeLines tableEngine rs dbg clock q m ci g f := by
  cases e : ParserSites.parse q.policy q.pattern with
  | error w => exact early_eq _ _ _ _ _ _ _ _ _ _ (by simp [e])
  | ok z =>
    obtain ⟨graph,o,built,ran,b⟩ := h z e
    rw [executeReport,MatchLines.executeLines,ParserSites.prepareAt,e]
    simp only [built,Option.bind_eq_bind,Option.bind_some,ran,Option.pure_def]
    exact raw_eq _ _ _ _ b.1 (b.2 m) strict g f ci

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
def Attribution (rs : Resources) (dbg : Bool) (clock : Nat → Nat) (q : Request)
    (m : Measured) (ci : CI) (g f : Bool) (y : Process) : Prop :=
  ∀ z, ParserSites.parse q.policy q.pattern = .ok z →
    ∃ graph o, RustNfaCompile.fromExpr rs z.expr = some graph ∧
      tableEngine (context q rs dbg clock graph) = some o ∧
      (∀ graph' o', RustNfaCompile.fromExpr rs z.expr = some graph' →
        tableEngine (context q rs dbg clock graph') = some o' → graph' = graph ∧ o' = o) ∧
      CertifiedReturn q.policy (context q rs dbg clock graph) o ∧
      Published q.policy (context q rs dbg clock graph) m o g f ci y

theorem attributed {rs : Resources} {dbg : Bool} {clock : Nat → Nat} {q : Request}
    (h : Ready rs dbg clock q) (m : Measured) (ci : CI) (strict g f : Bool) (y : Process)
    (k : executeReport tableEngine rs dbg clock q m ci strict g f = some y) :
    Attribution rs dbg clock q m ci g f y := by
  intro z e
  obtain ⟨graph,o,built,ran,b⟩ := h z e
  refine ⟨graph,o,built,ran,?_,b,?_⟩
  · intro graph' o' a t
    have u := Option.some.inj (a.symm.trans built)
    subst graph'
    exact ⟨rfl,Option.some.inj (t.symm.trans ran)⟩
  · rw [executeReport,e] at k
    simp only [built,Option.bind_eq_bind,Option.bind_some,ran] at k
    exact published _ _ _ _ b strict g f ci y k

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
theorem policies {rs : Resources} {dbg : Bool} {clock : Nat → Nat} {q : Request}
    (h : Ready rs dbg clock q) (m : Measured) (ci : CI) (strict f : Bool) :
    let run := executeReport tableEngine rs dbg clock q m ci
    run strict false f = executeText tableEngine rs dbg clock q m ci f ∧
    MatchBytes.Aligned ci (run false false f) (run strict true f) ∧
    (run false false f ≠ run strict true f ↔ ∃ v,
       ParserSites.prepareAt tableEngine rs dbg clock q m = some v ∧
       FitsTime v ∧ MatchBytes.Risk f v) := by
  dsimp only
  simp only [execution_eq h,MatchLines.execution]
  exact ⟨MatchBytes.original_eq ..,MatchBytes.prepared _ f ci,MatchBytes.difference _ f ci⟩

end RegexRel.MatchReport

namespace RegexRel.MatchReport

open MatchJSON MatchCLI MatchText

open RustNfaArena (Resources)
open AnalysisFiles (extract pinned)
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (keys : List ParserSites.Key) (pin : keys = ParserSites.keys)
    (dbg : Bool) (rs : Resources) (q : Request) (clock : Nat → Nat) (room : Admissible rs q) :
    executeReport (Outer.interpret text) = executeReport tableEngine ∧
    Ready rs dbg clock q ∧
    (∀ m ci strict g f, executeReport tableEngine rs dbg clock q m ci strict g f =
      MatchLines.executeLines tableEngine rs dbg clock q m ci g f) ∧
    (∀ m ci strict g f y, executeReport tableEngine rs dbg clock q m ci strict g f = some y →
      MatchLines.BoundLines keys tableEngine rs dbg clock q m ci g f y ∧
      Attribution rs dbg clock q m ci g f y) ∧
    (∀ m ci strict f,
      let run := executeReport tableEngine rs dbg clock q m ci
      run strict false f = executeText tableEngine rs dbg clock q m ci f ∧
      MatchBytes.Aligned ci (run false false f) (run strict true f) ∧
      (run false false f ≠ run strict true f ↔ ∃ v,
        ParserSites.prepareAt tableEngine rs dbg clock q m = some v ∧ FitsTime v ∧
          MatchBytes.Risk f v)) ∧
    (match ParserSites.parse q.policy q.pattern with
    | .error w => ParserSites.Refusal (extract cs ns a t) dbg rs clock q w ∧
        EarlyText rs dbg clock q w
    | .ok z => ParserSites.Acceptance cs ns a t text dbg rs q clock z ∧
        SuccessfulText text rs q dbg clock z) := by
  have h := ready cs ns a t text ok image rs dbg clock q room
  have old := MatchLines.contract cs ns a t text ok image keys pin dbg rs q clock room
  refine ⟨congrArg executeReport (listing_engine text image),h,execution_eq h,?_,policies h,
    old.2.2.2⟩
  intro m ci strict g f y k
  refine ⟨old.2.1 m ci g f y ?_,attributed h m ci strict g f y k⟩
  exact (execution_eq h m ci strict g f).symm.trans k

end RegexRel.MatchReport
