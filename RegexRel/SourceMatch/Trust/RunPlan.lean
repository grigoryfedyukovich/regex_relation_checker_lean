module
public import RegexRel.SourceMatch.Trust.LiveBuildJournal

/-! Composition of suspended phases. The executable evaluates a continuation
only after the preceding checks pass. The unbounded result and request list
are observations used in proofs, never inputs to the execution. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

def Plan.result : Plan Cut α → Option α
  | .done out => out
  | .issue _ resume => (resume ()).result

def Plan.bind (p : Plan Cut α) (k : α → Plan Cut β) : Plan Cut β :=
  match p with
  | .done none => .done none
  | .done (some x) => k x
  | .issue e resume => .issue e (fun u => (resume u).bind k)

theorem Plan.result_bind (p : Plan Cut α) (k : α → Plan Cut β) :
    (p.bind k).result = p.result.bind (fun x => (k x).result) := by
  induction p with
  | done x => cases x <;> rfl
  | issue e r ih => exact ih ()

theorem Plan.result_walk (cuts : List Cut) (resume : Unit → Plan Cut α) :
    (walk cuts resume).result = (resume ()).result := by
  induction cuts with
  | nil => rfl
  | cons e es ih => exact ih

theorem Plan.result_mapCuts (tag : Cut → Next) (p : Plan Cut α) :
    (p.mapCuts tag).result = p.result := by
  induction p with
  | done _ => rfl
  | issue e r ih => exact ih ()

theorem Plan.result_mapValue (f : α → β) (p : Plan Cut α) :
    (p.mapValue f).result = p.result.map f := by
  induction p with
  | done _ => rfl
  | issue e r ih => exact ih ()

def Receipt.bind (r : Receipt Cut α) (k : α → Receipt Cut β) : Receipt Cut β :=
  match r.output with
  | .error e => ⟨r.paid,.error e⟩
  | .ok x => (k x).prepend r.paid

theorem Receipt.bind_prepend (r : Receipt Cut α) (prefixCuts : List Cut) (k : α → Receipt Cut β) :
    (r.prepend prefixCuts).bind k = (r.bind k).prepend prefixCuts := by
  rcases r with ⟨paid,e|x⟩ <;> simp [bind,prepend,List.append_assoc]

theorem Plan.run_bind (deny : Cut → Bool) (p : Plan Cut α) (k : α → Plan Cut β) :
    (p.bind k).run deny = (p.run deny).bind (fun x => (k x).run deny) := by
  induction p with
  | done x => cases x <;> simp [bind,run,Receipt.bind,Receipt.prepend]
  | issue e r ih =>
    cases h : deny e with
    | true => simp [run,bind,h,Receipt.bind]
    | false => simp [run,bind,h,ih,Receipt.bind_prepend]

theorem Plan.run_result (p : Plan Cut α) (deny : Cut → Bool) :
    (∃ paid e, p.run deny = ⟨paid,.error (.denied e)⟩ ∧
      FirstDenial deny p.reference paid e) ∨
    (p.run deny = ⟨p.reference,match p.result with
      | some x => .ok x
      | none => .error .invalidDomain⟩ ∧ ∀ e ∈ p.reference, deny e = false) := by
  induction p with
  | done x => cases x <;> right <;> simp [run,result,reference]
  | issue e r ih =>
    cases h : deny e with
    | true =>
      have eq : (Plan.issue e r).run deny = ⟨[],.error (.denied e)⟩ := by simp [run,h]
      exact .inl ⟨[],e,eq,(first_denial _ _ _ _).mp eq⟩
    | false =>
      rcases ih () with ⟨paid,cut,stopped,_⟩|⟨ok,all⟩
      · have eq : (Plan.issue e r).run deny = ⟨e :: paid,.error (.denied cut)⟩ := by
          simp [run,h,stopped,Receipt.prepend]
        exact .inl ⟨_,_,eq,(first_denial _ _ _ _).mp eq⟩
      · right
        simp [run,h,ok,reference,result,Receipt.prepend]
        exact all

end RegexRel.SourceMatch.Trust.LiveBuild
