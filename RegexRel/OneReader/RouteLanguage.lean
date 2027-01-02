import RegexRel.OneReader.ClosedCliBlocks
import RegexRel.OneReader.ValueCallSites

/-! Check a finite language of call sequences against the actual
terminators of an interpreter body. Even when fuel is arbitrarily large,
the check bounds the depth of every returning path. -/
namespace RegexRel.OneReader.ClosedRegistry.RouteLanguage
open ClosedCli (targets endCalls next_target)
open ValueMemory (CallRecord recordedNext recordedNext_erased runCalls)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def names (keep : List String) (cs : List CallRecord) : List String :=
  (cs.map CallRecord.name).filter keep.contains

def walk (g : List Code) (keep : List String) (allowed : List (List String)) :
    Nat → Nat → List String → Bool
  | 0, _, _ => false
  | n+1, pc, seen =>
    match g[pc]? with
    | none => false
    | some b =>
      if b.last = .ret then allowed.contains seen
      else (targets b.last).all fun q =>
        walk g keep allowed n q (seen ++ (endCalls b.last).filter keep.contains)

private theorem step_names {w pc s last u cs}
    (h : recordedNext w pc s last = some (u,cs)) :
    cs.map CallRecord.name = endCalls last := by
  cases last with
  | call _ _ _ _ | drop _ _ =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨_,_⟩,_,_,_,eq⟩ := h
    cases Option.some.inj eq
    rfl
  | _ =>
    simp only [recordedNext,Option.map_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    cases h
    rfl

theorem sound {g keep allowed depth pc seen w fuel s out cs}
    (pass : walk g keep allowed depth pc seen = true)
    (actual : runCalls w g fuel pc s = some (out,cs)) :
    seen ++ names keep cs ∈ allowed := by
  induction depth generalizing pc seen fuel s cs with
  | zero => contradiction
  | succ depth ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [runCalls,Bind.bind] at actual
      obtain ⟨c,found,actual⟩ := Option.bind_eq_some_iff.mp actual
      obtain ⟨mid,_,actual⟩ := Option.bind_eq_some_iff.mp actual
      rw [walk,found] at pass
      by_cases ret : c.last = .ret
      · simp only [ret,ite_true] at pass actual
        have empty := (Prod.mk.inj (Option.some.inj actual)).2.symm
        simpa [empty,names] using List.contains_iff_mem.mp pass
      · simp only [ret,ite_false] at pass actual
        obtain ⟨⟨⟨q,t⟩,here⟩,step,actual⟩ := Option.bind_eq_some_iff.mp actual
        obtain ⟨⟨result,tail⟩,later,eq⟩ := Option.bind_eq_some_iff.mp actual
        cases Option.some.inj eq
        have erased := recordedNext_erased w pc mid c.last
        rw [step] at erased
        have go : c.last.next w mid = some (q,t) := erased.symm
        have valid := ih (List.all_eq_true.mp pass q (next_target go)) later
        simpa only [names,List.map_append,List.filter_append,step_names step,List.append_assoc] using valid

end RegexRel.OneReader.ClosedRegistry.RouteLanguage
