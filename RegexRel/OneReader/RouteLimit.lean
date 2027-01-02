import RegexRel.OneReader.RouteRelations

/-! The outer call inventory has seven names on each route. Any one
returning execution visits a smaller subset. Prefix failures, refusals
before building, refusals after building, and worker calls have different
subsets. An occurrence in the original trace still has its own arguments,
caller and returned store even when a second occurrence has the same name. -/
namespace RegexRel.OneReader.ClosedRegistry.RouteLanguage
open ValueMemory (CallRecord runCalls)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

inductive Branch where
  | diagnostic | unsupported | sizeRefusal | budgetRefusal | worker
  deriving DecidableEq, Repr

def classify (xs : List String) : Branch :=
  if xs.contains "unsupported_report" then .unsupported
  else if xs.contains "build_refusal_report" then
    if xs.contains "Nfa::from_expr" then .budgetRefusal else .sizeRefusal
  else if xs.contains "Nfa::from_expr" then .worker
  else .diagnostic

def needed (tail : List String) : Branch → List String
  | .diagnostic => ["parse"]
  | .unsupported => ["parse","unsupported_report"]
  | .sizeRefusal => ["parse","build_refusal_report"]
  | .budgetRefusal => ["parse","Nfa::from_expr","build_refusal_report"]
  | .worker => ["parse","Nfa::from_expr"] ++ tail

def bound : Branch → Nat
  | .diagnostic => 1
  | .unsupported | .sizeRefusal => 2
  | .budgetRefusal => 3
  | .worker => 5

def valid (binary : Bool) (tail xs : List String) : Bool :=
  let b := classify xs
  let demand := needed tail b
  xs.all demand.contains && decide demand.Nodup && decide (demand.length = bound b) &&
    decide (xs.length ≤ if binary then 7 else 5) &&
    (demand.all (common ++ tail).contains) &&
    (xs.isEmpty || demand.all xs.contains) &&
    (b != .worker || decide (xs = successes binary tail))

theorem valid_match : (windows false matchTail).all (valid false matchTail) = true := by decide
theorem valid_empty : (windows false emptyTail).all (valid false emptyTail) = true := by decide
theorem valid_binary : (windows true binaryTail).all (valid true binaryTail) = true := by decide

theorem valid_bounds {binary tail xs} (ok : valid binary tail xs = true) :
    let b := classify xs
    let demand := needed tail b
    xs ⊆ demand ∧ demand.Nodup ∧ demand.length = bound b ∧
      xs.length ≤ (if binary then 7 else 5) ∧ demand ⊆ common ++ tail ∧
      (xs ≠ [] → demand ⊆ xs) ∧ (b = .worker → xs = successes binary tail) := by
  intro b demand
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.isEmpty_iff,
    bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨inside,unique⟩,count⟩,length⟩,sub⟩,cover⟩,worker⟩ := ok
  refine ⟨fun n mem => List.contains_iff_mem.mp (List.all_eq_true.mp inside n mem),
    unique,count,length,fun n mem => List.contains_iff_mem.mp (List.all_eq_true.mp sub n mem),
    fun h n mem => List.contains_iff_mem.mp (List.all_eq_true.mp (cover.resolve_left h) n mem),
    fun h => worker.resolve_left (not_not.mpr h)⟩

theorem exact_on_branch {binary : Bool} {tail : List String} {cs : List CallRecord}
    (ok : valid binary tail (names (common ++ tail) cs) = true) (test : CallRecord → Prop) :
    (∀ r ∈ cs, r.name ∈ common ++ tail → test r) ↔
    (∀ r ∈ cs, r.name ∈ needed tail (classify (names (common ++ tail) cs)) → test r) := by
  obtain ⟨inside,_,_,_,sub,_⟩ := valid_bounds ok
  constructor
  · exact fun h r m n => h r m (sub n)
  · intro h r m n
    exact h r m (inside (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,m,rfl⟩,
      List.contains_iff_mem.mpr n⟩))

theorem match_limit {w fuel s out cs}
    (run : runCalls w MatchRoute.coreCode fuel 0 s = some (out,cs)) :
    valid false matchTail (names (common ++ matchTail) cs) = true :=
  List.all_eq_true.mp valid_match _ (match_order run)

theorem empty_limit {w fuel s out cs}
    (run : runCalls w RelationValidatorCaller.emptyCode fuel 0 s = some (out,cs)) :
    valid false emptyTail (names (common ++ emptyTail) cs) = true :=
  List.all_eq_true.mp valid_empty _ (empty_order run)

theorem binary_limit {w fuel s out cs}
    (run : runCalls w RelationValidatorCaller.binaryCode fuel 0 s = some (out,cs)) :
    valid true binaryTail (names (common ++ binaryTail) cs) = true :=
  List.all_eq_true.mp valid_binary _ (binary_order run)

end RegexRel.OneReader.ClosedRegistry.RouteLanguage
