import RegexRel.OneReader.SizeCountVector

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def rawSum (cap depth own : Nat) (parts : List Expr) : Except Refusal Nat :=
  if parts.isEmpty then .ok own else sumStates cap (depth+1) own parts

theorem rawSum_finish (cap depth own : Nat) (parts : List Expr) :
    (rawSum cap depth own parts >>= finish cap) = sumStates cap (depth+1) own parts := by
  cases parts with
  | nil => simp [rawSum, sumStates, Except.bind, bind]
  | cons h t =>
    simp only [rawSum,List.isEmpty_cons, Bool.false_eq_true,ite_false]
    cases hr : sumStates cap (depth+1) own (h::t) with
    | error r => rfl
    | ok n =>
      have fit := ((sum_states_ok cap (depth+1) own (h::t) n).mp hr).2.2
      simp [Except.bind, bind, finish, fit]

def CountChildren (s : Store) (root cap depth recFuel : Nat) (path : List Nat) (parts : List Expr) : Prop :=
  ∀ t i e, t root = s root → parts[i]? = some e →
    invoke (world recFuel) countCode 49 [.ref root ((path++[0,0])++[i]),.nat cap,.nat (depth+1)] t =
      some (outcome (countStates cap (depth+1) e),t)

theorem sum_call_raw (s : Store) (root cap depth recFuel own : Nat) (path : List Nat)
    (parts : List Expr) (outside : 100 ≤ root) (capFit : cap < word) (depthFit : depth+1 < word)
    (read : sub (s root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)))
    (children : ∀ t i e, sub (t root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) →
      parts[i]? = some e →
      invoke (world recFuel) countCode 49 [.ref root ((path++[0,0])++[i]),.nat cap,.nat (depth+1)] t =
        some (outcome (countStates cap (depth+1) e),t)) :
    VectorCall s root (recFuel+2) cap depth own path (rawSum cap depth own parts) := by
  intro t held
  have rd : sub (t root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) := by simpa [held] using read
  have dispatch :
    (world (recFuel+2)).call "sum_states" [.nat own,.ref root (path++[0,0]),.nat cap,.nat depth] t =
      invoke (world (recFuel+1)) sumCode (19*(parts.length+1)) [.nat own,.ref root (path++[0,0]),.nat cap,.nat depth] t := by
    simp [world,lib,readRef,rd,encodeList_length]
  rw [dispatch]
  cases parts with
  | nil =>
    have rr := sum_at_exact t root (path++[0,0]) [] own cap depth (actualDispatch recFuel)
      (fun _ => .error .stateLimit) outside (by simpa [encodeList] using rd) capFit depthFit
      (by intro u i v _ sel; simp at sel)
    simpa [actual_world,sliceSpec,rawSum] using rr
  | cons h rest =>
    simpa [rawSum] using sum_at_model t root (path++[0,0]) (h::rest) own cap depth recFuel outside rd
      (by simp) capFit depthFit children

theorem count_alt_model (s : Store) (root cap depth recFuel : Nat) (path : List Nat)
    (parts : List Expr) (span : RustAstAdapter.Span)
    (outside : 100 ≤ root) (capFit : cap < word) (timely : depth ≤ 388)
    (read : sub (s root) path = some (encode root path (.alt parts span)))
    (children : ∀ t i e, sub (t root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) →
      parts[i]? = some e →
      invoke (world recFuel) countCode 49 [.ref root ((path++[0,0])++[i]),.nat cap,.nat (depth+1)] t =
        some (outcome (countStates cap (depth+1) e),t)) :
    invoke (world (recFuel+2)) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (countStates cap depth (.alt parts span)),s) := by
  have depthFit : depth+1 < word := by unfold word; omega
  have rd : sub (s root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) := by
    simp [sub_append,read,encode,sub]
  have called := sum_call_raw s root cap depth recFuel 2 path parts outside capFit depthFit rd children
  rw [count_alt_exact s root cap depth _ path _ _ outside timely (by simpa [encode] using read) called,
    rawSum_finish]
  have h : depth ≤ maxAstDepth := by simpa [maxAstDepth] using timely
  simp [countStates,h]

theorem count_concat_model (s : Store) (root cap depth recFuel : Nat) (path : List Nat)
    (parts : List Expr) (span : RustAstAdapter.Span)
    (outside : 100 ≤ root) (capFit : cap < word) (timely : depth ≤ 388)
    (read : sub (s root) path = some (encode root path (.concat parts span)))
    (children : ∀ t i e, sub (t root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) →
      parts[i]? = some e →
      invoke (world recFuel) countCode 49 [.ref root ((path++[0,0])++[i]),.nat cap,.nat (depth+1)] t =
        some (outcome (countStates cap (depth+1) e),t)) :
    invoke (world (recFuel+2)) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (countStates cap depth (.concat parts span)),s) := by
  have depthFit : depth+1 < word := by unfold word; omega
  have rd : sub (s root) (path++[0,0]) = some (.node "slice" (encodeList root (path++[0,0]) 0 parts)) := by
    simp [sub_append,read,encode,sub]
  have h : depth ≤ maxAstDepth := by simpa [maxAstDepth] using timely
  cases parts with
  | nil =>
    have called := sum_call_raw s root cap depth recFuel 2 path [] outside capFit depthFit rd children
    have eq : VectorCall s root (recFuel+2) cap depth 2 path (.ok 2) := by simpa [rawSum] using called
    rw [count_concat_empty_exact s root cap depth _ path outside timely (by simpa [encode,encodeList] using read) eq]
    simp [countStates,h]
  | cons x xs =>
    have called := sum_call_raw s root cap depth recFuel 0 path (x::xs) outside capFit depthFit rd children
    rw [count_concat_nonempty_exact s root cap depth _ path _ _ _ outside timely (by simpa [encode,encodeList] using read) called,
      rawSum_finish]
    simp [countStates,h]

end RegexRel.OneReader.SizeRec
