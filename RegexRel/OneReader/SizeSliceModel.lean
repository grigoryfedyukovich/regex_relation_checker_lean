import RegexRel.OneReader.SizeSliceBound

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

@[simp] theorem encodeList_length (es : List Expr) (root : Nat) (path : List Nat) (start : Nat) :
    (encodeList root path start es).length = es.length := by
  induction es generalizing start with
  | nil => simp [encodeList]
  | cons head tail ih => simp [encodeList,ih]

theorem encodeList_child (es : List Expr) (root : Nat) (path : List Nat) (start i : Nat)
    {e : Expr} (selected : es[i]? = some e) :
    (encodeList root path start es)[i]? = some (encode root (path++[start+i]) e) := by
  induction es generalizing start i with
  | nil => simp at selected
  | cons head tail ih =>
    cases i with
    | zero =>
      simp at selected
      subst e
      simp [encodeList]
    | succ i =>
      simp only [List.getElem?_cons_succ] at selected
      simp only [encodeList,List.getElem?_cons_succ]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1) i selected

theorem sliceSpec_model (parts : List Expr) (values : List Val)
    (cost : SliceCost) (cap depth i total : Nat)
    (sameLength : values.length = parts.length) (room : parts = [] → total ≤ cap)
    (children : ∀ j e, parts[j]? = some e → cost (i+j) = countStates cap (depth+1) e) :
    sliceSpec cost cap i total values = sumStates cap (depth+1) total parts := by
  induction parts generalizing values i total with
  | nil =>
    cases values with
    | nil => simp [sliceSpec,sumStates,finish,room rfl]
    | cons h t => simp at sameLength
  | cons e es ih =>
    cases values with
    | nil => simp at sameLength
    | cons v vs =>
      have child : cost i = countStates cap (depth+1) e := by simpa using children 0 e (by simp)
      have next : ∀ j x, es[j]? = some x → cost (i+1+j) = countStates cap (depth+1) x := by
        intro j x selected
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using children (j+1) x (by simpa using selected)
      have len : vs.length = es.length := by simpa using sameLength
      cases result : countStates cap (depth+1) e with
      | error err => simp [sliceSpec,sumStates,child,result,Except.bind,bind]
      | ok n =>
        by_cases fits : total+n ≤ cap
        · simp [sliceSpec,sumStates,child,result,finish,fits,Except.bind,bind]
          exact ih vs (i+1) (total+n) len (fun _ => fits) next
        · simp [sliceSpec,sumStates,child,result,finish,fits,Except.bind,bind]

def sliceCostOf (parts : List Expr) (cap depth : Nat) : SliceCost :=
  fun i => match parts[i]? with
    | some e => countStates cap (depth+1) e
    | none => .error .stateLimit

/-- Actual interprocedural sum body at any slice owner path, exact fixed fuel
and original frame. The only first-party premise is the recursive count
execution at each selected child, at the actual path. -/
theorem sum_at_model (s : Store) (root : Nat) (path : List Nat) (parts : List Expr)
    (own cap depth recFuel : Nat) (outside : 100 ≤ root)
    (read : sub (s root) path = some (.node "slice" (encodeList root path 0 parts)))
    (room : parts = [] → own ≤ cap) (capFit : cap < word) (depthFit : depth+1 < word)
    (child : ∀ t i e, sub (t root) path = some (.node "slice" (encodeList root path 0 parts)) →
      parts[i]? = some e →
      invoke (world recFuel) countCode 49 [.ref root (path++[i]),.nat cap,.nat (depth+1)] t =
        some (outcome (countStates cap (depth+1) e),t)) :
    invoke (world (recFuel+1)) sumCode (19*(parts.length+1))
      [.nat own,.ref root path,.nat cap,.nat depth] s =
      some (outcome (sumStates cap (depth+1) own parts),s) := by
  let values := encodeList root path 0 parts
  let cost := sliceCostOf parts cap depth
  have calls : SliceCalls (actualDispatch recFuel) cost root path values cap depth := by
    intro t i v held selected
    have inRange : i < parts.length := by
      have h := (List.getElem?_eq_some_iff).mp selected |>.1
      simpa [values] using h
    let e := parts[i]
    have sel : parts[i]? = some e := List.getElem?_eq_getElem inRange
    change invoke (world recFuel) countCode 49 [.ref root (path++[i]),.nat cap,.nat (depth+1)] t = _
    simpa [cost,sliceCostOf,sel] using child t i e held sel
  have exactSum := sum_at_exact s root path values own cap depth (actualDispatch recFuel) cost outside read capFit depthFit calls
  have model : sliceSpec cost cap 0 own values = sumStates cap (depth+1) own parts := by
    apply sliceSpec_model parts values cost cap depth 0 own (by simp [values]) room
    intro j e sel
    simp [cost,sliceCostOf,sel]
  simpa [actual_world,values,model] using exactSum

end RegexRel.OneReader.SizeRec
