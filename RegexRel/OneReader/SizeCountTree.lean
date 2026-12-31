import RegexRel.OneReader.SizeCountVectorModel
namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr Span)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem childSlice_read (t : Store) (root : Nat) (path : List Nat) (parts : List Expr)
    (i : Nat) (e : Expr)
    (held : sub (t root) (path++[0,0]) =
      some (.node "slice" (encodeList root (path++[0,0]) 0 parts)))
    (selected : parts[i]? = some e) :
    sub (t root) ((path++[0,0])++[i]) = some (encode root ((path++[0,0])++[i]) e) := by
  rw [sub_append,held]
  simp [sub,encodeList_child parts root (path++[0,0]) 0 i selected]

/-- Parameterizes just the Repeat constructor proof; all other constructors
and general recursion are closed. The hypothesis is a local step, not a
whole AST count or a model value supplied as a direct invocation result. -/
def RepeatLayer : Prop :=
  ∀ (s : Store) (root cap depth recFuel : Nat) (path : List Nat) (body : Expr) (lo : Nat)
    (hi : Option Nat) (span : Span),
    100 ≤ root → cap < word → depth ≤ 388 →
    sub (s root) path = some (encode root path (.repeat body lo hi span)) →
    (∀ t, t root = s root →
      invoke (world (recFuel+1)) countCode 49 [.ref root (path++[1]),.nat cap,.nat (depth+1)] t =
        some (outcome (countStates cap (depth+1) body),t)) →
    invoke (world (recFuel+2)) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (countStates cap depth (.repeat body lo hi span)),s)

theorem count_tree_with_repeat (repeatLayer : RepeatLayer) (e : Expr) (s : Store)
    (root cap depth fuel : Nat) (path : List Nat)
    (outside : 100 ≤ root) (capFit : cap < word)
    (enough : 2 * sizeOf e + 1 ≤ fuel)
    (read : sub (s root) path = some (encode root path e)) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (countStates cap depth e),s) := by
  induction fuel using Nat.strong_induction_on generalizing e s root cap depth path with
  | ind fuel ih =>
    by_cases timely : depth ≤ 388
    · have h : depth ≤ maxAstDepth := by simpa [maxAstDepth] using timely
      cases e with
      | empty sp =>
        rw [countStates.eq_def,if_pos h]
        exact count_leaf_tag s root cap depth fuel path "Empty" outside (by simpa [encode] using read) timely (by decide) (by decide) (by decide)
      | literal ch sp =>
        rw [countStates.eq_def,if_pos h]
        exact count_leaf_tag s root cap depth fuel path "Literal" outside (by simpa [encode] using read) timely (by decide) (by decide) (by decide)
      | charSet set sp =>
        rw [countStates.eq_def,if_pos h]
        exact count_leaf_tag s root cap depth fuel path "CharSet" outside (by simpa [encode] using read) timely (by decide) (by decide) (by decide)
      | anchorStart sp =>
        rw [countStates.eq_def,if_pos h]
        exact count_leaf_tag s root cap depth fuel path "AnchorStart" outside (by simpa [encode] using read) timely (by decide) (by decide) (by decide)
      | anchorEnd sp =>
        rw [countStates.eq_def,if_pos h]
        exact count_leaf_tag s root cap depth fuel path "AnchorEnd" outside (by simpa [encode] using read) timely (by decide) (by decide) (by decide)
      | concat parts sp =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          cases fuel with
          | zero => simp at enough <;> omega
          | succ f =>
            apply count_concat_model s root cap depth f path parts sp outside capFit timely read
            intro t i child held selected
            have mem : child ∈ parts := List.mem_of_getElem? selected
            have smaller := List.sizeOf_lt_of_mem mem
            apply ih f (by omega) child t root cap (depth+1) ((path++[0,0])++[i]) outside capFit
            · simp at enough ⊢ <;> omega
            · exact childSlice_read t root path parts i child held selected
      | alt parts sp =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          cases fuel with
          | zero => simp at enough <;> omega
          | succ f =>
            apply count_alt_model s root cap depth f path parts sp outside capFit timely read
            intro t i child held selected
            have mem : child ∈ parts := List.mem_of_getElem? selected
            have smaller := List.sizeOf_lt_of_mem mem
            apply ih f (by omega) child t root cap (depth+1) ((path++[0,0])++[i]) outside capFit
            · simp at enough ⊢ <;> omega
            · exact childSlice_read t root path parts i child held selected
      | «repeat» body lo hi sp =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          cases fuel with
          | zero => simp at enough <;> omega
          | succ f =>
            apply repeatLayer s root cap depth f path body lo hi sp outside capFit timely read
            intro t same
            apply ih (f+1) (by omega) body t root cap (depth+1) (path++[1]) outside capFit
            · simp at enough ⊢ <;> omega
            · rw [same,sub_append,read]
              simp [encode,sub]
    · have deep : 388 < depth := by omega
      rw [count_excess_depth s root cap depth fuel path deep]
      have nh : ¬depth ≤ maxAstDepth := by simpa [maxAstDepth] using timely
      simp [countStates.eq_def,nh,outcome]

end RegexRel.OneReader.SizeRec
