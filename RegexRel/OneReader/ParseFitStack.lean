import RegexRel.OneReader.ClosedStack
import RegexRel.OneReader.ParseFitLocal
import RegexRel.OneReader.ParseFitCursorCode

/-! Raising a stack frame translates reference roots recursively.
Projection and local updates of nested data commute with that
translation, and stable stack tails recover the whole original caller. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ClosedStack
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem push_up (k : Nat) (v : Val) :
    changeRoots (up k) v = some (push k v) := by
  obtain ⟨u,raised,_⟩ := inverse k v
  simp [push,raised]

theorem push_list (k : Nat) (vs : List Val) :
    changeList (up k) vs = some (vs.map (push k)) := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [changeList,push_up,ih]

theorem push_node (k : Nat) (tag : String) (vs : List Val) :
    push k (.node tag vs) = .node tag (vs.map (push k)) := by
  simp [push,changeRoots,push_list]

theorem push_sub (k : Nat) (v : Val) (p : List Nat) :
    sub (push k v) p = (sub v p).map (push k) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    cases v <;> try rfl
    rename_i tag fields
    simp only [push_node,sub,List.getElem?_map,Option.bind_map,Function.comp_def]
    cases h : fields[i]? with
    | none => rfl
    | some v => exact ih v

theorem finish_stable {k : Nat} {s t : Store} {args : List Val} {v : Val}
    (tail : SameAbove k (enter k args s) t) (ret : pop k (t 0) = some v) :
    finish k t = some (v,s) := by
  have preserve : parent k t = s := by
    rw [←parent_enter k args s]
    funext i
    unfold parent
    rw [tail (i+k) (by omega)]
  simp [finish,ret,preserve]

theorem finish_push {k : Nat} {s t : Store} {args : List Val} {v : Val}
    (tail : SameAbove k (enter k args s) t) (ret : t 0 = push k v) :
    finish k t = some (v,s) := by
  apply finish_stable tail
  rw [ret,pop_push]

theorem finish_after_private {k : Nat} {s t : Store} {args : List Val} {j : Nat} {v z : Val} (local_ : j < k)
    (tail : SameAbove k ((enter k args s).set j z) t) (ret : pop k (t 0) = some v) :
    finish k t = some (v,s) :=
  finish_stable ((SameAbove.set local_ z).trans tail) ret

theorem push_vector (k : Nat) (text : String) : push k (vector text) = vector text := by
  unfold vector
  rw [push_node,List.map_map]
  congr 1

theorem push_parser (k : Nat) (text : String) (config : Val) :
    push k (parserValue text config) = parserValue text (push k config) := by
  simp only [parserValue,push_node,List.map_cons,List.map_nil,push_vector]
  rfl

theorem constructor_finish (k : Nat) (text : String) (config : Val) (s : Store)
    (room : 4 < k) :
    finish k (constructorExit (enter k [.str text,config] s) text (push k config)) =
      some (parserValue text config,s) := by
  apply finish_push
  · exact (SameAbove.set (j := 4) room _).trans
      ((SameAbove.set (j := 3) (by omega) _).trans (SameAbove.set (j := 0) (by omega) _))
  · simp [constructorExit,Store.set,push_parser]

/-- Lift the UTF-8 constructor replay to an ordinary private stack frame. -/
theorem constructor_frame_utf8 (w : World) (k : Nat) (text : String) (config : Val)
    (s : Store) (room : 4 < k) (fits : text.utf8ByteSize < 2^64) (extra : Nat) :
    (run {w with call := cursorCalls w.call} constructorCode (3+extra) 0
      (enter k [.str text,config] s)).bind (finish k) = some (parserValue text config,s) := by
  let initial := enter k [.str text,config] s
  have textArg : initial 1 = .str text := argument (k := k) (i := 0) (args := [.str text,config]) s (by omega) rfl
  have configArg : initial 2 = push k config := argument (k := k) (i := 1) (args := [.str text,config]) s (by omega) rfl
  change (run {w with call := cursorCalls w.call} constructorCode (3+extra) 0 initial).bind (finish k) = _
  rw [constructor_utf8_run w text (push k config) initial textArg configArg fits extra,
    Option.bind_some]
  exact constructor_finish k text config s room

end RegexRel.OneReader.ClosedRegistry.ParseFit
