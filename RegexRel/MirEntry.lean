module

public import RegexRel.MirLocals

@[expose] public section
namespace RegexRel.MirEntry

open MirBlocks MirTrace MirLocals
open RustNfaMatch (Key Report finish)
open SliceBackend (Table intern snapshot card_view)
open RustPublicParsedMatch (sourceWord)

def boot : State Regs := (0,{})
def initTrace : List Nat := [0,1,2,3,4,5,6,7,8]

def head (w : List Scalar) (cur : Key) (t : Table) (i : Nat) (scratch : Key) : State Regs :=
  (9,{frame w cur t i with cloned := scratch})

def answer (c : Context) (r : Report) (left : Nat) : Raw :=
  let yes := decide (r.stop = .decided true)
  ⟨r.stop, if yes then some c.subject else none, if yes then some "in_language" else none,
    r.position.seen.card,r.transitions,ms c r.polls,r.polls+1,left⟩

def normal (b : Bool) : List Nat :=
  [9,10,13,35,36,37,38] ++ (if b then [39,40,41,42] else [43,44]) ++ [45,46]

theorem call {c : Context} {p n : Nat} {op : Op} {a b : Regs}
    (block : MirBlocks.code p = .call op n) (exec : act c op a = some b) :
    run (machine c) [p] (p,a) = some (n,b) := by
  simp only [run, step, machine, block, exec, Option.map_some, Option.bind_some, ↓reduceIte]

theorem branch {c : Context} {p a b n : Nat} {pred : Test} {r : Regs}
    (block : MirBlocks.code p = .branch pred a b) (dest : (if test c pred r then b else a) = n) :
    run (machine c) [p] (p,r) = some (n,r) := by
  simp only [run, step, machine, block, Option.bind_some, ↓reduceIte]
  exact congrArg (fun q => some (q,r)) dest

theorem begin_run {c : Context} {start}
    (got : SliceReplay.original.initial c.g c.slots = some start) :
    run (machine c) initTrace boot =
      some (head (sourceWord c.subject) start (intern ∅ start) 0 start) := by
  have first : run (machine c) [0,1] boot = some (2,{}) := rfl
  have next : run (machine c) [2] (2,{}) = some (3,{cur := start}) :=
    call (op := .start) rfl (by simp only [act,got,Option.map_some])
  have last : run (machine c) [3,4,5,6,7,8] (3,{cur := start}) =
      some (head (sourceWord c.subject) start (intern ∅ start) 0 start) := rfl
  exact join first (join next last)

theorem final_run {c : Context} {cur b}
    (got : SliceReplay.original.finalTest c.debug c.g cur = some b)
    (t : Table) (i : Nat) (scratch : Key) :
    run (machine c) (normal b) (head [] cur t i scratch) =
      some (halt (answer c (finish (snapshot cur t i) b) 0)) := by
  let a := {frame [] cur t i with cloned := scratch,reads := i+1,elapsed := ms c i}
  have pre : run (machine c) [9,10,13,35,36] (head [] cur t i scratch) = some (37,a) := rfl
  have check : run (machine c) [37] (37,a) = some (38,{a with flag := b}) :=
    call (op := .accept) rfl (by simp only [act,a,frame,got,Option.map_some])
  unfold answer finish snapshot
  rw [card_view]
  cases b
  · change run _ [9,10,13,35,36,37,38,43,44,45,46] _ = _
    exact join pre (join check (ys := [38,43,44,45,46]) rfl)
  · change run _ [9,10,13,35,36,37,38,39,40,41,42,45,46] _ = _
    exact join pre (join check (ys := [38,39,40,41,42,45,46]) rfl)

theorem output (c : Context) (r : Report) (left : Nat) :
    let out := answer c r left
    out.visited = r.position.seen.card ∧ out.generated = r.transitions ∧
    out.analysisMs = ms c r.polls ∧ out.reads = r.polls+1 ∧
    (out.witness = some c.subject ↔ r.stop = .decided true) ∧
    (out.relation = some "in_language" ↔ r.stop = .decided true) := by
  by_cases h : r.stop = .decided true <;> simp [answer,h]

end RegexRel.MirEntry
