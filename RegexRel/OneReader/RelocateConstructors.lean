import RegexRel.OneReader.RelocateSelect
import RegexRel.OneReader.RelocateLibrary

/-! The group service calls two first-party constructors by value. Pair
opaque arguments with pushed values. This also handles arguments that
contain references into the caller. The old store needs no such roots. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedStack
open ClosedRegistry.ParseFit (push_node finish_push)
open ParserGroup (fixed fresh inert)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private def left : Val := .dynRef "left" 0 []
private def right : Val := .dynRef "right" 0 []
private def args2 : Store := (fresh.set 1 left).set 2 right

private def pairArgs (x y : Val) : Map where
  cell i j p := isLocal i = true ∧ i = j ∧ p = []
  tok n v := v = if n = "left" then x else y

private theorem pairArgs_fit (x y : Val) : (pairArgs x y).Fit where
  one a b := ⟨a.2.1.symm.trans b.2.1, a.2.2.trans b.2.2.symm⟩
  inj a b := a.2.1.trans b.2.1.symm

private theorem pairArgs_entry {k : Nat} (room : 200 < k) (x y : Val) (s : Store) :
    Rel (pairArgs (push k x) (push k y)) args2 (enter k [x,y] s) := by
  rintro i j p ⟨local_,rfl,rfl⟩
  simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at local_
  have below : i < k := by omega
  refine ⟨_,rfl,?_⟩
  rw [enter,ite_eq_left below]
  match i with
  | 0 => exact .released
  | 1 => exact .token _ _ _ rfl
  | 2 => exact .token _ _ _ rfl
  | i+3 => simp [args2,Store.set,fresh,push,changeRoots]; exact .released

private theorem pairArgs_return {x y V : Val} {tag : String}
    (h : Same (pairArgs x y) (.node tag [left,right]) V) : V = .node tag [x,y] := by
  have get : ∀ n v, Same (pairArgs x y) (.dynRef n 0 []) v →
      v = if n = "left" then x else y := by
    intro n v h
    cases h with
    | token _ _ _ seen => exact seen
    | dyn _ _ no _ => exact (no (if n = "left" then x else y) rfl).elim
  cases h with
  | node _ args =>
    cases args with
    | cons a rest =>
      cases rest with
      | cons b tail =>
        cases tail
        rw [get _ _ a,get _ _ b]
        rfl

private theorem constructor_moves {k : Nat} {g : List Code} {tag : String}
    (checked : low g = true)
    (ran : ∀ tags, runCalls { inert with tagNumber := tags } g 1 0 args2 =
      some (args2.set 0 (.node tag [left,right]),[]))
    (room : 200 < k) (W : World) (x y : Val) (s : Store) {fuel : Nat} (le : 1 ≤ fuel) :
    (run W g fuel 0 (enter k [x,y] s)).bind (finish k) = some (.node tag [x,y],s) := by
  let ρ := pairArgs (push k x) (push k y)
  have ops : Ops ρ { inert with tagNumber := W.tagNumber } W :=
    ⟨fun _ => rfl,fun _ _ h => by cases h⟩
  have stay : ∀ i, isLocal i = true → ρ i i [] := fun i loc => ⟨loc,rfl,rfl⟩
  obtain ⟨T,done,rel,kept⟩ := run_moves (pairArgs_fit _ _) ops (low_fixed stay checked)
    (pairArgs_entry room x y s) (ran _) (fun r hr => by cases hr)
  obtain ⟨V,read,same⟩ := rel 0 0 [] (stay 0 rfl)
  have result := pairArgs_return (tag := tag) same
  have atZero : T 0 = V := Option.some.inj read
  rw [← Nat.add_sub_of_le le,run_more done,Option.bind_some]
  apply finish_push
  · intro j hj
    apply (kept j).1
    rintro i p ⟨loc,rfl,_⟩
    simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at loc
    omega
  · rw [atZero,result,push_node]
    rfl

def constructorGate (pin img : Array String) : Bool :=
  codeGate pin img "Span::new" fixed.span 2 && codeGate pin img "Expr::new" fixed.expr 2

theorem span_eval_on {live : Bool} {m : Setup} {parent : String} (ordinary : Ordinary parent)
    (image : constructorGate m.pin m.img = true) (fuel : 1 ≤ m.fuel) (d : Nat)
    (x y : Val) (s : Store) :
    ((engine live m).eval (d+1) (.direct parent)).call "Span::new" [x,y] s =
      some (.node "Span" [x,y],s) := by
  obtain ⟨k,room,call⟩ := eval_plain_on live m ordinary (by decide : plainCall "Span::new" = true)
    (Bool.and_eq_true_iff.mp image).1
  rw [call d [x,y] s rfl]
  exact constructor_moves (by decide) (fun _ => rfl) room _ _ _ _ fuel

theorem span_eval {m : Setup} {parent : String} (ordinary : Ordinary parent)
    (image : constructorGate m.pin m.img = true) (fuel : 1 ≤ m.fuel) (d : Nat)
    (x y : Val) (s : Store) :
    (m.machine.eval (d+1) (.direct parent)).call "Span::new" [x,y] s =
      some (.node "Span" [x,y],s) :=
  span_eval_on (live := false) ordinary image fuel d x y s

theorem expr_eval_on {live : Bool} {m : Setup} {parent : String} (ordinary : Ordinary parent)
    (image : constructorGate m.pin m.img = true) (fuel : 1 ≤ m.fuel) (d : Nat)
    (x y : Val) (s : Store) :
    ((engine live m).eval (d+1) (.direct parent)).call "Expr::new" [x,y] s =
      some (.node "Expr" [x,y],s) := by
  obtain ⟨k,room,call⟩ := eval_plain_on live m ordinary (by decide : plainCall "Expr::new" = true)
    (Bool.and_eq_true_iff.mp image).2
  rw [call d [x,y] s rfl]
  exact constructor_moves (by decide) (fun _ => rfl) room _ _ _ _ fuel

theorem expr_eval {m : Setup} {parent : String} (ordinary : Ordinary parent)
    (image : constructorGate m.pin m.img = true) (fuel : 1 ≤ m.fuel) (d : Nat)
    (x y : Val) (s : Store) :
    (m.machine.eval (d+1) (.direct parent)).call "Expr::new" [x,y] s =
      some (.node "Expr" [x,y],s) :=
  expr_eval_on (live := false) ordinary image fuel d x y s

/-- The selected Span constructor body is independent of the caller place. -/
theorem span_frame {k fuel : Nat} (room : 200 < k) (funded : 1 ≤ fuel)
    (W : World) (x y : Val) (s : Store) :
    (run W fixed.span fuel 0 (enter k [x,y] s)).bind (finish k) = some (.node "Span" [x,y],s) :=
  constructor_moves (by decide) (fun _ => rfl) room W x y s funded

end RegexRel.OneReader.Relocate
