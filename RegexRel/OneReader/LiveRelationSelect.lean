import RegexRel.OneReader.ClosedTreeBorrow
import RegexRel.OneReader.LiveRelationJournal

/-! Reserve the relation observer's private cells only after checking the
actual installed body layout. Restrict its journal handoffs to the callee
and caller pairs that execute them. -/
namespace RegexRel.OneReader.LiveRelationSelect
open ValueMemory (Frame)
open ClosedImage
open LiveRelationJournal

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def relationCore (n : String) : Bool :=
  n == "analyze_empty_with_backend" || n == "analyze_binary_with_backend"

def parentAllowed (caller callee : String) : Bool :=
  match kind callee with
  | none => true
  | some .search => decide (kind caller = some .automata)
  | some .stopped => decide (kind caller = some .search)
  | some .automata => decide (kind caller = some .trait)
  | some .trait | some .report | some .validation => relationCore caller

def checkReceiver (n : String) (args : List Val) (s : Store) : Bool :=
  if kind n = some .trait ∨ kind n = some .automata then
    match args with
    | .dynRef "analysis::RelationBackend" r path :: _ =>
      match sub (s r) path with
      | some (.node "AutomataBackend" []) => true
      | _ => false
    | _ => false
  else true

def available (pin img : Array String) (n : String) : Bool :=
  match kind n with
  | none => true
  | some _ =>
    match directBody pin img n with
    | none => false
    | some b => b.locals.all (fun l => decide (l.1 < cursorSlot))

def prepare (pin img : Array String) (caller callee : String)
    (args : List Val) (s : Store) (f : Frame) : Option Frame :=
  if available pin img callee && parentAllowed caller callee && checkReceiver callee args s then
    some (observeFrame callee s f)
  else none

theorem frame_private {pin img name k} (observed : kind name = some k)
    (checked : available pin img name = true) :
    ∃ b, directBody pin img name = some b ∧
      (∀ l ∈ b.locals, l.1 < cursorSlot) ∧ 200 < ClosedStack.width b := by
  simp only [available,observed] at checked
  split at checked
  · contradiction
  · rename_i body found
    exact ⟨body,found,fun l mem => of_decide_eq_true (List.all_eq_true.mp checked l mem),
      ClosedStack.cast_private body⟩

theorem selected_shape {pin img caller callee args s f g}
    (got : prepare pin img caller callee args s f = some g) :
    g.code = f.code ∧ g.fuel = f.fuel ∧ g.pc = f.pc ∧ g.callee = f.callee := by
  unfold prepare at got
  split at got
  · cases Option.some.inj got
    exact observeFrame_shape callee s f
  · contradiction

theorem selected_gate {pin img caller callee args s f g}
    (got : prepare pin img caller callee args s f = some g) :
    available pin img callee = true ∧ parentAllowed caller callee = true ∧
      checkReceiver callee args s = true := by
  unfold prepare at got
  split at got
  · rename_i checked
    simpa [Bool.and_eq_true, and_assoc] using checked
  · contradiction

theorem selected_receiver {pin img caller callee args s f g}
    (got : prepare pin img caller callee args s f = some g)
    (method : kind callee = some .trait ∨ kind callee = some .automata) :
    ∃ root path rest, args = .dynRef "analysis::RelationBackend" root path :: rest ∧
      sub (s root) path = some (.node "AutomataBackend" []) := by
  have checked := (selected_gate got).2.2
  rcases args with _|⟨arg,rest⟩
  · simp [checkReceiver,method] at checked
  cases arg <;> try (simp [checkReceiver,method] at checked; done)
  case dynRef ty root path =>
    by_cases trait : ty = "analysis::RelationBackend"
    · subst ty
      simp only [checkReceiver,method,↓reduceIte] at checked
      change (match sub (s root) path with
        | some (.node "AutomataBackend" []) => true
        | _ => false) = true at checked
      split at checked
      · rename_i found
        exact ⟨root,path,rest,rfl,found⟩
      · contradiction
    · simp [checkReceiver,method,trait] at checked

theorem initialization_parent (k : Kind) (s initial : Store) {width : Nat} (wide : 200 < width) :
    ClosedStack.parent width (startStore k s initial) = ClosedStack.parent width initial := by
  have h190 : cursorSlot < width := Nat.lt_trans (by decide : cursorSlot < 200) wide
  have h191 : clockSlot < width := Nat.lt_trans (by decide : clockSlot < 200) wide
  have h192 : dropSlot < width := Nat.lt_trans (by decide : dropSlot < 200) wide
  have h194 : workerTransfer < width := Nat.lt_trans (by decide : workerTransfer < 200) wide
  have h195 : retirementSlot < width := Nat.lt_trans (by decide : retirementSlot < 200) wide
  cases k <;> simp [startStore,startSearch,ClosedStack.parent_local,h190,h191,h192,h194,h195]

theorem initial_published_parent {name k} (categorized : kind name = some k) (b : ClosedImage.Body)
    (args : List Val) (caller : Store) (code : List Code) (fuel : Nat) :
    ClosedStack.parent (ClosedStack.width b)
      (observeFrame name caller (ClosedStack.makeFrame b code fuel args caller)).initial = caller := by
  simp [observeFrame,categorized,ClosedStack.makeFrame,initialization_parent k caller _
    (ClosedStack.cast_private b),ClosedStack.parent_enter]

end RegexRel.OneReader.LiveRelationSelect
