module

public import RegexRel.SourceMatch.Trust.BranchCallKeys
public import RegexRel.SourceMatch.Trust.LedgerGrammar

/-! A caller can use the same register as a child. Name each release
by its actual call. The two resume edges of the class loop retire the
old accumulator and install a new one before the next iteration. Only
those edges advance the replacement counter. Terminal identities use
the routine and scalar cursor alone. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ReleaseOrigins

open BranchCallKeys (Key terminal)
open FrameOwnership (key)

inductive Origin where
  | outer
  | returned (call : Key)
  | replaced (call : Key) (generation : Nat)
  deriving DecidableEq, Repr

abbrev Drop := Nat × Nat
abbrev Mark := Origin × Drop

def Origin.root : Origin → Bool
  | .outer => true
  | _ => false

def Mark.slot (r : Mark) : Origin × Nat := (r.1,r.2.2)

def mark (who : Origin) (ds : List Drop) : List Mark :=
  ds.map (who,·)

def tagged : Nat → List ParserFrames.Event → List Mark
  | _,[] => []
  | n,e::es =>
    if terminal e then mark (.returned (key e)) e.drops ++ tagged n es
    else mark (.replaced (key e) n) e.drops ++ tagged (n+1) es

def all (frame : RecursiveFrames.Receipt) : List Mark :=
  tagged 0 frame.nested ++ mark .outer frame.outer.drops


def possible (n : Nat) (es : List ParserFrames.Event) : Origin → Prop
  | .outer => False
  | .returned k => k ∈ keys es
  | .replaced _ j => n ≤ j

theorem mark_origin {ds : List Drop} {o : Origin} {m : Mark} (h : m ∈ mark o ds) : m.1 = o := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp h
  exact congrArg Prod.fst eq.symm

theorem origins (n : Nat) (es : List ParserFrames.Event) (m : Mark) (h : m ∈ tagged n es) :
    possible n es m.1 := by
  induction es generalizing n with
  | nil => contradiction
  | cons e es ih =>
    rw [tagged] at h
    cases flag : terminal e
    · simp only [flag,Bool.false_eq_true,ite_false,List.mem_append] at h
      rcases h with here|there
      · rw [mark_origin here]
        exact Nat.le_refl n
      have later := ih (n+1) there
      cases who : m.1 <;> rw [who] at later <;>
        simp only [possible,keys,List.filter_cons,flag,Bool.false_eq_true,ite_false] at later ⊢
      · exact later
      · exact Nat.le_of_succ_le later
    · simp only [flag,ite_true,List.mem_append] at h
      rcases h with here|there
      · rw [mark_origin here]
        simp [possible,keys,flag]
      have later := ih n there
      cases who : m.1 <;> rw [who] at later <;>
        simp only [possible,keys,List.filter_cons,flag,ite_true,List.map_cons] at later ⊢
      · exact List.mem_cons_of_mem _ later
      · exact later

theorem mark_distinct (o : Origin) (ds : List Drop) (once : (ds.map Prod.snd).Nodup) :
    ((mark o ds).map Mark.slot).Nodup := by
  have inject : Function.Injective (fun k : Nat => (o,k)) := fun _ _ e => (Prod.mk.inj e).2
  simpa only [List.map_map,Function.comp_def,mark,Mark.slot] using once.map inject

theorem apart (o : Origin) (ds : List Drop) (tail : List Mark)
    (first : (ds.map Prod.snd).Nodup) (next : (tail.map Mark.slot).Nodup)
    (fresh : ∀ m ∈ tail, m.1 ≠ o) : ((mark o ds ++ tail).map Mark.slot).Nodup := by
  rw [List.map_append,List.nodup_append]
  refine ⟨mark_distinct _ _ first,next,?_⟩
  intro a ma b mb same
  obtain ⟨m,mem,rfl⟩ := List.mem_map.mp ma
  obtain ⟨k,inTail,rfl⟩ := List.mem_map.mp mb
  exact fresh k inTail ((congrArg Prod.fst same.symm).trans (mark_origin mem))

theorem nested_once (es : List ParserFrames.Event) (n : Nat) (calls : (keys es).Nodup)
    (valid : ∀ e ∈ es, NestedLedger.Conforms e) :
    ((tagged n es).map Mark.slot).Nodup := by
  induction es generalizing n with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    obtain ⟨_,_,_,single⟩ := valid e List.mem_cons_self
    have later := fun x mem => valid x (List.mem_cons_of_mem _ mem)
    rw [tagged]
    cases flag : terminal e with
    | true =>
      simp only [keys,List.filter_cons,flag,ite_true,List.map_cons,List.nodup_cons] at calls
      apply apart _ _ _ single (ih n calls.2 later)
      intro m mem origin
      have h := origins _ _ _ mem
      rw [origin] at h
      exact calls.1 h
    | false =>
      simp only [keys,List.filter_cons,flag,Bool.false_eq_true,ite_false] at calls
      apply apart _ _ _ single (ih (n+1) calls later)
      intro m mem origin
      have h := origins _ _ _ mem
      rw [origin] at h
      exact Nat.not_succ_le_self n h

theorem once (frame : RecursiveFrames.Receipt) (calls : (keys frame.nested).Nodup)
    (valid : ∀ e ∈ frame.nested, NestedLedger.Conforms e)
    (root : (frame.outer.drops.map Prod.snd).Nodup) :
    ((all frame).map Mark.slot).Nodup := by
  rw [all,List.map_append,List.nodup_append]
  refine ⟨nested_once _ _ calls valid,mark_distinct _ _ root,?_⟩
  intro a ma b mb same
  obtain ⟨m,mem,rfl⟩ := List.mem_map.mp ma
  obtain ⟨k,inTail,rfl⟩ := List.mem_map.mp mb
  have forbidden : m.1 = .outer := (congrArg Prod.fst same).trans (mark_origin inTail)
  have h := origins _ _ _ mem
  rw [forbidden] at h
  exact h

theorem erase (n : Nat) (es : List ParserFrames.Event) :
    (tagged n es).map Prod.snd = es.flatMap ParserFrames.Event.drops := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    rw [tagged]
    split <;> simp [ih,mark,Function.comp_def]

theorem root_filter (frame : RecursiveFrames.Receipt) :
    ((all frame).filter (fun r => r.1.root)).map Prod.snd = frame.outer.drops := by
  have noRoot : (tagged 0 frame.nested).filter (fun m => m.1.root) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m h
    have p := origins _ _ _ h
    cases who : m.1 <;> rw [who] at p <;> first | exact False.elim p | exact Bool.false_ne_true
  rw [all,List.filter_append,noRoot,List.nil_append]
  simp [mark,List.filter_map,Function.comp_def,Origin.root]

theorem complete_order (frame : RecursiveFrames.Receipt) :
    (all frame).map Prod.snd = frame.nested.flatMap ParserFrames.Event.drops ++ frame.outer.drops := by
  rw [all,List.map_append,erase]
  simp [mark,Function.comp_def]

end RegexRel.SourceMatch.Trust.ReleaseOrigins
