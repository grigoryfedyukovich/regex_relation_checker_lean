module

public import RegexRel.MatchOrient

@[expose] public section

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

inductive Push where
  | eps (source : Nat)
  | label (edge : Transition)
  deriving DecidableEq

structure Op where
  dst : Nat
  write : Push
  deriving DecidableEq

def put (s : State) : Push → State
  | .eps p => {s with epsilon := s.epsilon ++ [p]}
  | .label e => {s with transitions := s.transitions ++ [e]}

def weight (s : State) := s.epsilon.length + s.transitions.length

theorem put_cost (s : State) (p : Push) : weight (put s p) = weight s + 1 := by
  cases p <;> simp [put,weight] <;> omega

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def epsPart : Push → Option Nat
  | .eps p => some p
  | _ => none

def labPart : Push → Option Transition
  | .label e => some e
  | _ => none

theorem put_spec (s : State) (p : Push) :
    (put s p).epsilon = s.epsilon ++ (epsPart p).toList ∧
    (put s p).transitions = s.transitions ++ (labPart p).toList := by
  cases p <;> simp [put,epsPart,labPart]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def emitRow (i : Nat) (s : State) : List Op :=
  s.epsilon.map (fun t => ⟨t,.eps i⟩) ++
  s.transitions.map (fun e => ⟨e.target,.label ⟨e.label,i⟩⟩)

theorem row_spec (i : Nat) (s : State) :
    (emitRow i s).length = weight s ∧
    (emitRow i s).map Op.dst = s.epsilon ++ s.transitions.map Transition.target := by
  simp [emitRow,weight,List.map_map,Function.comp_def]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem write_origin (i : Nat) (s : State) (o : Op) :
    o ∈ emitRow i s ↔ (∃ t ∈ s.epsilon, o = ⟨t,.eps i⟩) ∨
      ∃ e ∈ s.transitions, o = ⟨e.target,.label ⟨e.label,i⟩⟩ := by
  simp only [emitRow,List.mem_append,List.mem_map]
  grind

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def stream (g : Nfa) : List Op :=
  (List.finRange g.states.length).flatMap fun i => emitRow i.val g.states[i.val]

theorem stream_spec (g : Nfa) (o : Op) :
    o ∈ stream g ↔ ∃ i : Fin g.states.length, o ∈ emitRow i.val g.states[i.val] := by
  simp [stream]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def Fits (n : Nat) (ops : List Op) := ∀ o ∈ ops, o.dst < n

theorem row_fits (n i : Nat) (s : State) :
    Fits n (emitRow i s) ↔ (∀ t ∈ s.epsilon, t < n) ∧
      (∀ e ∈ s.transitions, e.target < n) := by
  constructor
  · intro h
    exact ⟨fun t ht => h _ ((write_origin ..).mpr (.inl ⟨t,ht,rfl⟩)),
      fun e he => h _ ((write_origin ..).mpr (.inr ⟨e,he,rfl⟩))⟩
  · rintro ⟨p,q⟩ o ho
    rcases (write_origin ..).mp ho with ⟨t,h,rfl⟩ | ⟨e,h,rfl⟩
    · exact p t h
    · exact q e h

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem stream_fits {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    Fits g.states.length (stream g) := by
  intro o ho
  obtain ⟨i,h⟩ := (stream_spec ..).mp ho
  have mem := List.getElem_mem (l := g.states) i.isLt
  exact (row_fits ..).mpr ⟨ok.epsilonTargets _ mem,ok.labeledTargets _ mem⟩ o h

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem enumerate_arena (a : Arena) :
    (List.finRange a.length).map (fun i => a[i.val]) = a := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem stream_length (g : Nfa) : (stream g).length = edgeCount g.states := by
  have k := congrArg (fun a => (List.map weight a).sum) (enumerate_arena g.states)
  simp only [List.map_map,Function.comp_def] at k
  rw [stream,List.length_flatMap]
  simp only [(row_spec ..).1]
  exact k

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def store (a : Arena) (o : Op) := a.modify o.dst (fun s => put s o.write)

theorem store_spec (a : Arena) (o : Op) (i : Nat) :
    (store a o).length = a.length ∧
    (store a o)[i]? = a[i]?.map (fun s => if o.dst = i then put s o.write else s) := by
  exact ⟨List.length_modify _ _ _,List.getElem?_modify _ _ _ _⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem store_cost {a : Arena} {o : Op} (ok : o.dst < a.length) :
    edgeCount (store a o) = edgeCount a + 1 := by
  obtain ⟨d,p⟩ := o
  change d < a.length at ok
  change edgeCount (a.modify d (fun s => put s p)) = _
  induction a generalizing d with
  | nil => simp at ok
  | cons s a ih =>
    cases d with
    | zero =>
      rw [List.modify_zero_cons]
      change weight (put s p) + edgeCount a = weight s + edgeCount a + 1
      rw [put_cost]; omega
    | succ d =>
      rw [List.modify_succ_cons]
      change weight s + edgeCount (a.modify d (fun s => put s p)) = weight s + edgeCount a + 1
      rw [ih d (Nat.lt_of_succ_lt_succ ok),Nat.add_assoc]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def applyOps (a : Arena) (ops : List Op) := ops.foldl store a

theorem apply_size (a : Arena) (ops : List Op) : (applyOps a ops).length = a.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons o os ih => exact (ih (store a o)).trans (store_spec a o 0).1

theorem apply_append (a : Arena) (xs ys : List Op) :
    applyOps a (xs ++ ys) = applyOps (applyOps a xs) ys := List.foldl_append

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem apply_cost {a : Arena} {ops : List Op} (ok : Fits a.length ops) :
    edgeCount (applyOps a ops) = edgeCount a + ops.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons o os ih =>
    have fits : Fits (store a o).length os := by
      rw [(store_spec a o 0).1]
      exact fun x h => ok x (List.mem_cons_of_mem _ h)
    change edgeCount (applyOps (store a o) os) = _
    rw [ih fits,store_cost (ok o (by simp)),List.length_cons]
    omega

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def checked : Arena → List Op → Option Arena
  | a, [] => some a
  | a, o :: ops =>
    if o.dst < a.length then checked (store a o) ops else none

theorem checked_exact (a : Arena) (ops : List Op) (b : Arena) :
    checked a ops = some b ↔ Fits a.length ops ∧ applyOps a ops = b := by
  induction ops generalizing a with
  | nil => simp [checked,Fits,applyOps]
  | cons o os ih =>
    rw [checked]
    split
    next k =>
      rw [ih,(store_spec a o 0).1]
      simp [Fits,k,applyOps]
    next k => simp [Fits,k]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem prefix_safe {a : Arena} {xs ys : List Op} (ok : Fits a.length (xs ++ ys)) :
    edgeCount (applyOps a xs) ≤ edgeCount (applyOps a (xs ++ ys)) ∧
    Fits (applyOps a xs).length ys := by
  have left : Fits a.length xs := fun o h => ok o (List.mem_append_left _ h)
  rw [apply_cost left,apply_cost ok,apply_size,List.length_append]
  exact ⟨by omega, fun o h => ok o (List.mem_append_right _ h)⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def blank : State := ⟨[],[]⟩
def allocate (n : Nat) : Arena := List.replicate n blank

theorem allocated (n : Nat) :
    (allocate n).length = n ∧ edgeCount (allocate n) = 0 ∧
    ∀ i < n, (allocate n)[i]? = some blank := by
  refine ⟨List.length_replicate,?_,?_⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [allocate,List.replicate_succ]
      change 0 + edgeCount (allocate n) = 0
      exact Nat.zero_add _ |>.trans ih
  · intro i h
    simp [allocate,h]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def mirror (g : Nfa) : Nfa :=
  ⟨applyOps (allocate g.states.length) (stream g),g.accept,g.start⟩

def reverseChecked (g : Nfa) : Option Nfa :=
  (checked (allocate g.states.length) (stream g)).map (fun a => ⟨a,g.accept,g.start⟩)

theorem reversed_ok {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    reverseChecked g = some (mirror g) ∧ (mirror g).start = g.accept ∧
    (mirror g).accept = g.start := by
  refine ⟨Option.map_eq_some_iff.mpr ⟨_,(checked_exact ..).mpr ⟨?_,rfl⟩,rfl⟩,rfl,rfl⟩
  rw [(allocated _).1]
  exact stream_fits ok

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem mirror_size (g : Nfa) : (mirror g).states.length = g.states.length :=
  (apply_size ..).trans (allocated _).1

theorem mirror_cost {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    edgeCount (mirror g).states = edgeCount g.states := by
  have fit : Fits (allocate g.states.length).length (stream g) := by
    rw [(allocated _).1]; exact stream_fits ok
  rw [mirror,apply_cost fit,(allocated _).2.1,stream_length,Nat.zero_add]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def localPut (i : Nat) (s : State) (o : Op) := if o.dst = i then put s o.write else s

theorem apply_get (a : Arena) (ops : List Op) (i : Nat) :
    (applyOps a ops)[i]? = a[i]?.map (fun s => ops.foldl (localPut i) s) := by
  induction ops generalizing a with
  | nil => simp [applyOps]
  | cons o ops ih =>
    change (applyOps (store a o) ops)[i]? = _
    rw [ih,(store_spec ..).2,Option.map_map]
    rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def takeE (i : Nat) (o : Op) := if o.dst = i then epsPart o.write else none
def takeL (i : Nat) (o : Op) := if o.dst = i then labPart o.write else none

theorem projection (ops : List Op) (i : Nat) (s : State) :
    ops.foldl (localPut i) s =
      ⟨s.epsilon ++ ops.filterMap (takeE i),s.transitions ++ ops.filterMap (takeL i)⟩ := by
  induction ops generalizing s with
  | nil => simp
  | cons o ops ih =>
    rw [List.foldl_cons,ih]
    obtain ⟨t,p⟩ := o
    cases p <;> by_cases h : t = i <;> simp [localPut,takeE,takeL,put,epsPart,labPart,h]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def exactRow (g : Nfa) (i : Nat) : State :=
  ⟨(stream g).filterMap (takeE i),(stream g).filterMap (takeL i)⟩

theorem mirror_row (g : Nfa) (i : Nat) (hi : i < (mirror g).states.length) :
    (mirror g).states[i] = exactRow g i := by
  have h : i < g.states.length := by rwa [mirror_size] at hi
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi]
  change (applyOps (allocate g.states.length) (stream g))[i]? = _
  rw [apply_get,(allocated _).2.2 i h,Option.map_some,projection]
  rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def copies (t i : Nat) (xs : List Nat) :=
  (xs.filter (fun k => k == t)).map (fun _ => i)

theorem eps_row (t i : Nat) (s : State) :
    (emitRow i s).filterMap (takeE t) = copies t i s.epsilon := by
  obtain ⟨xs,es⟩ := s
  have skip : (es.map (fun e => Op.mk e.target (.label ⟨e.label,i⟩))).filterMap (takeE t) = [] := by
    induction es with
    | nil => rfl
    | cons e es ih => by_cases h : e.target = t <;> simp [takeE,epsPart,h] at ih ⊢
  simp only [emitRow,List.filterMap_append,skip,List.append_nil]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = t <;> simp [takeE,epsPart,copies,h] at ih ⊢ <;> exact ih

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem lab_row (t i : Nat) (s : State) :
    (emitRow i s).filterMap (takeL t) =
      (s.transitions.filter (fun e => e.target == t)).map (fun e => ⟨e.label,i⟩) := by
  obtain ⟨xs,es⟩ := s
  have skip : (xs.map (fun k => Op.mk k (.eps i))).filterMap (takeL t) = [] := by
    induction xs with
    | nil => rfl
    | cons k xs ih => by_cases h : k = t <;> simp [takeL,labPart,h] at ih ⊢
  simp only [emitRow,List.filterMap_append,skip,List.nil_append]
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.target = t <;> simp [takeL,labPart,h] at ih ⊢ <;> exact ih

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem exact_eps (g : Nfa) (t : Nat) :
    (exactRow g t).epsilon = (List.finRange g.states.length).flatMap
      (fun i => copies t i.val g.states[i.val].epsilon) := by
  simp only [exactRow,stream,List.filterMap_flatMap,eps_row]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem exact_lab (g : Nfa) (t : Nat) :
    (exactRow g t).transitions = (reverseState g t).transitions := by
  simp only [exactRow,stream,List.filterMap_flatMap,lab_row,reverseState]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem mem_copies (x i t : Nat) (xs : List Nat) :
    x ∈ copies t i xs ↔ x = i ∧ t ∈ xs := by
  simp [copies]
  grind

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem exact_mem (g : Nfa) (t x : Nat) :
    x ∈ (exactRow g t).epsilon ↔ x ∈ (reverseState g t).epsilon := by
  simp only [exact_eps,List.mem_flatMap,mem_copies,reverseState,List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,rfl,h⟩
    exact ⟨i,hi,ite_eq_left h⟩
  · rintro ⟨i,hi,h⟩
    split at h
    next k => exact ⟨i,hi,(Option.some.inj h).symm,k⟩
    next => contradiction

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem compressed_unique (g : Nfa) (t : Nat) :
    (reverseState g t).epsilon.Nodup := by
  let xs := (List.finRange g.states.length).filter (fun i => decide (t ∈ g.states[i.val].epsilon))
  have e : (reverseState g t).epsilon = xs.map Fin.val := by
    unfold xs reverseState
    simp only
    induction List.finRange g.states.length with
    | nil => rfl
    | cons i is ih =>
      by_cases h : t ∈ g.states[i.val].epsilon <;> simp [h,ih]
  rw [e]
  exact (List.nodup_finRange _).filter _ |>.map Fin.val_injective

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem row_bound (g : Nfa) (t : Nat) : weight (reverseState g t) ≤ weight (exactRow g t) := by
  rw [weight,weight,exact_lab]
  apply Nat.add_le_add_right
  exact List.Nodup.length_le_of_subset (compressed_unique g t) (fun x h => (exact_mem g t x).mpr h)

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem mirror_states (g : Nfa) :
    (mirror g).states = (List.range g.states.length).map (exactRow g) := by
  apply List.ext_getElem
  · simp [mirror_size]
  · intro i hi hj
    rw [mirror_row g i hi,List.getElem_map,List.getElem_range]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem sum_weight {α : Type} {f h : α → State} (xs : List α)
    (k : ∀ i, weight (f i) ≤ weight (h i)) :
    edgeCount (xs.map f) ≤ edgeCount (xs.map h) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (k i) ih

theorem compressed_cost {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    edgeCount (reversedNfa g).states ≤ edgeCount g.states := by
  apply le_trans _ (mirror_cost ok).le
  rw [mirror_states]
  exact sum_weight _ (row_bound g)

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem reversed_eps (g : Nfa) (i x : Nat) (h : x ∈ (reverseState g i).epsilon) :
    x < g.states.length ∧ ∃ k : Fin g.states.length,
      k.val = x ∧ i ∈ g.states[k.val].epsilon := by
  rw [← exact_mem,exact_eps] at h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl,hi⟩ := (mem_copies ..).mp hk
  exact ⟨k.isLt,k,rfl,hi⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem reversed_lab {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    (i : Nat) (e : Transition) (h : e ∈ (reverseState g i).transitions) :
    e.target < g.states.length ∧ labelAdmitted e.label = true := by
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  obtain ⟨old,hit,rfl⟩ := List.mem_map.mp hk
  exact ⟨k.isLt,ok.labels _ (List.getElem_mem k.isLt) old (List.mem_filter.mp hit).1⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem compressed_wf {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    NfaWF rs (reversedNfa g) := by
  refine ⟨⟨?_,?_,(compressed_cost ok).trans ok.edgeSlots,?_,?_,?_⟩,?_,?_⟩
  · rw [reversed_length]; exact ok.stateSlots
  · rw [reversed_length]; exact ok.wordBound
  · intro s h x k
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [reversed_length]; exact (reversed_eps g t x k).1
  · intro s h e k
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [reversed_length]; exact (reversed_lab ok t e k).1
  · intro s h e k
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact (reversed_lab ok t e k).2
  · rw [reversed_length]; exact ok.acceptValid
  · rw [reversed_length]; exact ok.startValid

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem mirror_wf {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    NfaWF rs (mirror g) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [mirror_size]; exact ok.stateSlots
  · rw [mirror_size]; exact ok.wordBound
  · rw [mirror_cost ok]; exact ok.edgeSlots
  · intro s h x k
    rw [mirror_states] at h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [mirror_size]; exact (reversed_eps g t x ((exact_mem ..).mp k)).1
  · intro s h e k
    rw [mirror_states] at h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [exact_lab] at k
    rw [mirror_size]; exact (reversed_lab ok t e k).1
  · intro s h e k
    rw [mirror_states] at h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [exact_lab] at k
    exact (reversed_lab ok t e k).2
  · rw [mirror_size]; exact ok.acceptValid
  · rw [mirror_size]; exact ok.startValid

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustPublicAutomata (checkSides)

theorem side_domain (rs : Resources) (g : Nfa) :
    (∃ sides, checkSides rs g = some sides) ↔ checkNfa rs g = true := by
  rw [RustPublicAutomata.admission_exact,checkNfa_iff]
  exact ⟨And.left,fun h => ⟨h,compressed_wf h⟩⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustPublicAutomata (Sides checkSides)

def sidesOf {rs : Resources} {g : Nfa} (ok : NfaWF rs g) : Sides g :=
  ⟨⟨rs,rs.stateSlots,ok,ok.stateSlots⟩,
    ⟨rs,rs.stateSlots,compressed_wf ok,(compressed_wf ok).stateSlots⟩⟩

theorem check_sides {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    checkSides rs g = some (sidesOf ok) := by
  rw [checkSides,dite_eq_left ((checkNfa_iff ..).mpr ok),
    dite_eq_left ((checkNfa_iff ..).mpr (compressed_wf ok))]
  rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustPublicAutomata (Sides checkSides)

def singleCheck (rs : Resources) (g : Nfa) : Option (Sides g) :=
  if h : checkNfa rs g = true then some (sidesOf ((checkNfa_iff ..).mp h)) else none

theorem single_eq (rs : Resources) (g : Nfa) : singleCheck rs g = checkSides rs g := by
  unfold singleCheck
  split
  next h => exact (check_sides ((checkNfa_iff ..).mp h)).symm
  next h => rw [checkSides,dite_eq_right h]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile

def FitsPlan (rs : Resources) (e : Expr) :=
  SourceAdmissible rs.wordMax e ∧ stateCost rs.wordMax e ≤ rs.stateSlots ∧
    stateCost rs.wordMax e ≤ rs.wordMax ∧ edgeCost rs.wordMax e ≤ rs.edgeSlots

theorem preflight (rs : Resources) (e : Expr) :
    FitsPlan rs e ↔ SourceAdmissible rs.wordMax e ∧ BuildEnvelope rs [] e := by
  simp [FitsPlan,BuildEnvelope,edgeCount]

theorem from_build {rs : Resources} {e : Expr} {g : Nfa}
    (h : fromExpr rs e = some g) : FitsPlan rs e := by
  have k := build_requirements (arena := []) (expr := e)
    (fuel := (plan rs.wordMax e).depth) (resources := rs) h
  exact (preflight ..).mpr ⟨k.1,k.2.2.2⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile

theorem compile_iff (rs : Resources) (e : Expr) :
    (∃ g, fromExpr rs e = some g) ↔ FitsPlan rs e := by
  refine ⟨fun ⟨_,h⟩ => from_build h,fun h => ?_⟩
  obtain ⟨p,b⟩ := (preflight ..).mp h
  obtain ⟨g,k,_⟩ := from_expr_contract rs e p b
  exact ⟨g,k⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile

theorem built {rs : Resources} {e : Expr} {g : Nfa} (h : fromExpr rs e = some g) :
    NfaWF rs g ∧ g.states.length = stateCost rs.wordMax e ∧
    edgeCount g.states = edgeCost rs.wordMax e := by
  obtain ⟨p,b⟩ := (preflight ..).mp (from_build h)
  obtain ⟨w,k,ok,ns,ne,_⟩ := from_expr_contract rs e p b
  obtain rfl := Option.some.inj (k.symm.trans h)
  exact ⟨ok,ns,ne⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile
open RustPublicDirectAstDispatch

def coherent {rs : Resources} {e : Expr} {g : Nfa} (h : fromExpr rs e = some g) :
    RustPublicCoherentBinary.CoherentInput e g :=
  ⟨sidesOf (built h).1,built_graph_coherent rs e g h _⟩

theorem prepare_build {rs : Resources} {e : Expr} {g : Nfa}
    (h : fromExpr rs e = some g) :
    prepare rs e = some ⟨g,coherent h⟩ := by
  let x : {a // fromExpr rs e = some a} := ⟨g,h⟩
  exact Option.bind_eq_some_iff.mpr ⟨x,Option.attach_eq_some _ x,
    Option.map_eq_some_iff.mpr ⟨_,check_sides (built h).1,rfl⟩⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile
open RustPublicDirectAstDispatch (prepare)

def compile (rs : Resources) (e : Expr) :
    Option ((g : Nfa) × RustPublicCoherentBinary.CoherentInput e g) :=
  (fromExpr rs e).attach.map (fun x => ⟨x.val,coherent x.property⟩)

theorem compile_eq (rs : Resources) (e : Expr) : compile rs e = prepare rs e := by
  cases h : fromExpr rs e with
  | none =>
    have k : (fromExpr rs e).attach = none := Option.attach_eq_none_iff.mpr h
    rw [compile,prepare,k]; rfl
  | some g =>
    rw [prepare_build h]
    let x : {a // fromExpr rs e = some a} := ⟨g,h⟩
    exact Option.map_eq_some_iff.mpr ⟨x,Option.attach_eq_some _ x,rfl⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile
open RustPublicDirectAstDispatch

theorem prepare_iff (rs : Resources) (e : Expr) :
    (∃ pair, prepare rs e = some pair) ↔ FitsPlan rs e := by
  rw [prepare_exact,← compile_iff]
  constructor
  · rintro ⟨g,h,_⟩; exact ⟨g,h⟩
  · rintro ⟨g,h⟩; exact ⟨g,h,_,check_sides (built h).1⟩

theorem prepare_none (rs : Resources) (e : Expr) :
    prepare rs e = none ↔ ¬ FitsPlan rs e := by
  rw [← prepare_iff]
  cases prepare rs e <;> simp

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile

theorem double_space {rs : Resources} {e : Expr} (ok : SourceAdmissible rs.wordMax e)
    (slots : stateCost rs.wordMax e ≤ rs.stateSlots) (word : rs.stateSlots ≤ rs.wordMax)
    (edges : 2 * rs.stateSlots ≤ rs.edgeSlots) : FitsPlan rs e :=
  ⟨ok,slots,slots.trans word,(uniform_edge_bound _ _).trans ((Nat.mul_le_mul_left 2 slots).trans edges)⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustNfaCompile

def exactSpace (w : Nat) (e : Expr) : Resources := ⟨stateCost w e,edgeCost w e,w⟩

theorem tight (w : Nat) (e : Expr) (ok : SourceAdmissible w e) (index : stateCost w e ≤ w) :
    FitsPlan (exactSpace w e) e ∧
    ∀ rs : Resources, rs.wordMax = w → FitsPlan rs e →
      (exactSpace w e).stateSlots ≤ rs.stateSlots ∧ (exactSpace w e).edgeSlots ≤ rs.edgeSlots := by
  refine ⟨⟨ok,le_rfl,index,le_rfl⟩,?_⟩
  intro rs eq fit
  subst w
  exact ⟨fit.2.1,fit.2.2.2⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

def RowEq (s t : State) : Prop :=
  (∀ i, i ∈ s.epsilon ↔ i ∈ t.epsilon) ∧ s.transitions = t.transitions

structure Same (g h : Nfa) : Prop where
  size : g.states.length = h.states.length
  start : g.start = h.start
  accept : g.accept = h.accept
  rows : ∀ i (a : i < g.states.length) (b : i < h.states.length), RowEq g.states[i] h.states[i]

theorem same_mirror (g : Nfa) : Same (mirror g) (reversedNfa g) := by
  refine ⟨(mirror_size g).trans (reversed_length g).symm,rfl,rfl,?_⟩
  intro i a b
  rw [mirror_row g i a,RustReverseSearch.reversed_row g ⟨i,b⟩]
  exact ⟨exact_mem g i,exact_lab g i⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem same_equivalence : Equivalence Same := by
  refine ⟨fun g => ⟨rfl,rfl,rfl,fun _ _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩,?_,?_⟩
  · intro g h k
    refine ⟨k.size.symm,k.start.symm,k.accept.symm,fun i a b => ?_⟩
    exact ⟨fun j => ((k.rows i b a).1 j).symm,(k.rows i b a).2.symm⟩
  · intro g h l p q
    refine ⟨p.size.trans q.size,p.start.trans q.start,p.accept.trans q.accept,fun i a b => ?_⟩
    have c : i < h.states.length := p.size ▸ a
    exact ⟨fun j => ((p.rows i a c).1 j).trans ((q.rows i c b).1 j),
      (p.rows i a c).2.trans (q.rows i c b).2⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem read_transfer {g h : Nfa} (k : Same g h) {i : Nat} {s : State}
    (p : readState g.states i = some s) : ∃ t, readState h.states i = some t ∧ RowEq s t := by
  obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp p
  have b : i < h.states.length := k.size ▸ a
  exact ⟨_,List.getElem?_eq_getElem b,k.rows i a b⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustNfaClosure (Epsilon)

theorem epsilon_eq {g h : Nfa} (k : Same g h) (i j : Nat) :
    Epsilon g i j ↔ Epsilon h i j := by
  constructor
  · rintro ⟨s,look,p⟩
    obtain ⟨t,q,e⟩ := read_transfer k look
    exact ⟨t,q,(e.1 j).mp p⟩
  · rintro ⟨t,look,p⟩
    obtain ⟨s,q,e⟩ := read_transfer (same_equivalence.symm k) look
    exact ⟨s,q,(e.1 j).mp p⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustNfaClosure (Reach)

theorem reach_eq {g h : Nfa} (k : Same g h) {xs ys : List Nat}
    (seed : ∀ i, i ∈ xs ↔ i ∈ ys) (j : Nat) : Reach g xs j ↔ Reach h ys j := by
  constructor
  · intro p
    induction p with
    | seed hit => exact .seed ((seed _).mp hit)
    | step _ edge ih => exact .step ih ((epsilon_eq k ..).mp edge)
  · intro p
    induction p with
    | seed hit => exact .seed ((seed _).mpr hit)
    | step _ edge ih => exact .step ih ((epsilon_eq k ..).mpr edge)

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustNfaStep (direct)

theorem direct_eq {g h : Nfa} (k : Same g h) (c : Scalar) (xs : List Nat) (j : Nat) :
    direct g c xs j ↔ direct h c xs j := by
  constructor
  · rintro ⟨i,hi,s,p,e,he,yes,eq⟩
    obtain ⟨t,q,row⟩ := read_transfer k p
    exact ⟨i,hi,t,q,e,row.2 ▸ he,yes,eq⟩
  · rintro ⟨i,hi,t,p,e,he,yes,eq⟩
    obtain ⟨s,q,row⟩ := read_transfer (same_equivalence.symm k) p
    exact ⟨i,hi,s,q,e,row.2 ▸ he,yes,eq⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)
open RustNfaSubset (Canonical canonical_eq_iff_set_eq)
open RustNfaStep (startSubset startSubset_contract)

theorem start_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h) :
    ∃ xs, startSubset g a.capacity = some xs ∧ startSubset h b.capacity = some xs ∧
      Canonical g.states.length xs := by
  obtain ⟨xs,p,x,u⟩ := startSubset_contract a.wellFormed _ a.reserved
  obtain ⟨ys,q,y,v⟩ := startSubset_contract b.wellFormed _ b.reserved
  have eq : xs = ys := by
    rw [← k.size] at y
    apply (canonical_eq_iff_set_eq x y).mpr
    intro j
    rw [u,v]
    exact reach_eq k (by rw [k.start]; exact fun _ => Iff.rfl) j
  exact ⟨xs,p,by rw [eq]; exact q,x⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)
open RustNfaSubset (Canonical canonical_eq_iff_set_eq)
open RustNfaStep (step step_contract)

theorem step_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h)
    (xs : List Nat) (c : Scalar) (ok : Canonical g.states.length xs) :
    ∃ ys, step g a.capacity xs c = some ys ∧ step h b.capacity xs c = some ys ∧
      Canonical g.states.length ys := by
  obtain ⟨p,ys,r,y,f,u⟩ := step_contract a.wellFormed _ a.reserved xs c ok
  obtain ⟨q,zs,s,z,d,v⟩ := step_contract b.wellFormed _ b.reserved xs c (k.size ▸ ok)
  have seeds : ∀ i, i ∈ p ↔ i ∈ q := by
    intro i
    rw [f,d,direct_eq k]
  have eq : ys = zs := by
    rw [← k.size] at z
    apply (canonical_eq_iff_set_eq y z).mpr
    intro j
    rw [u,v,reach_eq k seeds]
  exact ⟨ys,r,by rw [eq]; exact s,y⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustNfaSubset (accepting)

theorem acceptance_eq {g h : Nfa} (k : Same g h) (xs : List Nat) :
    accepting g xs = accepting h xs := by
  unfold accepting
  rw [k.accept]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)
open RustNfaSubset (Canonical)
open RustNfaMatch (loop Position advance)

theorem loop_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h)
    (cap d : Nat) (clock : Nat → Nat) (w : List Scalar) (p : Position)
    (ok : Canonical g.states.length p.subset) :
    loop g a.capacity cap d clock w p = loop h b.capacity cap d clock w p := by
  induction w generalizing p with
  | nil => rw [loop,loop,acceptance_eq k]
  | cons c cs ih =>
    obtain ⟨ys,r,s,y⟩ := step_eq k a b p.subset c ok
    rw [loop,loop,r,s]
    simp only [bind, Option.bind]
    rw [ih (advance p ys) y]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)
open RustNfaMatch (run initial)

theorem run_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h)
    (cap d : Nat) (clock : Nat → Nat) (w : List Scalar) :
    run g a.capacity cap d clock w = run h b.capacity cap d clock w := by
  obtain ⟨xs,r,s,x⟩ := start_eq k a b
  rw [run,run,r,s]
  simp only [bind,Option.bind]
  exact loop_eq k a b cap d clock w (initial xs) x

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)
open RustNfaSubset (Canonical)
open RustNfaStep (matchesFrom)

theorem matches_from_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h)
    (w : List Scalar) (xs : List Nat) (ok : Canonical g.states.length xs) :
    matchesFrom g a.capacity w xs = matchesFrom h b.capacity w xs := by
  induction w generalizing xs with
  | nil => exact acceptance_eq k xs
  | cons c cs ih =>
    obtain ⟨ys,r,s,y⟩ := step_eq k a b xs c ok
    rw [matchesFrom,matchesFrom,r,s]
    simp only [bind,Option.bind,ih ys y]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side)

theorem matches_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h)
    (w : List Scalar) :
    RustNfaStep.«matches» g a.capacity w = RustNfaStep.«matches» h b.capacity w := by
  obtain ⟨xs,r,s,x⟩ := start_eq k a b
  rw [RustNfaStep.«matches»,RustNfaStep.«matches»,r,s]
  simp only [Option.bind]
  exact matches_from_eq k a b w xs x

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side eNfa)

theorem language_eq {g h : Nfa} (k : Same g h) (a : Side g) (b : Side h) :
    (eNfa g a).accepts = (eNfa h b).accepts := by
  ext w
  obtain ⟨x,p,m⟩ := RustNfaStep.matches_correct a.wellFormed _ a.reserved w
  obtain ⟨y,q,n⟩ := RustNfaStep.matches_correct b.wellFormed _ b.reserved w
  rw [matches_eq k a b,q] at p
  cases p
  exact m.symm.trans n

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (Side eNfa)

def original {rs : Resources} {g : Nfa} (ok : NfaWF rs g) : Side g :=
  ⟨rs,rs.stateSlots,ok,ok.stateSlots⟩

theorem mirror_language {rs : Resources} {g : Nfa} (ok : NfaWF rs g) (w : List Scalar) :
    w ∈ (eNfa (mirror g) (original (mirror_wf ok))).accepts ↔
    w.reverse ∈ (eNfa g (original ok)).accepts := by
  rw [language_eq (same_mirror g) _ (original (compressed_wf ok))]
  exact RustReverseSearch.nfa_reversal_exact g (original ok) (original (compressed_wf ok)) w

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustSearchMachine (eNfa)

theorem mirror_twice {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    (eNfa (mirror (mirror g)) (original (mirror_wf (mirror_wf ok)))).accepts =
      (eNfa g (original ok)).accepts := by
  ext w
  rw [mirror_language (mirror_wf ok),mirror_language ok,List.reverse_reverse]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustPublicParsedMatch (sourceWord)

def routedGraph (g : Nfa) : Mode → Nfa
  | .reversed => mirror g
  | _ => g

def nfaScan (rs : Resources) (g : Nfa) (m : Mode) (l : Limits) (s : String) :=
  RustNfaMatch.run (routedGraph g m) rs.stateSlots l.maxStates l.deadline l.clock
    (sourceWord (send m s))

theorem nfa_scan_eq {rs : Resources} {g : Nfa} (ok : NfaWF rs g) (m : Mode)
    (l : Limits) (s : String) :
    nfaScan rs g m l s = scan (pick (sidesOf ok) m) l (send m s) := by
  cases m with
  | auto | forward => rfl
  | reversed =>
    exact run_eq (same_mirror g) (original (mirror_wf ok)) (original (compressed_wf ok))
      l.maxStates l.deadline l.clock (sourceWord (send .reversed s))

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustAstAdapter (Expr)
open RustPublicMembership (Implementation)

def invoke (rs : Resources) (g : Nfa) (e : Expr) (i : Implementation)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) : Option MatchReport.RawResult :=
  match i with
  | .nfa => (nfaScan rs g m l s).map fun r => receive m (nfaRaw (send m s) ms r)
  | .derivative => some (receive m (derivative (orient m e) l (send m s) ms))
  | .antimirov => some (receive m (partials (orient m e) l (send m s) ms))

theorem invoke_eq {rs : Resources} {g : Nfa} {e : Expr}
    (h : RustNfaCompile.fromExpr rs e = some g) (i : Implementation)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) :
    invoke rs g e i m l s ms = dispatch (coherent h) i m l s ms := by
  cases i with
  | nfa => rw [invoke,nfa_scan_eq (built h).1]; rfl
  | derivative | antimirov => rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustAstAdapter (Expr)
open RustPublicMembership (Implementation)

theorem residual_independent (rs rt : Resources) (g f : Nfa) (e : Expr)
    {i : Implementation} (res : i ≠ .nfa)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) :
    invoke rs g e i m l s ms = invoke rt f e i m l s ms := by
  cases i with
  | nfa => contradiction
  | derivative | antimirov => rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustAstAdapter (Expr)
open RustPublicMembership (Implementation)

theorem auto_eq (rs : Resources) (g : Nfa) (e : Expr) (i : Implementation)
    (l : Limits) (s : String) (ms : Nat) :
    invoke rs g e i .auto l s ms = invoke rs g e i .forward l s ms := by
  cases i <;> rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustAstAdapter (Expr)
open RustPublicMembership (Implementation)

theorem worker_ok {rs : Resources} {g : Nfa} {e : Expr}
    (h : RustNfaCompile.fromExpr rs e = some g) (i : Implementation)
    (m : Mode) (l : Limits) (s : String) (ms : Nat) :
    ∃ r, invoke rs g e i m l s ms = some r ∧ Guarantee e.denote l s ms r ∧
      (0 < l.maxStates → r.visited ≤ l.maxStates) := by
  rw [invoke_eq h]
  obtain ⟨r,p,q⟩ := dispatch_contract (coherent h) i m l s ms
  exact ⟨r,p,q,dispatch_cap p⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open RustAstAdapter (Expr)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)

theorem validator_ok {rs : Resources} {g : Nfa} {e : Expr}
    (h : RustNfaCompile.fromExpr rs e = some g) {i : Implementation} {m : Mode}
    {l : Limits} {s : String} {ms : Nat} {r : MatchReport.RawResult} {v : Bool}
    (p : invoke rs g e i m l s ms = some r) (k : MatchReport.claim r.code = some v) :
    RustNfaStep.«matches» g rs.stateSlots (sourceWord s) = some v := by
  rw [invoke_eq h] at p
  exact replay_agrees p k

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open MatchCLI MatchJSON
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)

def inspectRun (rs : Resources) (g : Nfa) (e : Expr) (u : Run) (q : Request) :=
  (invoke rs g e (worker u.backend) u.orientation (limits q u.clock) q.subject u.ms).bind fun r =>
    (validateWith (parameters q g u.t) q.subject r u.t.validationMs
      (fun _ => RustNfaStep.«matches» g rs.stateSlots (sourceWord q.subject)) u.strict).map
        (Observation.mk (metadata u.backend u.orientation))

theorem inspect_eq {rs : Resources} {g : Nfa} {e : Expr}
    (h : RustNfaCompile.fromExpr rs e = some g) (u : Run) (q : Request) :
    inspectRun rs g e u q =
      observe (coherent h) u.backend u.orientation q u.clock u.ms u.t u.strict := by
  rw [inspectRun,invoke_eq h]
  rfl

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open MatchCLI
open RustAstAdapter (Expr)

theorem inspect_total {rs : Resources} {g : Nfa} {e : Expr}
    (h : RustNfaCompile.fromExpr rs e = some g) (u : Run) (q : Request) :
    ∃ r, Guarantee e.denote (limits q u.clock) q.subject u.ms r ∧
      inspectRun rs g e u q = some (observed u.backend u.orientation q g u.t r) := by
  obtain ⟨r,_,k,_,p⟩ := observe_total (coherent h) u.backend u.orientation q u.clock u.ms u.t
  exact ⟨r,k,(inspect_eq h u q).trans (p u.strict)⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open MatchCLI
open RustParserAnchors (eraseAnchors)

def directAnalyze (rs : Resources) (q : Request) (u : Run) : Option Result :=
  match ParserSites.parse q.policy q.pattern with
  | .error fault => some (.inl (rejectedBy q u.t fault.report))
  | .ok z =>
    let e := eraseAnchors z.expr
    (RustNfaCompile.fromExpr rs e).bind fun g => (inspectRun rs g e u q).map Sum.inr

theorem direct_reject {q : Request} {fault} (h : ParserSites.parse q.policy q.pattern = .error fault)
    (rs : Resources) (u : Run) :
    directAnalyze rs q u = some (.inl (rejectedBy q u.t fault.report)) := by
  rw [directAnalyze,h]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open MatchCLI
open RustParserAnchors (eraseAnchors)

theorem direct_none {q : Request} {z} (h : ParserSites.parse q.policy q.pattern = .ok z)
    (rs : Resources) (u : Run) :
    directAnalyze rs q u = none ↔ ¬ FitsPlan rs (eraseAnchors z.expr) := by
  rw [directAnalyze,h,← compile_iff]
  cases k : RustNfaCompile.fromExpr rs (eraseAnchors z.expr) with
  | none => simp [k]
  | some g =>
    obtain ⟨_,_,p⟩ := inspect_total k u q
    simp [k,p]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchOrient
open MatchCLI
open RustParserAnchors (eraseAnchors)

theorem analysis_eq (rs : Resources) (q : Request) (u : Run) :
    directAnalyze rs q u =
      analyze rs u.backend u.orientation q u.clock u.ms u.t u.strict := by
  cases p : ParserSites.parse q.policy q.pattern with
  | error e => rw [direct_reject p,rejection p]
  | ok z =>
    cases h : RustNfaCompile.fromExpr rs (eraseAnchors z.expr) with
    | none =>
      have bad : ¬ FitsPlan rs (eraseAnchors z.expr) := by rw [← compile_iff,h]; simp
      rw [(direct_none p ..).mpr bad]
      simp [analyze,p,(prepare_none ..).mpr bad]
    | some g =>
      obtain ⟨r,_,k⟩ := inspect_total h u q
      have old := (inspect_eq h u q).symm.trans k
      simp [directAnalyze,analyze,p,h,prepare_build h,k,old]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job startup request)
open MatchCLI (Process)

def runDirect (ext : RegexConfig.Error → String) (j : Job) (u : MatchOrient.Run) : Option Process :=
  match startup ext j with
  | .error x => some x
  | .ok (c,bytes) =>
    ((directAnalyze j.rs (request j c) u).bind
      (MatchOrient.render j c u.t u.guardT)).map (MatchConfig.attach bytes)

theorem execution_eq (ext : RegexConfig.Error → String) (j : Job) (u : MatchOrient.Run) :
    runDirect ext j u = MatchOrient.execute ext j u := by
  unfold runDirect MatchOrient.execute
  cases startup ext j <;> simp [analysis_eq,MatchOrient.result]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustParserAnchors (eraseAnchors)
open RustNfaCompile

theorem plan_erased (w : Nat) (e : Expr) : plan w (eraseAnchors e) = plan w e := by
  induction e using Expr.rec
    (motive_2 := fun xs => plans w (xs.map eraseAnchors) = plans w xs) with
  | empty _ | literal _ _ | charSet _ _ => simp only [eraseAnchors]
  | anchorStart _ | anchorEnd _ => simp only [eraseAnchors,plan]
  | concat parts span ih =>
    cases parts with
    | nil => simp only [eraseAnchors,List.map_nil]
    | cons a xs =>
      rw [List.map_cons] at ih
      simp only [eraseAnchors,List.map_cons,plan,List.length_map,ih]
  | alt branches span ih => simp only [eraseAnchors,plan,List.length_map,ih]
  | «repeat» body lo hi span ih => cases hi <;> simp only [eraseAnchors,plan,ih]
  | nil => rfl
  | cons a xs ha hx => simp only [List.map_cons,plans,ha,hx]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustParserAnchors (eraseAnchors)
open RustNfaCompile

theorem fit_erased (rs : Resources) (e : Expr) :
    FitsPlan rs (eraseAnchors e) ↔ FitsPlan rs e := by
  simp only [FitsPlan,SourceAdmissible,stateCost,edgeCost,plan_erased]

theorem erased_compiles (rs : Resources) (e : Expr) :
    (∃ g, fromExpr rs (eraseAnchors e) = some g) ↔ FitsPlan rs e :=
  (compile_iff ..).trans (fit_erased ..)

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request request_limits)
open RustParserRecursive (Parsed)
open RustNfaCompile

theorem parsed_profile {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) :
    SourceAdmissible j.rs.wordMax z.expr ∧
    z.expr.denote = RegexSourceLanguage.PatternLanguage (request j c).policy j.pattern.toList := by
  have limits := request_limits j c size
  exact (ParserSites.sound _ _ _ (lt_of_lt_of_le limits.1 limits.2.1)
    limits.2.2.2.2.2 parsed).2.2

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustAstAdapter (Expr)
open RustNfaCompile

def Room (rs : Resources) (e : Expr) :=
  stateCost rs.wordMax e ≤ rs.stateSlots ∧ stateCost rs.wordMax e ≤ rs.wordMax ∧
    edgeCost rs.wordMax e ≤ rs.edgeSlots

theorem parsed_fit {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) :
    FitsPlan j.rs z.expr ↔ Room j.rs z.expr :=
  ⟨fun h => h.2,fun h => ⟨(parsed_profile size parsed).1,h⟩⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustNfaCompile
open MatchOrient

theorem shortage {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) (u : Run) :
    result j c u = none ↔
      j.rs.stateSlots < stateCost j.rs.wordMax z.expr ∨
      j.rs.wordMax < stateCost j.rs.wordMax z.expr ∨
      j.rs.edgeSlots < edgeCost j.rs.wordMax z.expr := by
  rw [no_observation parsed u,prepare_none,fit_erased,parsed_fit size parsed,Room]
  omega

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustNfaCompile

theorem state_only {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (word : j.rs.stateSlots ≤ j.rs.wordMax) (edges : 2 * j.rs.stateSlots ≤ j.rs.edgeSlots) :
    (∃ g, fromExpr j.rs (eraseAnchors z.expr) = some g) ↔
      stateCost j.rs.wordMax z.expr ≤ j.rs.stateSlots := by
  rw [erased_compiles]
  exact ⟨fun h => h.2.1,fun slots => double_space (parsed_profile size parsed).1 slots word edges⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open RustAstAdapter (Expr)
open RustParserAnchors (eraseAnchors)
open RustNfaCompile

def Dimensions (w : Nat) (e : Expr) (g : Nfa) :=
  g.states.length = stateCost w e ∧ edgeCount g.states = edgeCost w e

theorem exact_pair {rs : Resources} {e : Expr} {g : Nfa}
    (h : fromExpr rs (eraseAnchors e) = some g) :
    Dimensions rs.wordMax e g ∧ Dimensions rs.wordMax e (mirror g) := by
  obtain ⟨ok,s,t⟩ := built h
  simp only [stateCost,edgeCost,plan_erased] at s t
  exact ⟨⟨s,t⟩,⟨(mirror_size g).trans s,(mirror_cost ok).trans t⟩⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

theorem writes_safe {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    {xs ys : List Op} (h : stream g = xs ++ ys) :
    let a := allocate g.states.length
    let b := applyOps a xs
    checked a xs = some b ∧ b.length ≤ rs.stateSlots ∧ edgeCount b ≤ rs.edgeSlots ∧
      Fits b.length ys := by
  have fit : Fits (allocate g.states.length).length (xs ++ ys) := by
    rw [(allocated _).1,← h]
    exact stream_fits ok
  obtain ⟨budget,targets⟩ := prefix_safe fit
  rw [← h] at budget
  refine ⟨(checked_exact ..).mpr ⟨fun o k => fit o (List.mem_append_left _ k),rfl⟩,
    ?_,budget.trans (mirror_wf ok).edgeSlots,targets⟩
  rw [apply_size,(allocated _).1]
  exact ok.stateSlots

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustNfaCompile

def Ready (rs : Resources) (e : RustAstAdapter.Expr) (g : Nfa) :=
  fromExpr rs (eraseAnchors e) = some g ∧ NfaWF rs g ∧ NfaWF rs (mirror g) ∧
    reverseChecked g = some (mirror g) ∧ Dimensions rs.wordMax e g ∧
    Dimensions rs.wordMax e (mirror g)

theorem allocated_iff {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) :
    (∃! g, Ready j.rs z.expr g) ↔ Room j.rs z.expr := by
  rw [← parsed_fit size parsed,← erased_compiles]
  constructor
  · rintro ⟨g,h,_⟩; exact ⟨g,h.1⟩
  · rintro ⟨g,h⟩
    have ok := (built h).1
    exact ⟨g,⟨h,ok,mirror_wf ok,(reversed_ok ok).1,exact_pair h⟩,
      fun _ k => Option.some.inj (k.1.symm.trans h)⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked request Space)
open RustParserRecursive (Parsed)
open RustNfaCompile

theorem parsed_space {j : Job} {c : Checked} {z : Parsed}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) :
    Space j c ↔ Room j.rs z.expr ∧ j.subject.length ≤ MirLocals.maxWord := by
  rw [Space,(ParserSites.parse_ok ..).mp parsed]
  simp [BuildEnvelope,edgeCount,Room,and_assoc]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked request startup Typed Sized)

theorem startup_size {ext : RegexConfig.Error → String} {j : Job} {c : Checked} {bytes}
    (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (start : startup ext j = .ok (c,bytes)) : Sized j.rs.wordMax c.val := by
  have ok := ((MatchConfig.startup_ok ..).mp start).1
  exact (MatchConfig.certified _ _ _ _ platform typed ((MatchConfig.check_ok ..).mp ok)).2

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors erasure_denotes)
open RustSearchMachine (eNfa)

def source (j : Job) (c : Checked) :=
  RegexSourceLanguage.PatternLanguage (request j c).policy j.pattern.toList

theorem source_graph {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) :
    (eNfa g (original ready.2.1)).accepts = source j c ∧
    ∀ w : List Scalar, w ∈ (eNfa (mirror g) (original ready.2.2.1)).accepts ↔
      w.reverse ∈ source j c := by
  have eq : (eNfa g (original ready.2.1)).accepts = source j c := by
    rw [source,← (parsed_profile size parsed).2,← erasure_denotes z.expr]
    exact (coherent ready.1).sameLanguage
  exact ⟨eq,fun w => (mirror_language ready.2.1 w).trans (by rw [eq])⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

def runWorker (j : Job) (c : Checked) (z : Parsed) (g : Nfa) (u : Run) :=
  invoke j.rs g (eraseAnchors z.expr) (worker u.backend) u.orientation
    (limits (request j c) u.clock) j.subject u.ms

theorem raw_exact {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) (u : Run) :
    let q := request j c
    ∃ r, (∀ t, runWorker j c z g u = some t ↔ t = r) ∧
      Guarantee (source j c) (limits q u.clock) j.subject u.ms r ∧ r.visited ≤ q.cap ∧
      directAnalyze j.rs q u = some (.inr (observed u.backend u.orientation q g u.t r)) := by
  obtain ⟨r,w,k,b,o⟩ := observation_unique parsed (prepare_build ready.1) u
  refine ⟨r,fun t => ?_,?_,b,(analysis_eq ..).trans o⟩
  · rw [runWorker,invoke_eq ready.1]
    exact w t
  · rw [source,← (parsed_profile size parsed).2]
    exact k

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem raw_decision {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) {u : Run} {r : RawResult}
    (out : runWorker j c z g u = some r) {v : Bool} (claiming : claim r.code = some v) :
    (v = true ↔ sourceWord j.subject ∈ source j c) ∧
    RustNfaStep.«matches» g j.rs.stateSlots (sourceWord j.subject) = some v := by
  obtain ⟨t,w,k,_⟩ := raw_exact size parsed ready u
  obtain rfl := (w r).mp out
  exact ⟨k.1.2 v claiming,validator_ok ready.1 out claiming⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem agree {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) {u v : Run} {r t : RawResult}
    (a : runWorker j c z g u = some r) (b : runWorker j c z g v = some t)
    (x : ∃ i, claim r.code = some i) (y : ∃ i, claim t.code = some i) :
    r.code = t.code ∧ r.witness = t.witness ∧ r.relation = t.relation := by
  obtain ⟨_,f,l,_⟩ := raw_exact size parsed ready u
  obtain ⟨_,k,m,_⟩ := raw_exact size parsed ready v
  obtain rfl := (f r).mp a
  obtain rfl := (k t).mp b
  exact unanimous l.1 m.1 x y

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem raw_complete {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) (u : Run)
    (enough : Enough (limits (request j c) u.clock) j.subject) :
    ∃ r v, runWorker j c z g u = some r ∧ claim r.code = some v ∧
      (v = true ↔ sourceWord j.subject ∈ source j c) ∧
      RustNfaStep.«matches» g j.rs.stateSlots (sourceWord j.subject) = some v := by
  obtain ⟨r,w,k,_⟩ := raw_exact size parsed ready u
  obtain ⟨v,a⟩ := k.2.2.2 enough
  have out := (w r).mpr rfl
  exact ⟨r,v,out,a,raw_decision size parsed ready out a⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem complete_agreement {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) (u v : Run)
    (a : Enough (limits (request j c) u.clock) j.subject)
    (b : Enough (limits (request j c) v.clock) j.subject) :
    ∃ r t, runWorker j c z g u = some r ∧ runWorker j c z g v = some t ∧
      r.code = t.code ∧ r.witness = t.witness ∧ r.relation = t.relation := by
  obtain ⟨r,i,rh,ri,_⟩ := raw_complete size parsed ready u a
  obtain ⟨t,k,th,tk,_⟩ := raw_complete size parsed ready v b
  exact ⟨r,t,rh,th,agree size parsed ready rh th ⟨i,ri⟩ ⟨k,tk⟩⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem observed_iff {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) (u : Run) :
    (∃ x, directAnalyze j.rs (request j c) u = some (.inr x)) ↔ Room j.rs z.expr := by
  constructor
  · rintro ⟨x,k⟩
    rw [analysis_eq] at k
    have ok : ¬ result j c u = none := by unfold result; rw [k]; simp
    rw [no_observation parsed u,prepare_none,fit_erased,parsed_fit size parsed] at ok
    exact Classical.byContradiction ok
  · intro room
    obtain ⟨g,ready,_⟩ := (allocated_iff size parsed).mpr room
    obtain ⟨_,_,_,_,out⟩ := raw_exact size parsed ready u
    exact ⟨_,out⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

def Origin (j : Job) (c : Checked) (z : Parsed) (u : Run) (x : Observation)
    (gr : Nfa × RawResult) :=
  Ready j.rs z.expr gr.1 ∧ runWorker j c z gr.1 u = some gr.2 ∧
    x = observed u.backend u.orientation (request j c) gr.1 u.t gr.2

theorem direct_origin {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) {u : Run} {x : Observation}
    (out : directAnalyze j.rs (request j c) u = some (.inr x)) :
    ∃! gr, Origin j c z u x gr := by
  obtain ⟨g,ready,unique⟩ := (allocated_iff size parsed).mpr
    ((observed_iff size parsed u).mp ⟨x,out⟩)
  obtain ⟨r,w,_,_,p⟩ := raw_exact size parsed ready u
  refine ⟨(g,r),⟨ready,(w r).mpr rfl,Sum.inr.inj (Option.some.inj (out.symm.trans p))⟩,?_⟩
  rintro ⟨f,t⟩ ⟨ok,q,_⟩
  have eq : f = g := unique f ok
  subst f
  exact Prod.ext rfl ((w t).mp q)

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem direct_unknown {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) {u : Run} {x : Observation} {gr : Nfa × RawResult}
    (origin : Origin j c z u x gr) :
    (x.data.verdict = .unknown ↔ gr.2.code = .limit ∨ gr.2.code = .timeout) ∧
    gr.2.visited ≤ (request j c).cap := by
  obtain ⟨g,r⟩ := gr
  obtain ⟨ready,p,rfl⟩ := origin
  obtain ⟨t,w,k,b,_⟩ := raw_exact size parsed ready u
  have eq : r = t := (w r).mp p
  subst t
  exact ⟨(verdict_sound k.1 (parameters (request j c) g u.t) u.t.validationMs).2.2,b⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

def SourceVerdict (j : Job) (c : Checked) (u : Run) (x : Observation) : Prop :=
  let member := sourceWord j.subject ∈ source j c
  (x.data.verdict = .yes → member) ∧ (x.data.verdict = .no → ¬ member) ∧
  x.data.witness = (if x.data.verdict = .yes then
    some ⟨j.subject,"in_language",j.subject.length⟩ else none) ∧
  x.data.input = (if x.data.verdict = .no then some j.subject else none) ∧
  (Enough (limits (request j c) u.clock) j.subject →
    (x.data.verdict = .yes ↔ member) ∧ (x.data.verdict = .no ↔ ¬ member))

theorem source_verdict {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z) {u : Run} {x : Observation}
    (out : directAnalyze j.rs (request j c) u = some (.inr x)) :
    SourceVerdict j c u x := by
  rw [analysis_eq] at out
  rw [SourceVerdict,source,← (parsed_profile size parsed).2]
  exact (result_certificate (u := u) parsed out).2

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem consensus {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {u v : Run} {x y : Observation}
    (a : directAnalyze j.rs (request j c) u = some (.inr x))
    (b : directAnalyze j.rs (request j c) v = some (.inr y))
    (k : Enough (limits (request j c) u.clock) j.subject)
    (l : Enough (limits (request j c) v.clock) j.subject) :
    x.data.verdict = y.data.verdict ∧ x.data.witness = y.data.witness ∧
      x.data.input = y.data.input := by
  obtain ⟨_,_,wx,ix,ex⟩ := source_verdict size parsed a
  obtain ⟨_,_,wy,iy,ey⟩ := source_verdict size parsed b
  have same : x.data.verdict = y.data.verdict := by
    by_cases mem : sourceWord j.subject ∈ source j c
    · exact ((ex k).1.mpr mem).trans ((ey l).1.mpr mem).symm
    · exact ((ex k).2.mpr mem).trans ((ey l).2.mpr mem).symm
  exact ⟨same,by rw [wx,wy,same],by rw [ix,iy,same]⟩

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem process_none {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {ext : RegexConfig.Error → String} {bytes} (start : MatchConfig.startup ext j = .ok (c,bytes))
    (u : Run) :
    runDirect ext j u = none ↔ ¬ Room j.rs z.expr ∨
      ∃ x, directAnalyze j.rs (request j c) u = some (.inr x) ∧
        render j c u.t u.guardT (.inr x) = none := by
  rw [runDirect,start]
  by_cases fits : Room j.rs z.expr
  · obtain ⟨x,out⟩ := (observed_iff size parsed u).mpr fits
    simp [out,fits]
  · have missing : directAnalyze j.rs (request j c) u = none := by
      rw [direct_none (q := request j c) parsed,fit_erased,parsed_fit size parsed]
      exact fits
    simp [missing,fits]

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

theorem direct_lines {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {ext : RegexConfig.Error → String} {bytes} (start : MatchConfig.startup ext j = .ok (c,bytes))
    {u : Run} {x : Observation} {g : Nfa} {r : RawResult} (origin : Origin j c z u x (g,r)) :
    ∃ d, asDecision j.subject r.code = some d ∧
      runDirect ext j u =
        (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule) (.result (.normal
          (normalized (parameters (request j c) g u.t) r u.t.validationMs u.t.renderingMs d)))).map
            (MatchConfig.attach bytes) := by
  obtain ⟨t,w,k,_,out⟩ := raw_exact size parsed origin.1 u
  have eq : r = t := (w r).mp origin.2.1
  subst t
  rw [analysis_eq] at out
  rw [execution_eq]
  exact normal_process start k.1.1 out

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

def ParsedContract (ext : RegexConfig.Error → String) (j : Job) (c : Checked) (bytes : ByteArray)
    (z : Parsed) (u : Run) :=
  let q := request j c
  (directAnalyze j.rs q u = none ↔ ¬ Room j.rs z.expr) ∧
  (Room j.rs z.expr → ∃! g, Ready j.rs z.expr g ∧ Delivered ext j c bytes u z g) ∧
  (runDirect ext j u = none ↔ ¬ Room j.rs z.expr ∨
    ∃ x, directAnalyze j.rs q u = some (.inr x) ∧ render j c u.t u.guardT (.inr x) = none) ∧
  ∀ x, directAnalyze j.rs q u = some (.inr x) →
    SourceVerdict j c u x ∧
    (∀ b m, x.labels = metadata b m ↔ u.backend = b ∧ u.orientation = m) ∧
    (∃! gr, Origin j c z u x gr) ∧
    ∀ gr, Origin j c z u x gr →
      (x.data.verdict = .unknown ↔ gr.2.code = .limit ∨ gr.2.code = .timeout) ∧
      gr.2.visited ≤ q.cap

theorem parsed_contract {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {ext : RegexConfig.Error → String} {bytes} (start : MatchConfig.startup ext j = .ok (c,bytes))
    (u : Run) : ParsedContract ext j c bytes z u := by
  refine ⟨?_,?_,process_none size parsed start u,?_⟩
  · rw [direct_none (q := request j c) parsed,fit_erased,parsed_fit size parsed]
  · intro room
    obtain ⟨g,ok,unique⟩ := (allocated_iff size parsed).mpr room
    exact ⟨g,⟨ok,deliver start parsed (prepare_build ok.1) u⟩,fun f k => unique f k.1⟩
  · intro x out
    refine ⟨source_verdict size parsed out,?_,direct_origin size parsed out,
      fun _ h => direct_unknown size parsed h⟩
    rw [analysis_eq] at out
    exact origin_labels out

end RegexRel.MatchArena

namespace RegexRel.MatchArena

open RustNfaArena
open RustReverseSearch (reversedNfa reverseState reversed_length)

open MatchConfig (Job Checked Sized request)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchOrient
open MatchReport
open RustPublicParsedMatch (sourceWord)

/-- No compiled graph, graph check, reverse-side admission, or prior space
    certificate is a premise. Storage shortages and rendering failures are
    classified separately in the successful parse branch. -/
theorem contract (ext : RegexConfig.Error → String) (j : Job) (u : Run)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags) :
    runDirect ext j u = execute ext j u ∧
    (∀ strict, runDirect ext j {u with strict := strict} = runDirect ext j u) ∧
    (∀ x, MatchConfig.Early ext j x → runDirect ext j u = some x) ∧
    ∀ (c : Checked) bytes, MatchConfig.startup ext j = .ok (c,bytes) →
      let q := request j c
      Sized j.rs.wordMax c.val ∧
      (∀ e, ParserSites.parse q.policy j.pattern = .error e →
        runDirect ext j u =
          (MatchLines.runLines u.guardT j.stats (MatchConfig.policy c j.rule)
            (MatchCLI.rejectedBy q u.t e.report)).map (MatchConfig.attach bytes)) ∧
      ∀ z, ParserSites.parse q.policy j.pattern = .ok z → ParsedContract ext j c bytes z u := by
  refine ⟨execution_eq ..,?_,?_,?_⟩
  · intro strict
    rw [execution_eq,execution_eq,execute_strict]
  · intro x h
    exact (execution_eq ..).trans (early h u)
  · intro c bytes start
    have size := startup_size platform typed start
    exact ⟨size,fun _ p => (execution_eq ..).trans (rejected_process start p u),
      fun _ parsed => parsed_contract size parsed start u⟩

end RegexRel.MatchArena
