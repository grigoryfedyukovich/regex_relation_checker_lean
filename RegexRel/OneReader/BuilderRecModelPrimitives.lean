import RegexRel.OneReader.BuilderRecWorld

namespace RegexRel.OneReader.BuilderRec
open BuilderBuildLeaf BuilderLeaves RustNfaArena RustNfaBuilderPrimitives
open Decimal (bound)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def nfaVal (nfa : Nfa) : Val × Val :=
  (fragVal nfa.start nfa.accept,builderVal nfa.states)

/-- Numeric capacity is kept distinct from allocation itself. These conditions
are satisfied on the pinned machine when resource budgets fit its word. -/
structure WordFit (r : Resources) : Prop where
  word : r.wordMax < bound
  edges : r.edgeSlots < bound

theorem alloc_result {r arena id after} (h : allocate r arena = some (id,after)) :
    id = arena.length ∧ after = arena ++ [blank] ∧ after.length ≤ r.wordMax := by
  unfold allocate at h
  split at h
  · rename_i ok
    have same := Option.some.inj h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp; omega
  · contradiction

theorem alloc_success {img r arena id after} (cap : stateGate img = true)
    (fit : WordFit r) (h : allocate r arena = some (id,after)) :
    runState img (builderVal arena) = some (.nat id,builderVal after) := by
  obtain ⟨rfl,rfl,word⟩ := alloc_result h
  rw [state_exact cap]
  simp only [List.length_append,List.length_singleton] at word
  exact Nat.lt_of_le_of_lt word fit.word

theorem state_edge_lower {old : State} {arena : Arena} (mem : old ∈ arena) :
    old.epsilon.length ≤ edgeCount arena := by
  induction arena with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · simp only [edgeCount,List.map_cons,List.sum_cons]; omega
    · have := ih mem
      simp only [edgeCount,List.map_cons,List.sum_cons] at *; omega

theorem epsilon_success {img r arena source target after} (cap : epsilonGate img = true)
    (fit : WordFit r) (word : arena.length ≤ r.wordMax)
    (h : appendEpsilon r arena source target = some after) :
    runEpsilon img (builderVal arena) source target = some (builderVal after) := by
  obtain ⟨old,read,_,changed,_,_⟩ := epsilon_effect h
  have idx : source < arena.length := (List.getElem?_eq_some_iff.mp read).1
  have member := List.mem_of_getElem? (show arena[source]? = some old from read)
  have lower := state_edge_lower member
  have room : edgeCount arena < r.edgeSlots := by
    unfold appendEpsilon at h
    rw [read] at h
    change (if target < arena.length ∧ edgeCount arena < r.edgeSlots then _ else none) = some after at h
    split at h
    · rename_i ok; exact ok.2
    · contradiction
  have wordFit := fit.word
  have edgeFit := fit.edges
  rw [changed]
  exact epsilon_exact cap arena source target old read (by omega) (by omega)

theorem empty_success {img r arena out} (cap : emptyGate img = true) (fit : WordFit r)
    (h : RustNfaBuilderAtoms.build r arena .epsilon = some out) :
    runEmpty img (builderVal arena) = some (nfaVal out) := by
  unfold RustNfaBuilderAtoms.build at h
  cases h1 : allocate r arena with
  | none => simp [h1] at h
  | some first =>
    obtain ⟨entry,one⟩ := first
    cases h2 : allocate r one with
    | none => simp [h1,h2] at h
    | some second =>
      obtain ⟨exit,two⟩ := second
      obtain ⟨e1,e2,word1⟩ := alloc_result h1
      obtain ⟨e3,e4,word2⟩ := alloc_result h2
      cases h3 : appendEpsilon r two entry exit with
      | none => simp [h1,h2,h3] at h
      | some final =>
        have output : (⟨final,entry,exit⟩ : Nfa) = out := by simpa [h1,h2,h3] using h
        obtain ⟨old,oldRead,_,changed,_,_⟩ := epsilon_effect h3
        subst entry; subst one; subst exit; subst two
        have oldBlank : old = blank := by simpa [readState,List.append_assoc] using oldRead.symm
        subst old
        have finalEq : final = arena++[⟨[arena.length+1],[]⟩,blank] := by
          rw [changed]; simp only [List.length_append,List.length_singleton, List.append_assoc]
          exact setFresh arena ⟨[arena.length+1],[]⟩
        have bound : arena.length+2 < Decimal.bound := by have wf := fit.word; simp at word2; omega
        rw [empty_exact cap arena bound,← output,finalEq]
        simp [nfaVal,fragVal]

theorem gateEmpty {img} (cap : gate img = true) : emptyGate img = true := by
  simp only [gate,Bool.and_eq_true] at cap
  exact cap.1.1.1.1.2

theorem gateState {img} (cap : gate img = true) : stateGate img = true := by
  have h := gateEmpty cap
  simp only [emptyGate,Bool.and_eq_true] at h
  exact h.1.2

theorem gateEpsilon {img} (cap : gate img = true) : epsilonGate img = true := by
  have h := gateEmpty cap
  simp only [emptyGate,Bool.and_eq_true] at h
  exact h.2

end RegexRel.OneReader.BuilderRec
