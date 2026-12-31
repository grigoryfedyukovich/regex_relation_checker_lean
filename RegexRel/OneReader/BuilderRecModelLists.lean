import RegexRel.OneReader.BuilderRecModelPrimitives
import RegexRel.OneReader.BuilderRecAlt
import RegexRel.OneReader.BuilderRecConcat
import RegexRel.RustNfaBuilderLists

namespace RegexRel.OneReader.BuilderRec
open BuilderBuildLeaf BuilderLeaves RustNfaArena RustNfaBuilderPrimitives
open RustAstAdapter (Expr)
open RustNfaBuilderLists (Builder)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

/-- Calls are resolved against the same existing recursive model on the
current arena and actual expression. The predicate restricts the child proof
to the certified sublanguage; child result size is from the model's resource
envelope, rather than a separate supplied machine result. -/
def ChildLink (r : Resources) (child : Child) (build : Builder)
    (encode : Expr → Val) (eligible : Expr → Prop) : Prop :=
  ∀ arena e out, eligible e → build r arena e = some out →
    child (builderVal arena) (encode e) = some (nfaVal out) ∧
    out.states.length ≤ r.wordMax

theorem altTail_model {img r child build encode eligible}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (xs : List Expr) (all : ∀ e ∈ xs, eligible e) {shared out}
    (h : RustNfaBuilderLists.altTail build r shared xs = some out) :
    altTail img child shared.start shared.accept (builderVal shared.states) (xs.map encode) =
      some (builderVal out.states) ∧ out.start = shared.start ∧ out.accept = shared.accept := by
  induction xs generalizing shared out with
  | nil =>
    have same : shared = out := Option.some.inj h
    subst out; exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases hc : build r shared.states x with
    | none => simp [RustNfaBuilderLists.altTail,hc] at h
    | some frag =>
      obtain ⟨ran,word⟩ := link shared.states x frag (all x (by simp)) hc
      cases he : appendEpsilon r frag.states shared.start frag.start with
      | none => simp [RustNfaBuilderLists.altTail,hc,he] at h
      | some enter =>
        cases hl : appendEpsilon r enter frag.accept shared.accept with
        | none => simp [RustNfaBuilderLists.altTail,hc,he,hl] at h
        | some leave =>
          have tail : RustNfaBuilderLists.altTail build r ⟨leave,shared.start,shared.accept⟩ xs = some out := by
            simpa [RustNfaBuilderLists.altTail,hc,he,hl] using h
          have enterRun := epsilon_success (gateEpsilon cap) fit word he
          have enterWord := (epsilon_effect he).choose_spec.2.2.2.1.trans_le word
          have leaveRun := epsilon_success (gateEpsilon cap) fit enterWord hl
          obtain ⟨after,entry,exit⟩ := ih (fun e mem => all e (by simp [mem])) tail
          exact ⟨by simp [altTail,ran,nfaVal,fragVal,enterRun,leaveRun,after],entry,exit⟩

theorem altSpec_model {img r child build encode eligible arena xs out}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (all : ∀ e ∈ xs, eligible e)
    (h : RustNfaBuilderLists.altChildren build r arena xs = some out) :
    altSpec img child (builderVal arena) (xs.map encode) = some (nfaVal out) := by
  cases a : allocate r arena with
  | none => simp [RustNfaBuilderLists.altChildren,a] at h
  | some first =>
    obtain ⟨entry,one⟩ := first
    cases b : allocate r one with
    | none => simp [RustNfaBuilderLists.altChildren,a,b] at h
    | some second =>
      obtain ⟨exit,two⟩ := second
      have tail : RustNfaBuilderLists.altTail build r ⟨two,entry,exit⟩ xs = some out := by
        simpa [RustNfaBuilderLists.altChildren,a,b] using h
      obtain ⟨after,first,last⟩ := altTail_model cap fit link xs all tail
      simp [altSpec,alloc_success (gateState cap) fit a,alloc_success (gateState cap) fit b,
        after,nfaVal,first,last]

theorem concatTail_model {img r child build encode eligible}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (xs : List Expr) (all : ∀ e ∈ xs, eligible e) {prior out}
    (h : RustNfaBuilderLists.concatTail build r prior xs = some out) :
    concatTail img child prior.start prior.accept (builderVal prior.states) (xs.map encode) =
      some (nfaVal out) := by
  induction xs generalizing prior out with
  | nil =>
    have same : prior = out := Option.some.inj h
    subst out; rfl
  | cons x xs ih =>
    cases hc : build r prior.states x with
    | none => simp [RustNfaBuilderLists.concatTail,hc] at h
    | some frag =>
      obtain ⟨ran,word⟩ := link prior.states x frag (all x (by simp)) hc
      cases he : appendEpsilon r frag.states prior.accept frag.start with
      | none => simp [RustNfaBuilderLists.concatTail,hc,he] at h
      | some linked =>
        have tail : RustNfaBuilderLists.concatTail build r ⟨linked,prior.start,frag.accept⟩ xs = some out := by
          simpa [RustNfaBuilderLists.concatTail,hc,he] using h
        have enterRun := epsilon_success (gateEpsilon cap) fit word he
        have after := ih (fun e mem => all e (by simp [mem])) tail
        simp [concatTail,ran,nfaVal,fragVal,enterRun,after]

theorem concatSpec_model {img r child build encode eligible arena xs out}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (all : ∀ e ∈ xs, eligible e)
    (h : RustNfaBuilderLists.concatChildren build r arena xs = some out) :
    concatSpec img child (builderVal arena) (xs.map encode) = some (nfaVal out) := by
  cases xs with
  | nil => exact empty_success (gateEmpty cap) fit h
  | cons x xs =>
    cases hc : build r arena x with
    | none => simp [RustNfaBuilderLists.concatChildren,hc] at h
    | some frag =>
      obtain ⟨ran,_⟩ := link arena x frag (all x (by simp)) hc
      have tail : RustNfaBuilderLists.concatTail build r frag xs = some out := by
        simpa [RustNfaBuilderLists.concatChildren,hc] using h
      have after := concatTail_model cap fit link xs (fun e mem => all e (by simp [mem])) tail
      simp [concatSpec,ran,nfaVal,fragVal,after]

theorem alt_model {img r child build encode eligible arena xs out sp}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (all : ∀ e ∈ xs, eligible e)
    (h : RustNfaBuilderLists.altChildren build r arena xs = some out) (blockFuel : Nat)
    (budget : 5*xs.length+9 ≤ blockFuel) :
    runBody img child blockFuel (builderVal arena) (listKind "Alt" (xs.map encode) sp) = some (nfaVal out) := by
  have result := alt_checked (sp:=sp) cap (altSpec_model cap fit link all h) (blockFuel-(5*xs.length+9))
  simp only [List.length_map] at result
  rw [show 5*xs.length+9+(blockFuel-(5*xs.length+9)) = blockFuel by omega] at result
  exact result

theorem concat_model {img r child build encode eligible arena xs out sp}
    (cap : gate img = true) (fit : WordFit r) (link : ChildLink r child build encode eligible)
    (all : ∀ e ∈ xs, eligible e)
    (h : RustNfaBuilderLists.concatChildren build r arena xs = some out) (blockFuel : Nat)
    (budget : 5*xs.length+7 ≤ blockFuel) :
    runBody img child blockFuel (builderVal arena) (listKind "Concat" (xs.map encode) sp) = some (nfaVal out) := by
  have result := concat_checked (sp:=sp) cap (concatSpec_model cap fit link all h) (blockFuel-(5*xs.length+7))
  simp only [List.length_map] at result
  rw [show 5*xs.length+7+(blockFuel-(5*xs.length+7)) = blockFuel by omega] at result
  exact result

end RegexRel.OneReader.BuilderRec
