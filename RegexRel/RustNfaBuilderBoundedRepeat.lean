module

public import RegexRel.RustNfaBuilderLists

@[expose] public section

namespace RegexRel.RustNfaBuilderBoundedRepeat

open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderLists
open RustAstAdapter (Expr)
open PublicAst (concatLanguages)

def requiredLoop (build : Builder) (resources : Resources) (body : Expr) : Nat → Nfa → Option Nfa
  | 0, prior => some prior
  | n + 1, prior => do
    let child ← build resources prior.states body
    let linked ← appendEpsilon resources child.states prior.accept child.start
    requiredLoop build resources body n ⟨linked, prior.start, child.accept⟩

/-- Rust allocates optional_end before building the next copy of the child. -/
def optionalStep (build : Builder) (resources : Resources) (body : Expr) (prior : Nfa) : Option Nfa := do
  let (optionalEnd, fresh) ← allocate resources prior.states
  let child ← build resources fresh body
  let skipped ← appendEpsilon resources child.states prior.accept optionalEnd
  let entered ← appendEpsilon resources skipped prior.accept child.start
  let left ← appendEpsilon resources entered child.accept optionalEnd
  pure ⟨left, prior.start, optionalEnd⟩

def optionalLoop (build : Builder) (resources : Resources) (body : Expr) : Nat → Nfa → Option Nfa
  | 0, prior => some prior
  | n + 1, prior => do
    let next ← optionalStep build resources body prior
    optionalLoop build resources body n next

structure Fragment where
  entry : Nat
  exit : Nat
  deriving DecidableEq

structure RepeatOutput where
  output : Nfa
  lastRequired : Option Fragment
  deriving DecidableEq

def requiredTracked (build : Builder) (resources : Resources) (body : Expr) :
    Nat → Nfa → Option Fragment → Option RepeatOutput
  | 0, prior, last => some ⟨prior, last⟩
  | n + 1, prior, _ => do
    let child ← build resources prior.states body
    let linked ← appendEpsilon resources child.states prior.accept child.start
    requiredTracked build resources body n ⟨linked, prior.start, child.accept⟩
      (some ⟨child.start, child.accept⟩)

def boundedRepeat (build : Builder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum maximum : Nat) : Option RepeatOutput :=
  if minimum ≤ maximum then do
    let initial ← RustNfaBuilderAtoms.build resources arena .epsilon
    let mandatory ← requiredTracked build resources body minimum initial none
    let output ← optionalLoop build resources body (maximum - minimum) mandatory.output
    pure ⟨output, mandatory.lastRequired⟩
  else none

theorem required_loop_iterates (build : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) :
    requiredLoop build resources body n prior =
      concatTail build resources prior (List.replicate n body) := by
  induction n generalizing prior with
  | zero => rfl
  | succ count ih =>
    simp only [requiredLoop, List.replicate_succ, concatTail]
    apply congrArg (Option.bind (build resources prior.states body))
    funext fragment
    apply congrArg (Option.bind (appendEpsilon resources fragment.states prior.accept fragment.start))
    funext linked
    exact ih ⟨linked, prior.start, fragment.accept⟩

theorem tracked_projection (build : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) (last : Option Fragment) :
    (requiredTracked build resources body n prior last).map RepeatOutput.output =
      requiredLoop build resources body n prior := by
  induction n generalizing prior last with
  | zero => rfl
  | succ n ih =>
    cases built : build resources prior.states body with
    | none => simp [requiredTracked, requiredLoop, built]
    | some child =>
      cases wire : appendEpsilon resources child.states prior.accept child.start with
      | none => simp [requiredTracked, requiredLoop, built, wire]
      | some linked =>
        simpa [requiredTracked, requiredLoop, built, wire] using
          (ih ⟨linked, prior.start, child.accept⟩ (some ⟨child.start, child.accept⟩))

theorem tracked_nonempty (build : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) (last : Option Fragment) (output : RepeatOutput)
    (ready : ∀ part, last = some part → prior.accept = part.exit)
    (ran : requiredTracked build resources body n prior last = some output) :
    (output.lastRequired.isSome = true ↔ n > 0 ∨ last.isSome = true) ∧
    ∀ part, output.lastRequired = some part → output.output.accept = part.exit := by
  induction n generalizing prior last output with
  | zero =>
    cases ran
    exact ⟨by simp, ready⟩
  | succ n ih =>
    cases built : build resources prior.states body with
    | none => simp [requiredTracked, built] at ran
    | some child =>
      cases wire : appendEpsilon resources child.states prior.accept child.start with
      | none => simp [requiredTracked, built, wire] at ran
      | some linked =>
        have next : requiredTracked build resources body n ⟨linked, prior.start, child.accept⟩
            (some ⟨child.start, child.accept⟩) = some output := by
          simpa [requiredTracked, built, wire] using ran
        have changes := ih _ _ _ (by intro part known; cases known; rfl) next
        exact ⟨by simpa using changes.1, changes.2⟩

private theorem total_rep (cost : Expr → Nat) (body : Expr) (n : Nat) :
    total cost (List.replicate n body) = n * cost body := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, total_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem language_rep (body : Expr) (n : Nat) :
    concatLanguages ((List.replicate n body).map Expr.denote) = (Expr.denote body) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, concatLanguages, ih, pow_succ']

theorem required_loop_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) (n base : Nat) (prior : Nfa) (wf : NfaWF resources prior) (fresh : Fresh base prior)
    (isolated : Isolated prior.states base)
    (stateRoom : prior.states.length + n * states body ≤ resources.stateSlots)
    (wordRoom : prior.states.length + n * states body ≤ resources.wordMax)
    (edgeRoom : edgeCount prior.states + n * edges body + n ≤ resources.edgeSlots) :
    ∃ output, requiredLoop build resources body n prior = some output ∧
      TailResult resources base prior output (n * states body) (n * edges body + n) ∧
      Isolated output.states base ∧ meaning base output = meaning base prior * (Expr.denote body) ^ n := by
  rw [required_loop_iterates]
  simpa only [List.length_replicate, total_rep, language_rep] using
    concat_tail_contract build resources states edges (List.replicate n body)
      (fun e present => childContract e (List.eq_of_mem_replicate present))
      (fun e present => childLanguage e (List.eq_of_mem_replicate present)) base prior wf fresh isolated (by simpa only [total_rep] using stateRoom)
      (by simpa only [total_rep] using wordRoom)
      (by simpa only [List.length_replicate, total_rep] using edgeRoom)

theorem reversed_range_rejected (build : Builder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum maximum : Nat) (reversed : maximum < minimum) :
    boundedRepeat build resources arena body minimum maximum = none := by
  simp [boundedRepeat, Nat.not_le_of_gt reversed]

private def bridge (p q : Nat) : Edges :=
  fun origin label target => origin = p ∧ label = none ∧ target = q

theorem join_at_exit {old suffix : Edges} {cut entry exit goal : Nat}
    (oldSide : ∀ p a q, old p a q → p < cut ∧ q < cut)
    (suffixSide : ∀ p a q, suffix p a q → (p < cut → p = exit) ∧ cut ≤ q)
    (starts : entry < cut) (ends : cut ≤ goal) (word : List Scalar) :
    EPath (fun p a q => old p a q ∨ suffix p a q) entry word goal ↔
      ∃ before after, word = before ++ after ∧
        EPath old entry before exit ∧ EPath suffix exit after goal := by
  have afterExit {p q : Nat} {word : List Scalar}
      (path : EPath (fun p a q => old p a q ∨ suffix p a q) p word q) :
      cut ≤ p → EPath suffix p word q := by
    induction path with
    | refl p => exact fun _ => .refl p
    | @step p q r label word edge tail ih =>
      intro start
      rcases edge with left | right
      · have := (oldSide _ _ _ left).1
        omega
      · exact .step label right (ih (suffixSide _ _ _ right).2)
  constructor
  · intro path
    induction path with
    | refl => omega
    | @step p q r a word edge tail ih =>
      rcases edge with before | after
      · obtain ⟨l, r, split, first, second⟩ := ih (oldSide _ _ _ before).2 ends
        exact ⟨a.toList ++ l, r, by rw [split, List.append_assoc], .step a before first, second⟩
      · obtain rfl := (suffixSide _ _ _ after).1 starts
        exact ⟨[], a.toList ++ word, rfl, .refl _, .step a after (afterExit tail (suffixSide _ _ _ after).2)⟩
  · rintro ⟨before, after, rfl, first, last⟩
    exact (first.map (other := fun p a q => old p a q ∨ suffix p a q) id
      (fun _ _ _ edge => Or.inl edge)).append
        (last.map (other := fun p a q => old p a q ∨ suffix p a q) id (fun _ _ _ edge => Or.inr edge))

private theorem bridge_path (p q : Nat) (distinct : p ≠ q) (word : List Scalar) :
    EPath (bridge p q) p word q ↔ word = [] := by
  constructor
  · intro path
    cases path with
    | refl => exact False.elim (distinct rfl)
    | @step origin middle endNode a word edge rest =>
      obtain ⟨_, rfl, rfl⟩ := edge
      cases rest with
      | refl => rfl
      | step label wire rest => exact False.elim (distinct wire.1.symm)
  · rintro rfl
    exact EPath.single none ⟨rfl, rfl, rfl⟩

private theorem optional_suffix {child : Edges} {base exit optionalEnd childStart childEnd : Nat}
    (oldExit : exit < base) (newEnd : optionalEnd = base)
    (childSide : ∀ p a q, child p a q → base + 1 ≤ p ∧ base + 1 ≤ q)
    (childStarts : base + 1 ≤ childStart) (childEnds : base + 1 ≤ childEnd) :
    languageOf (AltEdges (bridge exit optionalEnd) child exit optionalEnd childStart childEnd) exit optionalEnd =
      1 + languageOf child childStart childEnd := by
  have unequal : exit ≠ optionalEnd := by omega
  have earlier (p : Nat) (a : Option Scalar) (q : Nat) (edge : bridge exit optionalEnd p a q) :
      p < base + 1 ∧ q < base + 1 := by
    obtain ⟨rfl, _, rfl⟩ := edge
    omega
  have noReentry (p : Nat) (a : Option Scalar) : ¬ bridge exit optionalEnd p a exit :=
    fun edge => unequal edge.2.2
  have sink (a : Option Scalar) (q : Nat) : ¬ bridge exit optionalEnd optionalEnd a q :=
    fun edge => unequal edge.1.symm
  ext word
  have alternatives := alt_path_choice earlier childSide (by omega : exit < base + 1)
    (by omega : optionalEnd < base + 1) childStarts childEnds unequal noReentry sink word
  rw [bridge_path exit optionalEnd unequal] at alternatives
  change EPath _ exit word optionalEnd ↔ word ∈ 1 + languageOf child childStart childEnd
  rw [Language.mem_add, Language.mem_one]
  exact alternatives

theorem optional_step_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) (base : Nat) (prior : Nfa) (wf : NfaWF resources prior) (fresh : Fresh base prior)
    (isolated : Isolated prior.states base)
    (stateRoom : prior.states.length + 1 + states body ≤ resources.stateSlots)
    (wordRoom : prior.states.length + 1 + states body ≤ resources.wordMax)
    (edgeRoom : edgeCount prior.states + edges body + 3 ≤ resources.edgeSlots) :
    ∃ output, optionalStep build resources body prior = some output ∧
      TailResult resources base prior output (1 + states body) (edges body + 3) ∧
      output.accept = prior.states.length ∧ Isolated output.states base ∧
      meaning base output = meaning base prior * (1 + Expr.denote body) := by
  let cut := prior.states.length
  let allocated := prior.states ++ [blank]
  have beforeExit : prior.accept < cut := wf.acceptValid
  have beforeEntry : prior.start < cut := wf.startValid
  have baseBound : base ≤ cut := by have := fresh.1; omega
  obtain ⟨allocation, allocationWF, terminalRead, allocationFrame⟩ :=
    allocate_contract resources prior.states wf.toArenaWF (by omega) (by omega)
  have allocationSize : allocated.length = cut + 1 := by simp [allocated, cut]
  have allocationCount : edgeCount allocated = edgeCount prior.states := by
    simp [allocated, edgeCount, blank]
  obtain ⟨child, built, details⟩ := childContract body rfl allocated allocationWF
    (by dsimp [cut] at allocationSize; omega) (by dsimp [cut] at allocationSize; omega)
    (by omega)
  obtain ⟨childClosed, childMeaning⟩ := childLanguage body rfl allocated child built
  have childSize := details.stateCost
  have childCount := details.edgeCost
  have startAfter : cut + 1 ≤ child.start := allocationSize ▸ details.fresh.1
  have exitAfter : cut + 1 ≤ child.accept := allocationSize ▸ details.fresh.2.2.1
  have boundCut : cut < child.states.length := by omega
  obtain ⟨skipped, skipWire, skipWF, skipSize, skipCount, skipFrame⟩ :=
    link_within resources child.states prior.accept cut base details.wf.toArenaWF
      (by omega) boundCut fresh.2.2.1 (by omega)
  obtain ⟨entered, enterWire, enterWF, enterSize, enterCount, enterFrame⟩ :=
    link_within resources skipped prior.accept child.start base skipWF (by omega)
      (by have := details.wf.startValid; omega) fresh.2.2.1 (by omega)
  obtain ⟨left, exitWire, exitWF, exitSize, exitCount, exitFrame⟩ :=
    link_within resources entered child.accept cut base enterWF
      (by have := details.wf.acceptValid; omega) (by omega) (by omega) (by omega)
  let out : Nfa := ⟨left, prior.start, cut⟩
  have resultFresh : Fresh base out := by
    change base ≤ prior.start ∧ prior.start < left.length ∧ base ≤ cut ∧ cut < left.length
    exact ⟨fresh.1, by omega, baseBound, by omega⟩
  have resultWF : NfaWF resources out := ⟨exitWF, resultFresh.2.1, resultFresh.2.2.2⟩
  have resultFrame : Frame base prior.states out.states := by
    intro id earlier
    have old : id < cut := by omega
    have childFrame := details.frame id (by omega)
    exact (exitFrame id earlier).trans ((enterFrame id earlier).trans
      ((skipFrame id earlier).trans (childFrame.trans (allocationFrame id old))))
  let old := RegionEdges prior.states base
  let branch := RegionEdges child.states allocated.length
  let suffix := AltEdges (bridge prior.accept cut) branch prior.accept cut child.start child.accept
  have precisely (p : Nat) (a : Option Scalar) (q : Nat) :
      RegionEdges left base p a q ↔ old p a q ∨ suffix p a q := by
    have split (valid : base ≤ p) (original : edgeAt child.states p a q) :
        old p a q ∨ branch p a q := by
      by_cases earlier : p < cut
      ·
        have pair := (details.frame p (by omega)).trans (allocationFrame p earlier)
        exact Or.inl ⟨valid, (edge_frame pair).mp original⟩
      · by_cases atEnd : p = cut
        · have readAllocated : readState allocated p = some blank := by rw [atEnd]; exact terminalRead
          have readChild := (details.frame p (by omega)).trans readAllocated
          obtain ⟨stored, read, seen⟩ := original
          have empty : stored = blank := Option.some.inj (read.symm.trans readChild)
          subst stored
          cases a <;> simp [blank] at seen
        · exact Or.inr ⟨by omega, original⟩
    change (base ≤ p ∧ edgeAt left p a q) ↔ old p a q ∨ suffix p a q
    rw [link_edges exitWire, link_edges enterWire, link_edges skipWire]
    constructor
    · rintro ⟨valid, ((original | bypass) | enter) | leave⟩
      · rcases split valid original with oldEdge | childEdge
        · exact Or.inl oldEdge
        · exact Or.inr (Or.inr (Or.inl childEdge))
      · exact Or.inr (Or.inl bypass)
      · exact Or.inr (Or.inr (Or.inr (Or.inl enter)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr leave)))
    · rintro (oldEdge | bypass | childEdge | enter | leave)
      · have within := (edge_bounds wf.toArenaWF oldEdge.2).1
        have pair := (details.frame p (by omega)).trans (allocationFrame p within)
        exact ⟨oldEdge.1, Or.inl (Or.inl (Or.inl ((edge_frame pair).mpr oldEdge.2)))⟩
      · exact ⟨bypass.1.symm ▸ fresh.2.2.1, Or.inl (Or.inl (Or.inr bypass))⟩
      · exact ⟨by have := childEdge.1; omega, Or.inl (Or.inl (Or.inl childEdge.2))⟩
      · exact ⟨enter.1.symm ▸ fresh.2.2.1, Or.inl (Or.inr enter)⟩
      · exact ⟨leave.1.symm ▸ baseBound.trans (by omega), Or.inr leave⟩
  have suffixSide (p : Nat) (a : Option Scalar) (q : Nat) (edge : suffix p a q) :
      (p < cut → p = prior.accept) ∧ cut ≤ q := by
    rcases edge with bypass | inside | enter | leave
    · exact ⟨fun _ => bypass.1, bypass.2.2.symm ▸ Nat.le_refl _⟩
    · have source := inside.1
      have target := childClosed p a q inside
      exact ⟨by omega, by omega⟩
    · exact ⟨fun _ => enter.1, enter.2.2.symm ▸ (by omega : cut ≤ child.start)⟩
    · have source := leave.1
      exact ⟨by omega, leave.2.2.symm ▸ Nat.le_refl _⟩
  have exactEdges : RegionEdges left base = fun p a q => old p a q ∨ suffix p a q := by
    funext p a q
    exact propext (precisely p a q)
  have outClosed : Isolated out.states base := by
    intro p a q edge
    rcases (precisely p a q).mp edge with previous | optional
    · exact isolated p a q previous
    · exact baseBound.trans (suffixSide p a q optional).2
  refine ⟨out, ?_, ⟨resultWF, ?_, ?_, resultFrame, resultFresh, rfl⟩, rfl, outClosed, ?_⟩
  · simp [optionalStep, allocation, built, skipWire, enterWire, exitWire, allocated, cut, out]
  · change left.length = cut + (1 + states body)
    omega
  · change edgeCount left = edgeCount prior.states + (edges body + 3)
    omega
  · change languageOf (RegionEdges left base) prior.start cut = _
    have suffixLanguage := optional_suffix (child := branch) beforeExit rfl
      (fun p a q h => ⟨by have := h.1; omega, by have := childClosed p a q h; omega⟩)
      startAfter exitAfter
    rw [← childMeaning]
    change languageOf (RegionEdges left base) prior.start cut =
      languageOf old prior.start prior.accept * (1 + languageOf branch child.start child.accept)
    rw [exactEdges, ← suffixLanguage]
    ext word
    rw [Language.mem_mul]
    have split := join_at_exit (old := old) (fun p a q h => edge_bounds wf.toArenaWF h.2)
      suffixSide wf.startValid (Nat.le_refl cut) word
    constructor
    · intro accepted
      obtain ⟨l, r, combine, before, after⟩ := split.mp accepted
      exact ⟨l, before, r, after, combine.symm⟩
    · rintro ⟨l, before, r, after, combine⟩
      exact split.mpr ⟨l, r, combine.symm, before, after⟩

theorem optional_loop_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) (n base : Nat) (prior : Nfa) (wf : NfaWF resources prior) (fresh : Fresh base prior)
    (isolated : Isolated prior.states base)
    (stateRoom : prior.states.length + n * (1 + states body) ≤ resources.stateSlots)
    (wordRoom : prior.states.length + n * (1 + states body) ≤ resources.wordMax)
    (edgeRoom : edgeCount prior.states + n * (edges body + 3) ≤ resources.edgeSlots) :
    ∃ output, optionalLoop build resources body n prior = some output ∧
      TailResult resources base prior output (n * (1 + states body)) (n * (edges body + 3)) ∧
      Isolated output.states base ∧
      meaning base output = meaning base prior * (1 + Expr.denote body) ^ n := by
  induction n generalizing prior with
  | zero =>
    refine ⟨prior, rfl, ⟨wf, by simp, by simp, ?_, fresh, rfl⟩, isolated, by simp⟩
    intro id _
    rfl
  | succ n ih =>
    simp only [Nat.succ_mul] at stateRoom wordRoom edgeRoom
    obtain ⟨next, took, stepEffect, _, nextClosed, enlarged⟩ := optional_step_contract build resources states edges
      body childContract childLanguage base prior wf fresh isolated (by omega) (by omega) (by omega)
    have grew := stepEffect.stateCost
    have paid := stepEffect.edgeCost
    obtain ⟨output, finished, post, closed, language⟩ := ih next stepEffect.wf stepEffect.fresh nextClosed
      (by omega) (by omega) (by omega)
    refine ⟨output, ?_, ⟨post.wf, ?_, ?_, ?_, post.fresh, post.entry.trans stepEffect.entry⟩, closed, ?_⟩
    · simp [optionalLoop, took, finished]
    · have := post.stateCost
      rw [Nat.succ_mul]
      omega
    · have := post.edgeCost
      rw [Nat.succ_mul]
      omega
    · exact fun p before => (post.frame p before).trans (stepEffect.frame p before)
    · rw [language, enlarged, mul_assoc, pow_succ']

theorem bounded_repeat_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) (minimum maximum : Nat) (ordered : minimum ≤ maximum) (arena : Arena)
    (wf : ArenaWF resources arena)
    (stateRoom : arena.length + 2 + minimum * states body + (maximum - minimum) * (1 + states body)
      ≤ resources.stateSlots)
    (wordRoom : arena.length + 2 + minimum * states body + (maximum - minimum) * (1 + states body)
      ≤ resources.wordMax)
    (edgeRoom : edgeCount arena + 1 + (minimum * edges body + minimum) +
      (maximum - minimum) * (edges body + 3) ≤ resources.edgeSlots) :
    ∃ receipt, boundedRepeat build resources arena body minimum maximum = some receipt ∧
      ChildResult resources arena receipt.output
        (2 + minimum * states body + (maximum - minimum) * (1 + states body))
        (1 + (minimum * edges body + minimum) + (maximum - minimum) * (edges body + 3)) ∧
      Isolated receipt.output.states arena.length ∧
      receipt.lastRequired.isSome = decide (minimum > 0) ∧
      meaning arena.length receipt.output = Expr.denote (.repeat body minimum (some maximum) ⟨0, 0⟩) := by
  obtain ⟨initial, allocated, init, isolated, epsilonLanguage⟩ :=
    concat_children_contract build resources states edges []
      (fun _ mem => False.elim (List.not_mem_nil mem))
      (fun _ mem => False.elim (List.not_mem_nil mem)) arena wf
      (by simp [concatStateCost]; omega) (by simp [concatStateCost]; omega)
      (by simp [concatEdgeCost]; omega)
  have initSize : initial.states.length = arena.length + 2 := init.stateCost
  have initCount : edgeCount initial.states = edgeCount arena + 1 := init.edgeCost
  have initLanguage : meaning arena.length initial = 1 := epsilonLanguage
  have fresh : Fresh arena.length initial := init.fresh
  have initialBuilt : RustNfaBuilderAtoms.build resources arena .epsilon = some initial := allocated
  obtain ⟨mandatory, required, requiredEffect, requiredClosed, requiredLanguage⟩ :=
    required_loop_contract build resources states edges body childContract childLanguage minimum arena.length
      initial init.wf fresh isolated (by omega) (by omega) (by omega)
  have requiredSize := requiredEffect.stateCost
  have requiredCount := requiredEffect.edgeCost
  have witness := tracked_projection build resources body minimum initial none
  rw [required] at witness
  cases recorded : requiredTracked build resources body minimum initial none with
  | none => simp [recorded] at witness
  | some tracked =>
    have tracks : tracked.output = mandatory :=
      Option.some.inj (by simpa [recorded] using witness)
    have oneOrMore := (tracked_nonempty build resources body minimum initial none tracked
      (by intro _ impossible; cases impossible) recorded).1
    have recordedNonempty : tracked.lastRequired.isSome = decide (minimum > 0) := by
      cases seen : tracked.lastRequired.isSome <;> simp_all
    obtain ⟨output, optional, optionalEffect, closed, finalLanguage⟩ :=
      optional_loop_contract build resources states edges body childContract childLanguage (maximum - minimum)
        arena.length mandatory requiredEffect.wf requiredEffect.fresh requiredClosed
        (by omega) (by omega) (by omega)
    refine ⟨⟨output, tracked.lastRequired⟩, ?_,
      ⟨optionalEffect.wf, ?_, ?_, ?_, optionalEffect.fresh⟩, closed, recordedNonempty, ?_⟩
    · simp [boundedRepeat, ordered, initialBuilt, recorded, tracks, optional]
    · change output.states.length = _
      have := optionalEffect.stateCost
      omega
    · change edgeCount output.states = _
      have := optionalEffect.edgeCost
      omega
    · intro p present
      exact (optionalEffect.frame p present).trans
        ((requiredEffect.frame p present).trans (init.frame p present))
    · change meaning arena.length output = _
      rw [finalLanguage, requiredLanguage, initLanguage, one_mul, Expr.denote]

namespace Controls

def limits : Resources := ⟨12, 12, 2 ^ 64 - 1⟩
def seedArena : Arena := [⟨[0], []⟩]
def span := RustNfaBuilderAtoms.Controls.span
def literal : Expr := .literal RustNfaBuilderAtoms.Controls.letter span
def empty : Expr := .alt [] span
def nullable : Expr := .empty span

def shape (receipt : RepeatOutput) : Nat × Nat × Nat × Option Fragment :=
  (receipt.output.states.length, receipt.output.start, receipt.output.accept, receipt.lastRequired)

theorem zero_zero :
    (boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena literal 0 0).map shape =
      some (3, 1, 2, none) := by decide +kernel

theorem twice_required :
    (boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena literal 2 2).map shape =
      some (7, 1, 6, some ⟨5, 6⟩) := by decide +kernel

theorem optional_only :
    (boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena literal 0 1).map shape =
      some (6, 1, 3, none) := by decide +kernel

theorem nullable_and_empty :
    (boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena nullable 1 2).map shape =
      some (8, 1, 5, some ⟨3, 4⟩) ∧
    (boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena empty 1 2).map shape =
      some (8, 1, 5, some ⟨3, 4⟩) := by decide +kernel

theorem reversed_bounds :
    boundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena literal 2 1 = none :=
  by decide +kernel

end Controls

end RegexRel.RustNfaBuilderBoundedRepeat
