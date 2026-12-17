module

public import RegexRel.RustNfaBuilderBoundedRepeat

@[expose] public section

namespace RegexRel.RustNfaBuilderUnboundedRepeat

open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderLists RustNfaBuilderBoundedRepeat
open RustAstAdapter (Expr)

def finish (build : Builder) (resources : Resources) (body : Expr) (prior : RepeatOutput) :
    Option Nfa := do
  let mandatory := prior.output
  let (loopEnd, fresh) ← allocate resources mandatory.states
  let linked ← match prior.lastRequired with
    | some last => do
      let exited ← appendEpsilon resources fresh mandatory.accept loopEnd
      appendEpsilon resources exited last.exit last.entry
    | none => do
      let copy ← build resources fresh body
      let skipped ← appendEpsilon resources copy.states mandatory.accept loopEnd
      let entered ← appendEpsilon resources skipped mandatory.accept copy.start
      let exited ← appendEpsilon resources entered copy.accept loopEnd
      appendEpsilon resources exited copy.accept copy.start
  pure ⟨linked, mandatory.start, loopEnd⟩

def unboundedRepeat (build : Builder) (resources : Resources) (before : Arena)
    (body : Expr) (minimum : Nat) : Option Nfa := do
  let initial ← RustNfaBuilderAtoms.build resources before .epsilon
  let mandatory ← requiredTracked build resources body minimum initial none
  finish build resources body mandatory

def LoopEdges (base : Edges) (backFrom backTo final : Nat) : Edges :=
  fun p a q => base p a q ∨ p = backFrom ∧ a = none ∧ (q = backTo ∨ q = final)

private theorem from_sink {edge : Edges} {sink target : Nat} {word : List Scalar}
    (dead : ∀ a q, ¬ edge sink a q) (path : EPath edge sink word target) : word = [] := by
  cases path with
  | refl => rfl
  | step label wired _ => exact False.elim (dead label _ wired)

/-- Traversing a back-edge consumes no input. The proof decomposes a finite
path by its edges, so it still applies when a body itself accepts epsilon. -/
theorem loop_path {base : Edges} {backFrom backTo final entry : Nat}
    (fromFinal : ∀ a q, ¬ base final a q)
    (intoFinal : ∀ p a, ¬ base p a final)
    (exitFresh : backFrom ≠ final) (entryFresh : backTo ≠ final)
    (startsBeforeFinal : entry ≠ final) (word : List Scalar) :
    EPath (LoopEdges base backFrom backTo final) entry word final ↔
      word ∈ languageOf base entry backFrom * KStar.kstar (languageOf base backTo backFrom) := by
  have sink : ∀ a q, ¬ LoopEdges base backFrom backTo final final a q := by
    intro a q edge
    rcases edge with edge | edge
    · exact fromFinal _ _ edge
    · exact exitFresh edge.1.symm
  have sound {p q : Nat} {w : List Scalar} (path : EPath (LoopEdges base backFrom backTo final) p w q) :
      q = final → p ≠ final →
      ∃ stem suffix, w = stem ++ suffix ∧ EPath base p stem backFrom ∧
        suffix ∈ KStar.kstar (languageOf base backTo backFrom) := by
    induction path with
    | refl p => exact fun ended started => False.elim (started ended)
    | @step p r q a tail edge rest ih =>
      intro arrived before
      rcases edge with ordinary | ⟨rfl, rfl, returned | ended⟩
      · obtain ⟨stem, suffix, cut, segment, repeats⟩ :=
          ih arrived (fun equal => intoFinal p a (equal ▸ ordinary))
        exact ⟨a.toList ++ stem, suffix, by rw [cut, List.append_assoc],
          .step a ordinary segment, repeats⟩
      · subst r
        obtain ⟨piece, suffix, cut, segment, repeats⟩ := ih arrived entryFresh
        refine ⟨[], tail, rfl, .refl _, ?_⟩
        obtain ⟨parts, flattened, members⟩ := Language.mem_kstar.mp repeats
        exact Language.mem_kstar.mpr
          ⟨piece :: parts, by simpa only [List.flatten_cons, ← flattened] using cut,
            fun w member => (List.mem_cons.mp member).elim
              (fun equal => equal.symm ▸ segment) (members w)⟩
      · subst r
        have empty := from_sink sink rest
        subst tail
        exact ⟨[], [], rfl, .refl _, Language.mem_kstar.mpr ⟨[], rfl, by simp⟩⟩
  constructor
  · intro path
    obtain ⟨stem, suffix, cut, before, after⟩ := sound path rfl startsBeforeFinal
    exact Language.mem_mul.mpr ⟨stem, before, suffix, after, cut.symm⟩
  · intro member
    obtain ⟨stem, before, suffix, repeated, rfl⟩ := Language.mem_mul.mp member
    obtain ⟨parts, rfl, members⟩ := Language.mem_kstar.mp repeated
    have basePath {p q : Nat} {w : List Scalar} (path : EPath base p w q) :
        EPath (LoopEdges base backFrom backTo final) p w q :=
      path.map (other := LoopEdges base backFrom backTo final) id (fun _ _ _ edge => Or.inl edge)
    have copies : ∀ pieces : List (List Scalar),
        (∀ w ∈ pieces, w ∈ languageOf base backTo backFrom) →
        EPath (LoopEdges base backFrom backTo final) backFrom pieces.flatten final := by
      intro pieces
      induction pieces with
      | nil =>
        intro _
        exact EPath.single none (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
      | cons head tail ih =>
        intro contains
        have next := basePath (contains head (by simp))
        exact EPath.step none (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
          (next.append (ih (fun w present => contains w (List.mem_cons_of_mem _ present))))
    exact (basePath before).append (copies parts members)

/-- The returned fragment is the actual final required copy. -/
theorem tracked_last (build : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment) :
    requiredTracked build resources body (n + 1) prior last =
      (do
        let prefixCopy ← requiredLoop build resources body n prior
        let child ← build resources prefixCopy.states body
        let linked ← appendEpsilon resources child.states prefixCopy.accept child.start
        pure ⟨⟨linked, prefixCopy.start, child.accept⟩, some ⟨child.start, child.accept⟩⟩) := by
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
          ih ⟨linked, prior.start, child.accept⟩ (some ⟨child.start, child.accept⟩)

private theorem freshBlank_edges (arena : Arena) (base : Nat) :
    RegionEdges (arena ++ [blank]) base = RegionEdges arena base := by
  funext p a q
  apply propext
  by_cases within : p < arena.length
  · have frame := fresh_region_frame arena [blank] p within
    exact and_congr_right (fun _ => edge_frame frame)
  · have oldNone : readState arena p = none := List.getElem?_eq_none (by omega)
    have newNone : ¬ edgeAt (arena ++ [blank]) p a q := by
      rintro ⟨stored, read, seen⟩
      have bound := (List.getElem?_eq_some_iff.mp
        (show (arena ++ [blank])[p]? = some stored from read)).1
      have atBlank : p = arena.length := by simp at bound; omega
      have empty : stored = blank := by simpa [atBlank, readState] using read.symm
      subst stored
      cases a <;> simp [blank] at seen
    have oldEmpty : ¬ edgeAt arena p a q := by simp [edgeAt, oldNone]
    simp [RegionEdges, newNone, oldEmpty]

theorem reuse_last_contract (build : Builder) (resources : Resources) (body : Expr)
    {base : Nat} (mandatory : Nfa) (last : RustNfaBuilderBoundedRepeat.Fragment)
    (wf : NfaWF resources mandatory) (fresh : Fresh base mandatory)
    (closed : Isolated mandatory.states base)
    (lastExit : last.exit = mandatory.accept)
    (lastEntry : base ≤ last.entry ∧ last.entry < mandatory.states.length)
    (lastLanguage : languageOf (RegionEdges mandatory.states base) last.entry last.exit = Expr.denote body)
    (stateRoom : mandatory.states.length + 1 ≤ resources.stateSlots)
    (wordRoom : mandatory.states.length + 1 ≤ resources.wordMax)
    (edgeRoom : edgeCount mandatory.states + 2 ≤ resources.edgeSlots) :
    ∃ output, finish build resources body ⟨mandatory, some last⟩ = some output ∧
      TailResult resources base mandatory output 1 2 ∧ Isolated output.states base ∧
      meaning base output = meaning base mandatory * KStar.kstar (Expr.denote body) := by
  let final := mandatory.states.length
  let allocated := mandatory.states ++ [blank]
  have size : allocated.length = final + 1 := by simp [allocated, final]
  have count : edgeCount allocated = edgeCount mandatory.states := by simp [allocated, edgeCount, blank]
  have baseValid : base ≤ final := by have := fresh.1; have := wf.startValid; omega
  obtain ⟨allocatedRun, allocatedWF, _, allocatedFrame⟩ :=
    allocate_contract resources mandatory.states wf.toArenaWF (by omega) (by omega)
  obtain ⟨exited, exitRun, exitWF, exitSize, exitCount, exitFrame⟩ :=
    link_within resources allocated mandatory.accept final base allocatedWF
      (by have := wf.acceptValid; omega) (by omega) fresh.2.2.1 (by omega)
  obtain ⟨cycled, cycleRun, cycleWF, cycleSize, cycleCount, cycleFrame⟩ :=
    link_within resources exited last.exit last.entry base exitWF
      (by have := wf.acceptValid; omega) (by omega) (by rw [lastExit]; exact fresh.2.2.1) (by omega)
  let original := RegionEdges mandatory.states base
  let output : Nfa := ⟨cycled, mandatory.start, final⟩
  have proper : Fresh base output :=
    ⟨fresh.1, by change mandatory.start < cycled.length; have := wf.startValid; omega,
      baseValid, by change final < cycled.length; omega⟩
  have exactEdges : RegionEdges cycled base = LoopEdges original last.exit last.entry final := by
    funext p a q
    apply propext
    have allocation := congrFun (congrFun (congrFun (freshBlank_edges mandatory.states base) p) a) q
    change (base ≤ p ∧ edgeAt allocated p a q) = original p a q at allocation
    change (base ≤ p ∧ edgeAt cycled p a q) ↔ _
    rw [link_edges cycleRun, link_edges exitRun, and_or_left, and_or_left, allocation]
    simp only [LoopEdges, ← lastExit]
    constructor
    · rintro ((edge | ⟨_, source, label, target⟩) | ⟨_, source, label, target⟩)
      · exact Or.inl edge
      · exact Or.inr ⟨source, label, Or.inr target⟩
      · exact Or.inr ⟨source, label, Or.inl target⟩
    · rintro (edge | ⟨source, label, target | target⟩)
      · exact Or.inl (Or.inl edge)
      · exact Or.inr ⟨source.symm ▸ (lastExit ▸ fresh.2.2.1), source, label, target⟩
      · exact Or.inl (Or.inr ⟨source.symm ▸ (lastExit ▸ fresh.2.2.1), source, label, target⟩)
  have isolation : Isolated cycled base := by
    intro p a q edge
    rw [exactEdges] at edge
    rcases edge with previous | ⟨_, _, rfl | rfl⟩
    · exact closed p a q previous
    · exact lastEntry.1
    · exact baseValid
  refine ⟨output, ?_, ⟨⟨cycleWF, proper.2.1, proper.2.2.2⟩, ?_, ?_, ?_, proper, rfl⟩,
    isolation, ?_⟩
  · simp [finish, allocatedRun, exitRun, cycleRun, allocated, final, output]
  · change cycled.length = final + 1
    omega
  · change edgeCount cycled = edgeCount mandatory.states + 2
    omega
  · intro p bound
    exact (cycleFrame p bound).trans ((exitFrame p bound).trans
      (allocatedFrame p (by omega)))
  · change languageOf (RegionEdges cycled base) mandatory.start final = _
    have fromFinal (a) (q) (edge : original final a q) : False := by
      exact (Nat.lt_irrefl final) (edge_bounds wf.toArenaWF edge.2).1
    have intoFinal (p) (a) (edge : original p a final) : False := by
      exact (Nat.lt_irrefl final) (edge_bounds wf.toArenaWF edge.2).2
    rw [exactEdges, ← lastLanguage]
    ext word
    change EPath (LoopEdges original last.exit last.entry final) mandatory.start word final ↔ _
    rw [loop_path fromFinal intoFinal (ne_of_lt (lastExit ▸ wf.acceptValid))
      (ne_of_lt lastEntry.2) (ne_of_lt wf.startValid), lastExit]
    rfl

def StarEdges (body : Edges) (entry start last final : Nat) : Edges :=
  fun p a q => LoopEdges body last start final p a q ∨
    p = entry ∧ a = none ∧ (q = start ∨ q = final)

theorem star_path {body : Edges} {entry start last final : Nat}
    (entryDead : ∀ a q, ¬ body entry a q) (entryForeign : ∀ p a, ¬ body p a entry)
    (finalDead : ∀ a q, ¬ body final a q) (finalForeign : ∀ p a, ¬ body p a final)
    (entryStart : entry ≠ start) (entryLast : entry ≠ last) (entryFinal : entry ≠ final)
    (startFinal : start ≠ final) (lastFinal : last ≠ final) (word : List Scalar) :
    EPath (StarEdges body entry start last final) entry word final ↔
      word ∈ KStar.kstar (languageOf body start last) := by
  let loop := LoopEdges body last start final
  let star := StarEdges body entry start last final
  have sink : ∀ a q, ¬ star final a q := by
    intro a q edge
    rcases edge with (inside | leave) | enter
    · exact finalDead _ _ inside
    · exact lastFinal leave.1.symm
    · exact entryFinal enter.1.symm
  have trim {p q : Nat} {w : List Scalar} (path : EPath star p w q) :
      p ≠ entry → EPath loop p w q := by
    induction path with
    | refl p => exact fun _ => .refl _
    | @step p next lastNode a tail edge remaining ih =>
      intro foreign
      rcases edge with (inside | leave) | enter
      · exact .step a (Or.inl inside) (ih (fun eq => entryForeign p a (eq ▸ inside)))
      · have targetForeign : next ≠ entry := by rcases leave.2.2 with rfl | rfl
                                                · exact entryStart.symm
                                                · exact entryFinal.symm
        exact .step a (Or.inr leave) (ih targetForeign)
      · exact False.elim (foreign enter.1)
  have cycle := loop_path (base := body) (backFrom := last) (backTo := start)
    (entry := start) (final := final) finalDead finalForeign lastFinal startFinal startFinal
  constructor
  · intro path
    cases path with
    | refl => exact False.elim (entryFinal rfl)
    | @step p next lastNode a tail edge rest =>
      rcases edge with (inside | leave) | ⟨_, rfl, target | target⟩
      · exact False.elim (entryDead _ _ inside)
      · exact False.elim (entryLast leave.1)
      · subst next
        obtain ⟨piece, first, repeated, restMem, combined⟩ :=
          Language.mem_mul.mp ((cycle tail).mp (trim rest entryStart.symm))
        obtain ⟨pieces, flattened, members⟩ := Language.mem_kstar.mp restMem
        exact Language.mem_kstar.mpr
          ⟨piece :: pieces, by simpa only [List.flatten_cons, ← flattened, Option.toList_none, List.nil_append] using combined.symm,
            fun w h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ first) (members w)⟩
      · subst next
        rw [from_sink sink rest]
        exact Language.nil_mem_kstar _
  · intro accepted
    obtain ⟨pieces, rfl, each⟩ := Language.mem_kstar.mp accepted
    cases pieces with
    | nil => exact EPath.single none (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
    | cons first rest =>
      have repeated : rest.flatten ∈ KStar.kstar (languageOf body start last) :=
        Language.mem_kstar.mpr ⟨rest, rfl, fun w present => each w (List.mem_cons_of_mem _ present)⟩
      have inLoop := (cycle (first ++ rest.flatten)).mpr
        (Language.mem_mul.mpr ⟨first, each first (by simp), rest.flatten, repeated, rfl⟩)
      exact .step none (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
        (inLoop.map (other := star) id (fun _ _ _ edge => Or.inl edge))

theorem zero_finish_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) {base : Nat} (prior : Nfa) (wf : NfaWF resources prior) (fresh : Fresh base prior)
    (isolated : Isolated prior.states base)
    (stateRoom : prior.states.length + 1 + states body ≤ resources.stateSlots)
    (wordRoom : prior.states.length + 1 + states body ≤ resources.wordMax)
    (edgeRoom : edgeCount prior.states + edges body + 4 ≤ resources.edgeSlots) :
    ∃ output, finish build resources body ⟨prior, none⟩ = some output ∧
      TailResult resources base prior output (1 + states body) (edges body + 4) ∧
      Isolated output.states base ∧ meaning base output = meaning base prior * KStar.kstar (Expr.denote body) := by
  let cut := prior.states.length
  let allocated := prior.states ++ [blank]
  have beforeExit : prior.accept < cut := wf.acceptValid
  have beforeEntry : prior.start < cut := wf.startValid
  have baseBound : base ≤ cut := by have := fresh.1; omega
  obtain ⟨allocation, allocationWF, terminalRead, allocationFrame⟩ :=
    allocate_contract resources prior.states wf.toArenaWF (by omega) (by omega)
  have allocationSize : allocated.length = cut + 1 := by simp [allocated, cut]
  have allocationCount : edgeCount allocated = edgeCount prior.states := by simp [allocated, edgeCount, blank]
  obtain ⟨child, built, details⟩ := childContract body rfl allocated allocationWF
    (by dsimp [cut] at allocationSize; omega) (by dsimp [cut] at allocationSize; omega) (by omega)
  obtain ⟨childClosed, childMeaning⟩ := childLanguage body rfl allocated child built
  have childSize := details.stateCost
  have childCount := details.edgeCost
  have startValid := details.wf.startValid
  have endValid := details.wf.acceptValid
  have startAfter : cut + 1 ≤ child.start := allocationSize ▸ details.fresh.1
  have exitAfter : cut + 1 ≤ child.accept := allocationSize ▸ details.fresh.2.2.1
  have boundCut : cut < child.states.length := by omega
  obtain ⟨skipped, skipWire, skipWF, skipSize, skipCount, skipFrame⟩ :=
    link_within resources child.states prior.accept cut base details.wf.toArenaWF
      (by omega) boundCut fresh.2.2.1 (by omega)
  obtain ⟨entered, enterWire, enterWF, enterSize, enterCount, enterFrame⟩ :=
    link_within resources skipped prior.accept child.start base skipWF (by omega)
      (by omega) fresh.2.2.1 (by omega)
  obtain ⟨left, exitWire, exitWF, exitSize, exitCount, exitFrame⟩ :=
    link_within resources entered child.accept cut base enterWF (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cycled, cycleWire, cycleWF, cycleSize, cycleCount, cycleFrame⟩ :=
    link_within resources left child.accept child.start base exitWF (by omega) (by omega) (by omega) (by omega)
  let out : Nfa := ⟨cycled, prior.start, cut⟩
  have outFresh : Fresh base out := ⟨fresh.1, by change prior.start < cycled.length; omega, baseBound,
    by change cut < cycled.length; omega⟩
  let old := RegionEdges prior.states base
  let branch := RegionEdges child.states allocated.length
  let star := StarEdges branch prior.accept child.start child.accept cut
  have exactEdges : RegionEdges cycled base = fun p a q => old p a q ∨ star p a q := by
    funext p a q
    apply propext
    have partition (valid : base ≤ p) : edgeAt child.states p a q ↔ old p a q ∨ branch p a q := by
      by_cases earlier : p < cut
      · have plain := (details.frame p (by omega)).trans (allocationFrame p earlier)
        have noBranch : ¬ branch p a q := fun h => by have := h.1; omega
        simp [old, RegionEdges, valid, noBranch, edge_frame plain]
      · by_cases atEnd : p = cut
        · have readAllocated : readState allocated p = some blank := by rw [atEnd]; exact terminalRead
          have readChild := (details.frame p (by omega)).trans readAllocated
          have noOld : ¬ old p a q := fun h => earlier (edge_bounds wf.toArenaWF h.2).1
          have noBranch : ¬ branch p a q := fun h => by have := h.1; omega
          have noEdge : ¬ edgeAt child.states p a q := by
            rintro ⟨stored, read, seen⟩
            have empty : stored = blank := Option.some.inj (read.symm.trans readChild)
            subst stored
            cases a <;> simp [blank] at seen
          simp [noOld, noBranch, noEdge]
        · have noOld : ¬ old p a q := fun h => earlier (edge_bounds wf.toArenaWF h.2).1
          have inBranch : allocated.length ≤ p := by omega
          simp [branch, RegionEdges, noOld, inBranch]
    change (base ≤ p ∧ edgeAt cycled p a q) ↔ _
    rw [link_edges cycleWire, link_edges exitWire, link_edges enterWire, link_edges skipWire]
    change (base ≤ p ∧ _) ↔ old p a q ∨ ((branch p a q ∨ p = child.accept ∧ a = none ∧
      (q = child.start ∨ q = cut)) ∨ p = prior.accept ∧ a = none ∧ (q = child.start ∨ q = cut))
    constructor
    · rintro ⟨valid, ((((before | skip) | enter) | leave) | back)⟩
      · rcases (partition valid).mp before with before | inside
        · exact Or.inl before
        · exact Or.inr (Or.inl (Or.inl inside))
      · exact Or.inr (Or.inr ⟨skip.1, skip.2.1, Or.inr skip.2.2⟩)
      · exact Or.inr (Or.inr ⟨enter.1, enter.2.1, Or.inl enter.2.2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨leave.1, leave.2.1, Or.inr leave.2.2⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨back.1, back.2.1, Or.inl back.2.2⟩))
    · rintro (before | (part | ⟨origin, label, back | leave⟩) | ⟨origin, label, enter | skip⟩)
      · exact ⟨before.1, Or.inl (Or.inl (Or.inl (Or.inl ((partition before.1).mpr (Or.inl before)))))⟩
      · have valid : base ≤ p := by have := part.1; omega
        exact ⟨valid, Or.inl (Or.inl (Or.inl (Or.inl part.2)))⟩
      · exact ⟨by omega, Or.inr ⟨origin, label, back⟩⟩
      · exact ⟨by omega, Or.inl (Or.inr ⟨origin, label, leave⟩)⟩
      · exact ⟨origin.symm ▸ fresh.2.2.1, Or.inl (Or.inl (Or.inr ⟨origin, label, enter⟩))⟩
      · exact ⟨origin.symm ▸ fresh.2.2.1, Or.inl (Or.inl (Or.inl (Or.inr ⟨origin, label, skip⟩)))⟩
  have starSide (p a q) (edge : star p a q) : (p < cut → p = prior.accept) ∧ cut ≤ q := by
    rcases edge with (inside | ⟨origin, label, rfl | rfl⟩) | ⟨origin, label, rfl | rfl⟩
    · have inSource := inside.1
      have inTarget := childClosed p a q inside
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨fun _ => origin, by omega⟩
    · exact ⟨fun _ => origin, by omega⟩
  refine ⟨out, ?_, ⟨⟨cycleWF, outFresh.2.1, outFresh.2.2.2⟩, ?_, ?_, ?_, outFresh, rfl⟩, ?_, ?_⟩
  · simp [finish, allocation, built, skipWire, enterWire, exitWire, cycleWire, out, allocated, cut]
  · change cycled.length = cut + (1 + states body)
    omega
  · change edgeCount cycled = edgeCount prior.states + (edges body + 4)
    omega
  · intro p below
    exact (cycleFrame p below).trans ((exitFrame p below).trans ((enterFrame p below).trans
      ((skipFrame p below).trans ((details.frame p (by omega)).trans (allocationFrame p (by omega))))))
  · intro p a q edge
    rw [exactEdges] at edge
    exact edge.elim (isolated p a q) (fun suffix => baseBound.trans (starSide p a q suffix).2)
  · change languageOf (RegionEdges cycled base) prior.start cut = _
    rw [exactEdges, ← childMeaning]
    ext word
    change EPath (fun p a q => old p a q ∨ star p a q) prior.start word cut ↔ _
    rw [join_at_exit (fun p a q edge => edge_bounds wf.toArenaWF edge.2) starSide
      beforeEntry (Nat.le_refl cut), Language.mem_mul]
    have starLanguage (w : List Scalar) : EPath star prior.accept w cut ↔
        w ∈ KStar.kstar (languageOf branch child.start child.accept) :=
      star_path (fun _ _ h => by have := h.1; omega)
        (fun p a h => by have := childClosed p a _ h; omega)
        (fun _ _ h => by have := h.1; omega)
        (fun p a h => by have := childClosed p a _ h; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) w
    constructor
    · rintro ⟨l, r, combined, before, after⟩
      exact ⟨l, before, r, (starLanguage _).mp after, combined.symm⟩
    · rintro ⟨l, before, r, after, combined⟩
      exact ⟨l, r, combined.symm, before, (starLanguage _).mpr after⟩

private theorem stay_in_last {before child : Edges} {cut olderExit newerEntry : Nat}
    (oldSource : ∀ p a q, before p a q → p < cut) (fromBefore : olderExit < cut)
    (newTarget : ∀ p a q, child p a q → cut ≤ q)
    {p q : Nat} {word : List Scalar} :
    EPath (ConcatEdges before child olderExit newerEntry) p word q → cut ≤ p →
      EPath child p word q := by
  intro path
  induction path with
  | refl => exact fun _ => .refl _
  | @step p middle q a word edge rest ih =>
    intro inChild
    rcases edge with before | inside | enter
    · exact False.elim (Nat.not_lt_of_ge inChild (oldSource p a middle before))
    · exact .step a inside (ih (newTarget p a middle inside))
    · exact False.elim (Nat.not_lt_of_ge inChild (enter.1.symm ▸ fromBefore))

def stateCost (states : Expr → Nat) (body : Expr) (minimum : Nat) : Nat :=
  3 + max 1 minimum * states body

def edgeCost (edges : Expr → Nat) (body : Expr) (minimum : Nat) : Nat :=
  if minimum = 0 then 5 + edges body else 3 + minimum * edges body + minimum

theorem unbounded_repeat_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (body : Expr) (childContract : ChildContract build resources states edges (· = body))
    (childLanguage : ChildLanguage build resources (· = body)) (minimum : Nat) (arena : Arena) (wf : ArenaWF resources arena)
    (stateRoom : arena.length + stateCost states body minimum ≤ resources.stateSlots)
    (wordRoom : arena.length + stateCost states body minimum ≤ resources.wordMax)
    (edgeRoom : edgeCount arena + edgeCost edges body minimum ≤ resources.edgeSlots) :
    ∃ output, unboundedRepeat build resources arena body minimum = some output ∧
      ChildResult resources arena output (stateCost states body minimum) (edgeCost edges body minimum) ∧
      Isolated output.states arena.length ∧
      meaning arena.length output = (Expr.denote body) ^ minimum * KStar.kstar (Expr.denote body) := by
  have stateCostBound : 2 ≤ stateCost states body minimum := by unfold stateCost; omega
  have edgeCostBound : 1 ≤ edgeCost edges body minimum := by unfold edgeCost; split <;> omega
  obtain ⟨initial, allocated, init, isolated, epsilonLanguage⟩ :=
    concat_children_contract build resources states edges []
      (fun _ mem => False.elim (List.not_mem_nil mem))
      (fun _ mem => False.elim (List.not_mem_nil mem)) arena wf
      (by simp [concatStateCost]; omega) (by simp [concatStateCost]; omega)
      (by simp [concatEdgeCost]; omega)
  have initSize : initial.states.length = arena.length + 2 := init.stateCost
  have initCount : edgeCount initial.states = edgeCount arena + 1 := init.edgeCost
  have initLanguage : meaning arena.length initial = 1 := epsilonLanguage
  have initialBuilt : RustNfaBuilderAtoms.build resources arena .epsilon = some initial := allocated
  cases minimum with
  | zero =>
    simp only [stateCost, show max 1 0 = 1 by rfl, Nat.one_mul, edgeCost, ↓reduceIte] at stateRoom wordRoom edgeRoom ⊢
    obtain ⟨out, finished, result, closed, meaning⟩ :=
      zero_finish_contract build resources states edges body childContract childLanguage initial init.wf init.fresh
        isolated (by omega) (by omega) (by omega)
    have resultSize := result.stateCost
    have resultCount := result.edgeCost
    exact ⟨out, by simp [unboundedRepeat, initialBuilt, requiredTracked, finished],
      ⟨result.wf, by omega, by omega, fun p h => (result.frame p h).trans (init.frame p h), result.fresh⟩,
      closed, by rw [meaning, initLanguage, pow_zero]⟩
  | succ n =>
    have maxOne : max 1 (n + 1) = n + 1 := Nat.max_eq_right (by omega)
    simp only [stateCost, edgeCost, maxOne, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_mul] at stateRoom wordRoom edgeRoom ⊢
    obtain ⟨prefixCopy, builtPrefix, prefixEffect, prefixClosed, prefixLanguage⟩ :=
      required_loop_contract build resources states edges body childContract childLanguage n arena.length
        initial init.wf init.fresh isolated (by omega) (by omega) (by omega)
    have prefixSize := prefixEffect.stateCost
    have prefixCount := prefixEffect.edgeCost
    obtain ⟨copy, builtCopy, copyEffect⟩ :=
      childContract body rfl prefixCopy.states prefixEffect.wf.toArenaWF (by omega) (by omega) (by omega)
    obtain ⟨copyClosed, copyLanguage⟩ := childLanguage body rfl prefixCopy.states copy builtCopy
    have copySize := copyEffect.stateCost
    have copyCount := copyEffect.edgeCost
    have startValid := copyEffect.wf.startValid
    have exitValid := copyEffect.wf.acceptValid
    have prefixExit := prefixEffect.wf.acceptValid
    have prefixEntry := prefixEffect.wf.startValid
    have prefixBase := prefixEffect.fresh.1
    have lastStart := copyEffect.fresh.1
    have lastExit := copyEffect.fresh.2.2.1
    obtain ⟨linked, wired, linkedWF, linkedSize, linkedCount, linkedFrame⟩ :=
      link_within resources copy.states prefixCopy.accept copy.start arena.length copyEffect.wf.toArenaWF
        (by omega) startValid prefixEffect.fresh.2.2.1 (by omega)
    let mandatory : Nfa := ⟨linked, prefixCopy.start, copy.accept⟩
    let last := RustNfaBuilderBoundedRepeat.Fragment.mk copy.start copy.accept
    have mandatoryFresh : Fresh arena.length mandatory :=
      ⟨prefixBase, by change prefixCopy.start < linked.length; omega, by change arena.length ≤ copy.accept; omega,
        by change copy.accept < linked.length; omega⟩
    obtain ⟨mandatoryClosed, mandatoryEdges⟩ := concat_pair_edges prefixEffect.wf prefixClosed copyClosed
      prefixEffect.fresh.2.2.1 copyEffect.fresh.1 copyEffect.frame wired
    have mandatoryLanguage := (concat_pair_language prefixEffect.wf prefixClosed copyClosed
      prefixEffect.fresh.2.2.1 copyEffect.fresh copyEffect.frame wired).2
    have lastLanguage : languageOf (RegionEdges linked arena.length) copy.start copy.accept = Expr.denote body := by
      rw [mandatoryEdges, ← copyLanguage]
      ext word
      exact ⟨fun path => stay_in_last (fun p a q h => (edge_bounds prefixEffect.wf.toArenaWF h.2).1)
          prefixExit copyClosed path lastStart,
        fun path => path.map id (fun _ _ _ h => Or.inr (Or.inl h))⟩
    obtain ⟨out, finished, result, closed, accepted⟩ :=
      reuse_last_contract build resources body mandatory last
        ⟨linkedWF, mandatoryFresh.2.1, mandatoryFresh.2.2.2⟩ mandatoryFresh mandatoryClosed rfl
        (by change arena.length ≤ copy.start ∧ copy.start < linked.length; omega)
        lastLanguage (by change linked.length + 1 ≤ _; omega) (by change linked.length + 1 ≤ _; omega)
        (by change edgeCount linked + 2 ≤ _; omega)
    have resultSize : out.states.length = linked.length + 1 := result.stateCost
    have resultCount : edgeCount out.states = edgeCount linked + 2 := result.edgeCost
    refine ⟨out, ?_, ⟨result.wf, by omega, by omega, ?_, result.fresh⟩, closed, ?_⟩
    · simp [unboundedRepeat, initialBuilt, tracked_last, builtPrefix, builtCopy, wired, mandatory, last, finished]
    · intro p older
      exact (result.frame p older).trans ((linkedFrame p older).trans
        ((copyEffect.frame p (by omega)).trans ((prefixEffect.frame p older).trans (init.frame p older))))
    · rw [accepted]
      change languageOf (RegionEdges linked arena.length) prefixCopy.start copy.accept * _ = _
      rw [mandatoryLanguage]
      change (meaning arena.length prefixCopy * meaning prefixCopy.states.length copy) * _ = _
      rw [copyLanguage]
      rw [prefixLanguage, initLanguage, one_mul, pow_succ]

namespace Controls

open RustNfaBuilderBoundedRepeat.Controls (seedArena limits)

abbrev litExpr := RustNfaBuilderBoundedRepeat.Controls.literal
abbrev epsExpr := RustNfaBuilderBoundedRepeat.Controls.nullable
abbrev emptyExpr := RustNfaBuilderBoundedRepeat.Controls.empty

def shape (output : Nfa) : Nat × Nat × Nat :=
  (output.states.length, output.start, output.accept)

theorem branch_sizes :
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena litExpr 0).map shape = some (6, 1, 3) ∧
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena litExpr 1).map shape = some (6, 1, 5) ∧
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena litExpr 2).map shape = some (8, 1, 7) :=
  by decide +kernel

theorem epsilon_and_empty_bodies :
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena epsExpr 1).map shape = some (6, 1, 5) ∧
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom limits seedArena emptyExpr 0).map shape = some (6, 1, 3) :=
  by decide +kernel

theorem exact_capacity :
    (unboundedRepeat RustNfaBuilderAtoms.buildAtom ⟨8, 8, 8⟩ seedArena litExpr 2).map shape = some (8, 1, 7) ∧
    unboundedRepeat RustNfaBuilderAtoms.buildAtom ⟨7, 8, 8⟩ seedArena litExpr 2 = none ∧
    unboundedRepeat RustNfaBuilderAtoms.buildAtom ⟨8, 7, 8⟩ seedArena litExpr 2 = none := by decide +kernel

def epsilonCycle : Edges := fun p a q => p = 1 ∧ a = none ∧ (q = 1 ∨ q = 2)

theorem epsilon_cycle_trace :
    EPath (StarEdges epsilonCycle 0 1 2 3) 0 [] 3 ∧
      [] ∈ KStar.kstar (languageOf epsilonCycle 1 2) := by
  have choose : StarEdges epsilonCycle 0 1 2 3 0 none 1 := Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  have cycle : StarEdges epsilonCycle 0 1 2 3 1 none 1 := Or.inl (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
  have advance : StarEdges epsilonCycle 0 1 2 3 1 none 2 := Or.inl (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)
  have back : StarEdges epsilonCycle 0 1 2 3 2 none 1 := Or.inl (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
  have stop : StarEdges epsilonCycle 0 1 2 3 2 none 3 := Or.inl (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
  exact ⟨.step none choose (.step none cycle (.step none advance
    (.step none back (.step none advance (EPath.single none stop))))), Language.nil_mem_kstar _⟩

end Controls

end RegexRel.RustNfaBuilderUnboundedRepeat
