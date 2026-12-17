module

public import RegexRel.RustNfaBuilderAtoms

@[expose] public section

namespace RegexRel.RustNfaBuilderLists

open RustNfaArena RustNfaBuilderPrimitives
open RustAstAdapter (Expr)
open PublicAst (concatLanguages unionLanguages)

abbrev Builder := Resources → Arena → Expr → Option Nfa

/-- The first child supplies the entry. Each link follows allocation of the
next child, and only its predecessor's exit gets a new edge. -/
def concatTail (build : Builder) (resources : Resources) : Nfa → List Expr → Option Nfa
  | prior, [] => some prior
  | prior, child :: rest => do
    let fragment ← build resources prior.states child
    let linked ← appendEpsilon resources fragment.states prior.accept fragment.start
    concatTail build resources ⟨linked, prior.start, fragment.accept⟩ rest

def concatChildren (build : Builder) (resources : Resources) (arena : Arena) :
    List Expr → Option Nfa
  | [] => RustNfaBuilderAtoms.build resources arena .epsilon
  | first :: rest => do
    let fragment ← build resources arena first
    concatTail build resources fragment rest

/-- The common entry and exit are allocated before any branch. Each branch
is allocated once, then the shared entry and branch exit are linked. -/
def altTail (build : Builder) (resources : Resources) : Nfa → List Expr → Option Nfa
  | shared, [] => some shared
  | shared, child :: rest => do
    let fragment ← build resources shared.states child
    let enter ← appendEpsilon resources fragment.states shared.start fragment.start
    let leave ← appendEpsilon resources enter fragment.accept shared.accept
    altTail build resources ⟨leave, shared.start, shared.accept⟩ rest

def altChildren (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) : Option Nfa := do
  let (entry, first) ← allocate resources arena
  let (exit, pair) ← allocate resources first
  altTail build resources ⟨pair, entry, exit⟩ children

def total (cost : Expr → Nat) (children : List Expr) : Nat := (children.map cost).sum

@[simp] theorem total_nil (cost : Expr → Nat) : total cost [] = 0 := rfl
@[simp] theorem total_cons (cost : Expr → Nat) (child : Expr) (rest : List Expr) :
    total cost (child :: rest) = cost child + total cost rest := rfl

def Frame (base : Nat) (before after : Arena) : Prop :=
  ∀ id < base, readState after id = readState before id

def Fresh (base : Nat) (output : Nfa) : Prop :=
  base ≤ output.start ∧ output.start < output.states.length ∧
  base ≤ output.accept ∧ output.accept < output.states.length

structure ChildResult (resources : Resources) (before : Arena) (output : Nfa)
    (states edges : Nat) : Prop where
  wf : NfaWF resources output
  stateCost : output.states.length = before.length + states
  edgeCost : edgeCount output.states = edgeCount before + edges
  frame : Frame before.length before output.states
  fresh : Fresh before.length output

/-- The recursive case will discharge this child interface. It promises an
actual successful builder call under the declared resource budget. -/
def ChildContract (build : Builder) (resources : Resources)
    (stateCost edgeCost : Expr → Nat) (eligible : Expr → Prop := fun _ => True) : Prop :=
  ∀ child, eligible child → ∀ before, ArenaWF resources before →
    before.length + stateCost child ≤ resources.stateSlots →
    before.length + stateCost child ≤ resources.wordMax →
    edgeCount before + edgeCost child ≤ resources.edgeSlots →
    ∃ fragment, build resources before child = some fragment ∧
      ChildResult resources before fragment (stateCost child) (edgeCost child)

/-- A checked epsilon write above the preserved prefix, with its exact edge charge. -/
theorem link_within (resources : Resources) (arena : Arena)
    (source target base : Nat) (wf : ArenaWF resources arena)
    (sourceValid : source < arena.length) (targetValid : target < arena.length)
    (sourceFresh : base ≤ source) (budget : edgeCount arena < resources.edgeSlots) :
    ∃ after, appendEpsilon resources arena source target = some after ∧
      ArenaWF resources after ∧ after.length = arena.length ∧
      edgeCount after = edgeCount arena + 1 ∧ Frame base arena after := by
  obtain ⟨linked, wf', size, _, frame⟩ :=
    epsilon_contract resources arena source target arena[source] wf
      (read_state_admitted arena source sourceValid) targetValid budget
  obtain ⟨_, _, _, _, _, count⟩ := epsilon_effect linked
  exact ⟨_, linked, wf', size, count, fun id earlier => frame id (by omega)⟩

structure TailResult (resources : Resources) (base : Nat) (before output : Nfa)
    (stateGrowth edgeGrowth : Nat) : Prop where
  wf : NfaWF resources output
  stateCost : output.states.length = before.states.length + stateGrowth
  edgeCost : edgeCount output.states = edgeCount before.states + edgeGrowth
  frame : Frame base before.states output.states
  fresh : Fresh base output
  entry : output.start = before.start

def edgeAt (arena : Arena) (p : Nat) (label : Option Scalar) (q : Nat) : Prop :=
  ∃ stored, readState arena p = some stored ∧ match label with
    | none => q ∈ stored.epsilon
    | some scalar => ∃ entry ∈ stored.transitions, entry.target = q ∧
        ∃ interval ∈ entry.label.val, interval.lo ≤ scalar.val ∧ scalar.val ≤ interval.hi

theorem edge_frame {left right : Arena} {p q : Nat} {label : Option Scalar}
    (observed : readState left p = readState right p) :
    edgeAt left p label q ↔ edgeAt right p label q := by
  simp only [edgeAt, observed]

theorem link_edges {resources : Resources} {arena linked : Arena} {origin target : Nat}
    (wire : appendEpsilon resources arena origin target = some linked)
    (p q : Nat) (label : Option Scalar) :
    edgeAt linked p label q ↔ edgeAt arena p label q ∨ (p = origin ∧ label = none ∧ q = target) := by
  obtain ⟨old, read, _, changed, _, _⟩ := epsilon_effect wire
  by_cases source : p = origin
  · subst p
    have hfrom : origin < arena.length := by
      have h := List.getElem?_eq_some_iff.mp (show arena[origin]? = some old from read)
      exact h.1
    have newRead : readState linked origin = some {old with epsilon := old.epsilon ++ [target]} := by
      rw [changed]
      exact List.getElem?_set_self hfrom
    cases label <;> simp [edgeAt, read, newRead]
  · have frame : readState linked p = readState arena p := by
      rw [changed]
      exact List.getElem?_set_ne (fun equal => source equal.symm)
    rw [edge_frame frame]
    simp [source]

abbrev Edges := Nat → Option Scalar → Nat → Prop

def ConcatEdges (left right : Edges) (exit entry : Nat) : Edges :=
  fun p label q => left p label q ∨ right p label q ∨ (p = exit ∧ label = none ∧ q = entry)

theorem concat_path_cut {left right : Edges} {cut exit entry begin final : Nat}
    (leftSide : ∀ p a q, left p a q → p < cut ∧ q < cut)
    (rightSide : ∀ p a q, right p a q → cut ≤ p ∧ cut ≤ q)
    (exitLeft : exit < cut) (entryRight : cut ≤ entry) (beginLeft : begin < cut)
    (finalRight : cut ≤ final) (word : List Scalar) :
    EPath (ConcatEdges left right exit entry) begin word final ↔
      ∃ l r, word = l ++ r ∧ EPath left begin l exit ∧ EPath right entry r final := by
  have noBack {p stop : Nat} {w : List Scalar}
      (path : EPath (ConcatEdges left right exit entry) p w stop) :
      cut ≤ p → EPath right p w stop := by
    induction path with
    | refl q => exact fun _ => .refl _
    | @step p q r a word edge tail ih =>
      intro source
      rcases edge with prior | later | bridge
      · have := (leftSide p a q prior).1
        omega
      · exact .step a later (ih (rightSide p a q later).2)
      · have := bridge.1
        omega
  constructor
  · intro path
    induction path with
    | refl q => omega
    | @step p q r a word edge tail ih =>
      rcases edge with prior | later | bridge
      · obtain ⟨first, last, split, before, after⟩ := ih (leftSide p a q prior).2 finalRight
        exact ⟨a.toList ++ first, last, by rw [split, List.append_assoc], .step a prior before, after⟩
      · have := (rightSide p a q later).1
        omega
      · obtain ⟨rfl, rfl, rfl⟩ := bridge
        exact ⟨[], word, rfl, .refl _, noBack tail entryRight⟩
  · rintro ⟨l, r, rfl, leftPath, rightPath⟩
    have first := leftPath.map (other := ConcatEdges left right exit entry) id
      (fun _ _ _ edge => Or.inl edge)
    have last := rightPath.map (other := ConcatEdges left right exit entry) id
      (fun _ _ _ edge => Or.inr (Or.inl edge))
    have bridge : ConcatEdges left right exit entry exit none entry :=
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    exact first.append (.step none bridge last)

def RegionEdges (arena : Arena) (base : Nat) : Edges :=
  fun p a q => base ≤ p ∧ edgeAt arena p a q

def Isolated (arena : Arena) (base : Nat) : Prop :=
  ∀ p a q, RegionEdges arena base p a q → base ≤ q

theorem edge_bounds {resources : Resources} {arena : Arena} {p q : Nat} {label : Option Scalar}
    (wf : ArenaWF resources arena) (edge : edgeAt arena p label q) :
    p < arena.length ∧ q < arena.length := by
  obtain ⟨state, read, found⟩ := edge
  have position := List.getElem?_eq_some_iff.mp (show arena[p]? = some state from read)
  have member : state ∈ arena := List.mem_of_getElem? read
  refine ⟨position.1, ?_⟩
  cases label with
  | none => exact wf.epsilonTargets state member q found
  | some value =>
    obtain ⟨entry, active, same, _⟩ := found
    exact same ▸ wf.labeledTargets state member entry active

/-- Numeric allocation really realizes the disjoint sum with the single
epsilon bridge. No path through the older prefix is part of the result. -/
theorem concat_pair_edges {resources : Resources} {base : Nat}
    {prior : Nfa} {fragment : Nfa} {linked : Arena}
    (priorWF : NfaWF resources prior)
    (priorClosed : Isolated prior.states base)
    (childClosed : Isolated fragment.states prior.states.length)
    (priorExit : base ≤ prior.accept) (childEntry : prior.states.length ≤ fragment.start)
    (frame : Frame prior.states.length prior.states fragment.states)
    (wired : appendEpsilon resources fragment.states prior.accept fragment.start = some linked) :
    Isolated linked base ∧
      RegionEdges linked base =
        ConcatEdges (RegionEdges prior.states base) (RegionEdges fragment.states prior.states.length)
          prior.accept fragment.start := by
  have baseBound : base ≤ prior.states.length := by have := priorWF.acceptValid; omega
  have exactEdges : RegionEdges linked base =
      ConcatEdges (RegionEdges prior.states base) (RegionEdges fragment.states prior.states.length)
        prior.accept fragment.start := by
    funext p a q
    apply propext
    constructor
    · rintro ⟨inBase, edge⟩
      rcases (link_edges wired p q a).mp edge with existing | bridge
      · by_cases before : p < prior.states.length
        · exact Or.inl ⟨inBase, (edge_frame (frame p before)).mp existing⟩
        · exact Or.inr (Or.inl ⟨by omega, existing⟩)
      · exact Or.inr (Or.inr bridge)
    · intro edge
      rcases edge with ⟨source, existing⟩ | ⟨source, existing⟩ | bridge
      · refine ⟨source, (link_edges wired p q a).mpr (Or.inl ?_)⟩
        exact (edge_frame (frame p (edge_bounds priorWF.toArenaWF existing).1)).mpr existing
      · exact ⟨baseBound.trans source, (link_edges wired p q a).mpr (Or.inl existing)⟩
      · exact ⟨bridge.1.symm ▸ priorExit, (link_edges wired p q a).mpr (Or.inr bridge)⟩
  refine ⟨?_, exactEdges⟩
  intro p a q edge
  rw [exactEdges] at edge
  rcases edge with priorEdge | childEdge | bridge
  · exact priorClosed p a q priorEdge
  · exact baseBound.trans (childClosed p a q childEdge)
  · exact bridge.2.2.symm ▸ baseBound.trans childEntry

def languageOf (edges : Edges) (entry exit : Nat) : Language Scalar :=
  {word | EPath edges entry word exit}

theorem concat_pair_language {resources : Resources} {base : Nat}
    {prior : Nfa} {fragment : Nfa} {linked : Arena}
    (priorWF : NfaWF resources prior)
    (priorClosed : Isolated prior.states base)
    (childClosed : Isolated fragment.states prior.states.length)
    (priorExit : base ≤ prior.accept)
    (childFresh : Fresh prior.states.length fragment)
    (frame : Frame prior.states.length prior.states fragment.states)
    (wired : appendEpsilon resources fragment.states prior.accept fragment.start = some linked) :
    Isolated linked base ∧ languageOf (RegionEdges linked base) prior.start fragment.accept =
      languageOf (RegionEdges prior.states base) prior.start prior.accept *
        languageOf (RegionEdges fragment.states prior.states.length) fragment.start fragment.accept := by
  obtain ⟨closed, exactEdges⟩ := concat_pair_edges priorWF priorClosed childClosed
    priorExit childFresh.1 frame wired
  refine ⟨closed, ?_⟩
  ext word
  rw [exactEdges, Language.mem_mul]
  change EPath _ prior.start word fragment.accept ↔ _
  rw [concat_path_cut
    (fun p a q edge => edge_bounds priorWF.toArenaWF edge.2)
    (fun p a q edge => ⟨edge.1, childClosed p a q edge⟩)
    priorWF.acceptValid childFresh.1 priorWF.startValid childFresh.2.2.1]
  constructor
  · rintro ⟨l, r, same, before, after⟩
    exact ⟨l, before, r, after, same.symm⟩
  · rintro ⟨l, before, r, after, same⟩
    exact ⟨l, r, same.symm, before, after⟩

def DistinctBoundary (arena : Arena) (base entry exit : Nat) : Prop :=
  entry ≠ exit ∧ (∀ p a, ¬ RegionEdges arena base p a entry) ∧
    (∀ a q, ¬ RegionEdges arena base exit a q)

def AltEdges (old child : Edges) (entry exit childEntry childExit : Nat) : Edges :=
  fun p a q => old p a q ∨ child p a q ∨
    (p = entry ∧ a = none ∧ q = childEntry) ∨ (p = childExit ∧ a = none ∧ q = exit)

theorem alt_path_choice {old child : Edges} {cut entry exit childEntry childExit : Nat}
    (oldSide : ∀ p a q, old p a q → p < cut ∧ q < cut)
    (childSide : ∀ p a q, child p a q → cut ≤ p ∧ cut ≤ q)
    (entryOld : entry < cut) (exitOld : exit < cut)
    (entryNew : cut ≤ childEntry) (exitNew : cut ≤ childExit)
    (different : entry ≠ exit) (noReentry : ∀ p a, ¬ old p a entry)
    (sink : ∀ a q, ¬ old exit a q) (word : List Scalar) :
    EPath (AltEdges old child entry exit childEntry childExit) entry word exit ↔
      EPath old entry word exit ∨ EPath child childEntry word childExit := by
  let edges := AltEdges old child entry exit childEntry childExit
  have endSink (a : Option Scalar) (q : Nat) : ¬ edges exit a q := by
    intro edge
    rcases edge with oldEdge | childEdge | enter | leave
    · exact sink a q oldEdge
    · have := (childSide _ _ _ childEdge).1
      omega
    · exact different enter.1.symm
    · have := leave.1
      omega
  have stayOld {p q : Nat} {w : List Scalar} (path : EPath edges p w q) :
      p < cut → p ≠ entry → EPath old p w q := by
    induction path with
    | refl v => exact fun _ _ => .refl v
    | @step p q r a word edge tail ih =>
      intro previous noStart
      rcases edge with oldEdge | childEdge | entered | left
      · exact .step a oldEdge (ih (oldSide _ _ _ oldEdge).2
          (fun same => noReentry p a (same ▸ oldEdge)))
      · have := (childSide _ _ _ childEdge).1
        omega
      · exact False.elim (noStart entered.1)
      · have := left.1
        omega
  have leaveChild {p q : Nat} {w : List Scalar} (path : EPath edges p w q) :
      cut ≤ p → q = exit → EPath child p w childExit := by
    induction path with
    | refl v => omega
    | @step p q r a word edge tail ih =>
      intro inChild reachedExit
      rcases edge with oldEdge | childEdge | entered | left
      · have := (oldSide _ _ _ oldEdge).1
        omega
      · exact .step a childEdge (ih (childSide _ _ _ childEdge).2 reachedExit)
      · have := entered.1
        omega
      · obtain ⟨rfl, rfl, rfl⟩ := left
        cases tail with
        | refl => exact .refl _
        | step label outgoing _ => exact False.elim (endSink _ _ outgoing)
  constructor
  · intro path
    cases path with
    | refl => exact False.elim (different rfl)
    | @step p q r a w edge tail =>
      rcases edge with oldEdge | childEdge | entered | left
      · exact Or.inl (.step a oldEdge (stayOld tail (oldSide _ _ _ oldEdge).2
          (fun same => noReentry entry a (same ▸ oldEdge))))
      · have := (childSide _ _ _ childEdge).1
        omega
      · obtain ⟨_, rfl, rfl⟩ := entered
        exact Or.inr (leaveChild tail entryNew rfl)
      · have := left.1
        omega
  · intro chosen
    rcases chosen with before | after
    · exact before.map (other := edges) id (fun _ _ _ edge => Or.inl edge)
    · have inside := after.map (other := edges) id (fun _ _ _ edge => Or.inr (Or.inl edge))
      have enters : edges entry none childEntry := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have leaves : edges childExit none exit := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      simpa using EPath.step none enters (inside.append (EPath.single none leaves))

theorem alt_pair_language {resources : Resources} {base : Nat}
    {shared child : Nfa} {enter leave : Arena}
    (sharedWF : NfaWF resources shared) (fresh : Fresh base shared)
    (childFresh : Fresh shared.states.length child)
    (oldClosed : Isolated shared.states base) (branchClosed : Isolated child.states shared.states.length)
    (boundary : DistinctBoundary shared.states base shared.start shared.accept)
    (frame : Frame shared.states.length shared.states child.states)
    (entered : appendEpsilon resources child.states shared.start child.start = some enter)
    (left : appendEpsilon resources enter child.accept shared.accept = some leave) :
    Isolated leave base ∧ DistinctBoundary leave base shared.start shared.accept ∧
      languageOf (RegionEdges leave base) shared.start shared.accept =
        languageOf (RegionEdges shared.states base) shared.start shared.accept +
          languageOf (RegionEdges child.states shared.states.length) child.start child.accept := by
  have oldSide (p : Nat) (a : Option Scalar) (q : Nat)
      (edge : RegionEdges shared.states base p a q) :
      p < shared.states.length ∧ q < shared.states.length :=
    edge_bounds sharedWF.toArenaWF edge.2
  have branchSide (p : Nat) (a : Option Scalar) (q : Nat)
      (edge : RegionEdges child.states shared.states.length p a q) :
      shared.states.length ≤ p ∧ shared.states.length ≤ q :=
    ⟨edge.1, branchClosed p a q edge⟩
  have baseBound : base ≤ shared.states.length := by
    have := fresh.1
    have := sharedWF.startValid
    omega
  have support : RegionEdges leave base =
      AltEdges (RegionEdges shared.states base) (RegionEdges child.states shared.states.length)
        shared.start shared.accept child.start child.accept := by
    funext p a q
    apply propext
    constructor
    · rintro ⟨inBase, edge⟩
      rcases (link_edges left p q a).mp edge with prior | new
      · rcases (link_edges entered p q a).mp prior with untouched | bridge
        · by_cases before : p < shared.states.length
          · exact Or.inl ⟨inBase, (edge_frame (frame p before)).mp untouched⟩
          · exact Or.inr (Or.inl ⟨by omega, untouched⟩)
        · exact Or.inr (Or.inr (Or.inl bridge))
      · exact Or.inr (Or.inr (Or.inr new))
    · intro edge
      rcases edge with oldEdge | childEdge | enterEdge | leaveEdge
      · have retained := (edge_frame (frame p (oldSide p a q oldEdge).1)).mpr oldEdge.2
        exact ⟨oldEdge.1, (link_edges left p q a).mpr (Or.inl
          ((link_edges entered p q a).mpr (Or.inl retained)))⟩
      · exact ⟨baseBound.trans childEdge.1, (link_edges left p q a).mpr (Or.inl
          ((link_edges entered p q a).mpr (Or.inl childEdge.2)))⟩
      · exact ⟨enterEdge.1.symm ▸ fresh.1, (link_edges left p q a).mpr (Or.inl
          ((link_edges entered p q a).mpr (Or.inr enterEdge)))⟩
      · exact ⟨leaveEdge.1.symm ▸ baseBound.trans childFresh.2.2.1,
          (link_edges left p q a).mpr (Or.inr leaveEdge)⟩
  refine ⟨?_, ⟨boundary.1, ?_, ?_⟩, ?_⟩
  · intro p a q edge
    rw [support] at edge
    rcases edge with oldEdge | childEdge | enterEdge | leaveEdge
    · exact oldClosed p a q oldEdge
    · exact baseBound.trans (branchClosed p a q childEdge)
    · exact enterEdge.2.2.symm ▸ baseBound.trans childFresh.1
    · exact leaveEdge.2.2.symm ▸ fresh.2.2.1
  · intro p a edge
    rw [support] at edge
    rcases edge with oldEdge | childEdge | enterEdge | leaveEdge
    · exact boundary.2.1 p a oldEdge
    · have := (branchSide _ _ _ childEdge).2
      have := sharedWF.startValid
      omega
    · have := enterEdge.2.2
      have := sharedWF.startValid
      have := childFresh.1
      omega
    · exact boundary.1 leaveEdge.2.2
  · intro a q edge
    rw [support] at edge
    rcases edge with oldEdge | childEdge | enterEdge | leaveEdge
    · exact boundary.2.2 a q oldEdge
    · have := (branchSide _ _ _ childEdge).1
      have := sharedWF.acceptValid
      omega
    · exact boundary.1 enterEdge.1.symm
    · have := leaveEdge.1
      have := childFresh.2.2.1
      have := sharedWF.acceptValid
      omega
  · ext word
    rw [support]
    exact alt_path_choice oldSide branchSide sharedWF.startValid sharedWF.acceptValid
      childFresh.1 childFresh.2.2.1 boundary.1 boundary.2.1 boundary.2.2 word

open RustNfaBuilderAtoms (Kind entryState AdmittedLabel)

theorem atom_region_edges (kind : Kind) (arena : Arena) :
    RegionEdges (arena ++ [entryState kind (arena.length + 1), blank]) arena.length =
      fun p label q => p = arena.length ∧ q = arena.length + 1 ∧ AdmittedLabel kind label := by
  funext p label q
  apply propext
  by_cases atEntry : p = arena.length
  · subst p
    have read : readState (arena ++ [entryState kind (arena.length + 1), blank]) arena.length =
        some (entryState kind (arena.length + 1)) := by simp [readState]
    cases label with
    | none =>
      simpa [RegionEdges, edgeAt, read] using
        RustNfaBuilderAtoms.stored_entry_edge kind (arena.length + 1) q none
    | some scalar =>
      simpa [RegionEdges, edgeAt, read] using
        RustNfaBuilderAtoms.stored_entry_edge kind (arena.length + 1) q (some scalar)
  · simp only [atEntry, false_and, iff_false]
    rintro ⟨inBase, stored, read, found⟩
    change (arena ++ [entryState kind (arena.length + 1), blank])[p]? = some stored at read
    rw [List.getElem?_append_right inBase] at read
    by_cases atExit : p = arena.length + 1
    · have index : p - arena.length = 1 := by omega
      have same : blank = stored := by simpa [index] using read
      subst stored
      cases label <;> simp [blank] at found
    · have beyond : 2 ≤ p - arena.length := by omega
      have noRead : [entryState kind (arena.length + 1), blank][p - arena.length]? = none :=
        List.getElem?_eq_none (by simpa using beyond)
      simp [noRead] at read

private theorem path_front {edges : Edges} {p q : Nat} {word : List Scalar}
    (path : EPath edges p word q) :
    (p = q ∧ word = []) ∨ ∃ label next tail, edges p label next ∧
      EPath edges next tail q ∧ word = label.toList ++ tail := by
  cases path with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step label edge tail => exact Or.inr ⟨label, _, _, edge, tail, rfl⟩

theorem atom_region_language (kind : Kind) (arena : Arena) :
    let output := arena ++ [entryState kind (arena.length + 1), blank]
    Isolated output arena.length ∧
    DistinctBoundary output arena.length arena.length (arena.length + 1) ∧
    languageOf (RegionEdges output arena.length) arena.length (arena.length + 1) =
      {word | ∃ label, word = label.toList ∧ AdmittedLabel kind label} := by
  dsimp only
  unfold DistinctBoundary Isolated
  rw [atom_region_edges]
  refine ⟨?_, ⟨by omega, ?_, ?_⟩, ?_⟩
  · rintro p a q ⟨_, rfl, _⟩; omega
  · intro p a h
    have := h.2.1
    omega
  · intro a q h
    have := h.1
    omega
  · ext word
    constructor
    · intro path
      rcases path_front path with ⟨same, _⟩ | ⟨label, _, tail, edge, rest, same⟩
      · omega
      · obtain ⟨_, rfl, allowed⟩ := edge
        rcases path_front rest with ⟨_, rfl⟩ | ⟨next, _, _, impossible, _, _⟩
        · exact ⟨label, by simpa using same, allowed⟩
        · have := impossible.1
          omega
    · rintro ⟨label, rfl, allowed⟩
      exact EPath.single label ⟨rfl, rfl, allowed⟩

def meaning (base : Nat) (nfa : Nfa) : Language Scalar :=
  languageOf (RegionEdges nfa.states base) nfa.start nfa.accept

def ChildLanguage (build : Builder) (resources : Resources) (eligible : Expr → Prop := fun _ => True) : Prop :=
  ∀ expr, eligible expr → ∀ arena nfa, build resources arena expr = some nfa →
    Isolated nfa.states arena.length ∧ meaning arena.length nfa = Expr.denote expr

theorem concat_tail_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (children : List Expr)
    (childContract : ChildContract build resources states edges (· ∈ children))
    (childLanguage : ChildLanguage build resources (· ∈ children))
    (base : Nat) (prior : Nfa) (wf : NfaWF resources prior) (fresh : Fresh base prior)
    (isolated : Isolated prior.states base)
    (stateRoom : prior.states.length + total states children ≤ resources.stateSlots)
    (wordRoom : prior.states.length + total states children ≤ resources.wordMax)
    (edgeRoom : edgeCount prior.states + total edges children + children.length ≤ resources.edgeSlots) :
    ∃ output, concatTail build resources prior children = some output ∧
      TailResult resources base prior output (total states children) (total edges children + children.length) ∧
      Isolated output.states base ∧
      meaning base output = meaning base prior * concatLanguages (children.map Expr.denote) := by
  induction children generalizing prior with
  | nil =>
    refine ⟨prior, rfl, ⟨wf, by simp, by simp, ?_, fresh, rfl⟩, isolated, ?_⟩
    · intro id _
      rfl
    · simp [concatLanguages]
  | cons child rest ih =>
    simp only [total_cons, List.length_cons] at *
    obtain ⟨fragment, built, details⟩ := childContract child (List.mem_cons_self ..) prior.states wf.toArenaWF
      (by omega) (by omega) (by omega)
    have size := details.stateCost
    have count := details.edgeCost
    obtain ⟨linked, wire, linkWF, linkSize, linkCount, linkFrame⟩ :=
      link_within resources fragment.states prior.accept fragment.start base details.wf.toArenaWF
        (by have := fresh.2.2.2; omega) details.fresh.2.1 fresh.2.2.1 (by omega)
    let next : Nfa := ⟨linked, prior.start, fragment.accept⟩
    have nextFresh : Fresh base next := by
      obtain ⟨entryBase, entryValid, exitBase, exitValid⟩ := fresh
      obtain ⟨_, _, childExitBase, childExitValid⟩ := details.fresh
      refine ⟨entryBase, ?_, ?_, ?_⟩
      · change prior.start < linked.length
        omega
      · change base ≤ fragment.accept
        omega
      · change fragment.accept < linked.length
        omega
    have nextWF : NfaWF resources next := ⟨linkWF, nextFresh.2.1, nextFresh.2.2.2⟩
    obtain ⟨childClosed, childMeaning⟩ := childLanguage child (List.mem_cons_self ..) prior.states fragment built
    obtain ⟨nextClosed, resultMeaning⟩ := concat_pair_language wf isolated childClosed fresh.2.2.1
      details.fresh details.frame wire
    obtain ⟨out, later, post, closed, means⟩ := ih (fun e h => childContract e (List.mem_cons_of_mem _ h))
      (fun e h => childLanguage e (List.mem_cons_of_mem _ h)) next nextWF nextFresh nextClosed
      (by change linked.length + _ ≤ _; omega)
      (by change linked.length + _ ≤ _; omega)
      (by change edgeCount linked + total edges rest + rest.length ≤ resources.edgeSlots; omega)
    refine ⟨out, ?_, ⟨post.wf, ?_, ?_, ?_, post.fresh, post.entry⟩, closed, ?_⟩
    · simp [concatTail, built, wire, next] at later ⊢
      exact later
    · have totalSize := post.stateCost
      change out.states.length = linked.length + _ at totalSize
      omega
    · have totalCount := post.edgeCost
      change edgeCount out.states = edgeCount linked + _ at totalCount
      omega
    · intro id before
      exact (post.frame id before).trans
        ((linkFrame id before).trans (details.frame id (by have := fresh.1; have := fresh.2.1; omega)))
    · change meaning base next = meaning base prior * meaning prior.states.length fragment at resultMeaning
      rw [means, resultMeaning, childMeaning, mul_assoc]
      rfl

theorem alt_tail_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (children : List Expr)
    (childContract : ChildContract build resources states edges (· ∈ children))
    (childLanguage : ChildLanguage build resources (· ∈ children))
    (base : Nat) (shared : Nfa) (wf : NfaWF resources shared) (fresh : Fresh base shared)
    (isolated : Isolated shared.states base)
    (boundary : DistinctBoundary shared.states base shared.start shared.accept)
    (stateRoom : shared.states.length + total states children ≤ resources.stateSlots)
    (wordRoom : shared.states.length + total states children ≤ resources.wordMax)
    (edgeRoom : edgeCount shared.states + total edges children + 2 * children.length ≤ resources.edgeSlots) :
    ∃ output, altTail build resources shared children = some output ∧
      TailResult resources base shared output (total states children)
        (total edges children + 2 * children.length) ∧ output.accept = shared.accept ∧
      Isolated output.states base ∧ DistinctBoundary output.states base output.start output.accept ∧
      meaning base output = meaning base shared + unionLanguages (children.map Expr.denote) := by
  induction children generalizing shared with
  | nil =>
    refine ⟨shared, rfl, ⟨wf, by simp, by simp, ?_, fresh, rfl⟩, rfl, isolated, boundary, ?_⟩
    · intro id _
      rfl
    · simp [unionLanguages]
  | cons child rest ih =>
    simp only [total_cons, List.length_cons] at *
    obtain ⟨fragment, built, details⟩ := childContract child (List.mem_cons_self ..) shared.states wf.toArenaWF
      (by omega) (by omega) (by omega)
    have size := details.stateCost
    have count := details.edgeCost
    obtain ⟨enter, entrance, enterWF, enterSize, enterCount, enterFrame⟩ :=
      link_within resources fragment.states shared.start fragment.start base details.wf.toArenaWF
        (by have := fresh.2.1; omega) details.fresh.2.1 fresh.1 (by omega)
    obtain ⟨leave, departure, leaveWF, leaveSize, leaveCount, leaveFrame⟩ :=
      link_within resources enter fragment.accept shared.accept base enterWF
        (by have := details.fresh.2.2.2; omega)
        (by have := fresh.2.2.2; omega)
        (by have := details.fresh.2.2.1; have := fresh.1; have := fresh.2.1; omega) (by omega)
    let next : Nfa := ⟨leave, shared.start, shared.accept⟩
    have nextFresh : Fresh base next := by
      obtain ⟨entryBase, entryValid, exitBase, exitValid⟩ := fresh
      refine ⟨entryBase, ?_, exitBase, ?_⟩
      · change shared.start < leave.length
        omega
      · change shared.accept < leave.length
        omega
    have nextWF : NfaWF resources next := ⟨leaveWF, nextFresh.2.1, nextFresh.2.2.2⟩
    obtain ⟨childClosed, childMeaning⟩ := childLanguage child (List.mem_cons_self ..) shared.states fragment built
    obtain ⟨nextClosed, nextBoundary, resultMeaning⟩ := alt_pair_language wf fresh details.fresh
      isolated childClosed boundary details.frame entrance departure
    obtain ⟨out, later, post, accept, closed, frameBoundary, means⟩ :=
      ih (fun e h => childContract e (List.mem_cons_of_mem _ h))
        (fun e h => childLanguage e (List.mem_cons_of_mem _ h)) next nextWF nextFresh nextClosed nextBoundary
      (by change leave.length + _ ≤ _; omega)
      (by change leave.length + _ ≤ _; omega)
      (by change edgeCount leave + total edges rest + 2 * rest.length ≤ resources.edgeSlots; omega)
    refine ⟨out, ?_, ⟨post.wf, ?_, ?_, ?_, post.fresh, post.entry⟩, accept, closed, frameBoundary, ?_⟩
    · simp [altTail, built, entrance, departure, next] at later ⊢
      exact later
    · have totalSize := post.stateCost
      change out.states.length = leave.length + _ at totalSize
      omega
    · have totalCount := post.edgeCost
      change edgeCount out.states = edgeCount leave + _ at totalCount
      omega
    · intro id before
      exact (post.frame id before).trans ((leaveFrame id before).trans ((enterFrame id before).trans
        (details.frame id (by have := fresh.1; have := fresh.2.1; omega))))
    · change meaning base next = meaning base shared + meaning shared.states.length fragment at resultMeaning
      rw [means, resultMeaning, childMeaning, add_assoc]
      rfl

def concatStateCost (states : Expr → Nat) : List Expr → Nat
  | [] => 2
  | first :: rest => states first + total states rest

def concatEdgeCost (edges : Expr → Nat) : List Expr → Nat
  | [] => 1
  | first :: rest => edges first + total edges rest + rest.length

theorem concat_children_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (children : List Expr)
    (childContract : ChildContract build resources states edges (· ∈ children))
    (childLanguage : ChildLanguage build resources (· ∈ children)) (arena : Arena)
    (wf : ArenaWF resources arena)
    (stateRoom : arena.length + concatStateCost states children ≤ resources.stateSlots)
    (wordRoom : arena.length + concatStateCost states children ≤ resources.wordMax)
    (edgeRoom : edgeCount arena + concatEdgeCost edges children ≤ resources.edgeSlots) :
    ∃ output, concatChildren build resources arena children = some output ∧
      ChildResult resources arena output (concatStateCost states children) (concatEdgeCost edges children) ∧
      Isolated output.states arena.length ∧ meaning arena.length output = concatLanguages (children.map Expr.denote) := by
  cases children with
  | nil =>
    have room : edgeCount arena < resources.edgeSlots := edgeRoom
    obtain ⟨built, certified, frame⟩ :=
      RustNfaBuilderAtoms.build_contract resources arena .epsilon wf stateRoom wordRoom
        (fun _ => room) rfl
    obtain ⟨isolated, _, language⟩ := atom_region_language .epsilon arena
    refine ⟨_, built, ⟨certified, ?_, ?_, frame, ?_⟩, isolated, ?_⟩
    · simp [concatStateCost]
    · simp [edgeCount, concatEdgeCost, RustNfaBuilderAtoms.entryState, blank]
    · simp [Fresh]
    · change languageOf _ _ _ = 1
      rw [language]
      ext word
      rw [Language.mem_one]
      constructor
      · rintro ⟨label, rfl, allowed⟩
        cases label with
        | none => rfl
        | some scalar => cases allowed
      · intro equal
        exact ⟨none, equal, trivial⟩
  | cons first rest =>
    simp only [concatStateCost, concatEdgeCost] at *
    obtain ⟨fragment, built, details⟩ := childContract first (List.mem_cons_self ..) arena wf (by omega) (by omega) (by omega)
    have size := details.stateCost
    have count := details.edgeCost
    obtain ⟨isolated, language⟩ := childLanguage first (List.mem_cons_self ..) arena fragment built
    obtain ⟨output, later, post, closed, exactLanguage⟩ := concat_tail_contract build resources states edges
      rest (fun e h => childContract e (List.mem_cons_of_mem _ h))
      (fun e h => childLanguage e (List.mem_cons_of_mem _ h)) arena.length fragment details.wf details.fresh isolated
      (by omega) (by omega) (by omega)
    refine ⟨output, ?_, ⟨post.wf, ?_, ?_, ?_, post.fresh⟩, closed, ?_⟩
    · simp [concatChildren, built, later]
    · have := post.stateCost
      omega
    · have := post.edgeCost
      omega
    · exact fun id earlier => (post.frame id earlier).trans (details.frame id earlier)
    · rw [exactLanguage, language]
      rfl

theorem alt_children_contract (build : Builder) (resources : Resources) (states edges : Expr → Nat)
    (children : List Expr)
    (childContract : ChildContract build resources states edges (· ∈ children))
    (childLanguage : ChildLanguage build resources (· ∈ children)) (arena : Arena)
    (wf : ArenaWF resources arena) (stateRoom : arena.length + (2 + total states children) ≤ resources.stateSlots)
    (wordRoom : arena.length + (2 + total states children) ≤ resources.wordMax)
    (edgeRoom : edgeCount arena + (total edges children + 2 * children.length) ≤ resources.edgeSlots) :
    ∃ output, altChildren build resources arena children = some output ∧
      ChildResult resources arena output (2 + total states children) (total edges children + 2 * children.length) ∧
      output.start = arena.length ∧ output.accept = arena.length + 1 ∧
      Isolated output.states arena.length ∧ DistinctBoundary output.states arena.length output.start output.accept ∧
      meaning arena.length output = unionLanguages (children.map Expr.denote) := by
  obtain ⟨first, firstWF, _, _⟩ := allocate_contract resources arena wf (by omega) (by omega)
  have lenOne : (arena ++ [blank]).length = arena.length + 1 := by simp
  obtain ⟨second, secondWF, _, _⟩ := allocate_contract resources (arena ++ [blank]) firstWF
    (by omega) (by omega)
  let pair : Arena := (arena ++ [blank]) ++ [blank]
  let shared : Nfa := ⟨pair, arena.length, arena.length + 1⟩
  have size : pair.length = arena.length + 2 := by simp [pair]
  have count : edgeCount pair = edgeCount arena := by simp [pair, edgeCount, blank]
  have fresh : Fresh arena.length shared := by
    change arena.length ≤ arena.length ∧ arena.length < pair.length ∧
      arena.length ≤ arena.length + 1 ∧ arena.length + 1 < pair.length
    omega
  have sharedWF : NfaWF resources shared := ⟨secondWF, fresh.2.1, fresh.2.2.2⟩
  obtain ⟨isolated, boundary, semantics⟩ := atom_region_language .disconnected arena
  have asAtom : pair = arena ++ [entryState .disconnected (arena.length + 1), blank] := by
    simp [pair, List.append_assoc, entryState]
  rw [← asAtom] at isolated boundary semantics
  have sharedLanguage : meaning arena.length shared = 0 := by
    change languageOf (RegionEdges pair arena.length) arena.length (arena.length + 1) = 0
    rw [semantics]
    ext word
    constructor
    · rintro ⟨label, _, allowed⟩
      cases label <;> cases allowed
    · intro absent
      exact False.elim (Language.notMem_zero word absent)
  obtain ⟨output, compiled, post, exit, closed, retained, meaning⟩ :=
    alt_tail_contract build resources states edges children childContract childLanguage
    arena.length shared sharedWF fresh isolated boundary
    (by change pair.length + total states children ≤ _; omega)
    (by change pair.length + total states children ≤ _; omega)
    (by change edgeCount pair + total edges children + 2 * children.length ≤ _; omega)
  refine ⟨output, ?_, ⟨post.wf, ?_, ?_, ?_, post.fresh⟩, post.entry, exit, closed, retained, ?_⟩
  · simp [altChildren, first, second, lenOne, pair, shared] at compiled ⊢
    exact compiled
  · have h := post.stateCost
    change output.states.length = pair.length + total states children at h
    omega
  · have h := post.edgeCost
    change edgeCount output.states = edgeCount pair + _ at h
    omega
  · intro id earlier
    exact (post.frame id earlier).trans
      ((fresh_region_frame (arena ++ [blank]) [blank] id (by omega)).trans
        (fresh_region_frame arena [blank] id earlier))
  · rw [meaning, sharedLanguage, zero_add]

namespace Controls

def limits : Resources := ⟨12, 12, 2 ^ 64 - 1⟩
def letter := RustNfaBuilderAtoms.Controls.letter
def span := RustNfaBuilderAtoms.Controls.span
def atom : Expr := .literal letter span
def epsilon : Expr := .empty span
def disconnected : Expr := .alt [] span
def seedArena : Arena := [⟨[0], []⟩]

theorem empty_concat : (concatChildren RustNfaBuilderAtoms.buildAtom limits seedArena []).map
    (fun out => (out.start, out.accept, out.states.length, edgeCount out.states)) =
      some (1, 2, 3, 2) := by decide +kernel

theorem one_concat : concatChildren RustNfaBuilderAtoms.buildAtom limits seedArena [atom] =
    RustNfaBuilderAtoms.buildAtom limits seedArena atom := by decide +kernel

theorem nullable_many : (concatChildren RustNfaBuilderAtoms.buildAtom limits seedArena
    [epsilon, atom, epsilon]).map (fun out => (out.start, out.accept, out.states.length, edgeCount out.states)) =
      some (1, 6, 7, 6) := by decide +kernel

theorem alt_disconnected_branch : (altChildren RustNfaBuilderAtoms.buildAtom limits seedArena
    [disconnected, atom]).map (fun out => (out.start, out.accept, out.states.length, edgeCount out.states)) =
      some (1, 2, 7, 6) := by decide +kernel

theorem empty_alt : (altChildren RustNfaBuilderAtoms.buildAtom limits seedArena []).map
    (fun out => (out.start, out.accept, out.states.length, edgeCount out.states)) =
      some (1, 2, 3, 1) := by decide +kernel

end Controls

end RegexRel.RustNfaBuilderLists
