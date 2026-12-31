import RegexRel.OneReader.RelocateLeafFrame
import RegexRel.OneReader.RelocateAtomStable

namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ParserGroup (Owner code56131)
open ClassParser (ownerSlot configSlot dropSlot ownerValue parserRef)
open ParserAtomLeaves (AltCall leafFrame groupWorld runAtomWithAlt)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

section Frame
variable {k c d : Nat} {at_ way : List Nat}

theorem atom_owner_moves (input : String) (pos : Nat) :
    Same (atomMap k c at_ d way) (ownerValue input pos) (Owner input pos (.ref (d+k) way)) :=
  paired_owner atomMap_config input pos

theorem atom_owner_back {input : String} {pos : Nat} {V : Val}
    (same : Same (atomMap k c at_ d way) (ownerValue input pos) V) :
    V = Owner input pos (.ref (d+k) way) :=
  paired_owner_back_exact (fun _ _ pair => by simpa [atomMap,isLocal,ownerSlot,configSlot] using pair) same

private theorem leaf_config {o cfg : Val} : leafFrame o cfg configSlot = cfg := rfl

private theorem atom_old_local (o cfg : Val) (q : Nat) (local_ : isLocal q = true) :
    leafFrame o cfg q = leafOperand [parserRef] q := by
  have away : q ≠ ownerSlot ∧ q ≠ configSlot ∧ q ≠ dropSlot := by
    simp only [isLocal, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at local_
    unfold ownerSlot configSlot dropSlot
    omega
  rcases q with _ | _ | q
  · rfl
  · rfl
  · simp [leafFrame,ClassParser.blank,Store.set,away.1,away.2.1,away.2.2,leafOperand]

/-- Run the same code on borrowed cells and return to the original caller. -/
theorem atom_frame_call {w W : World} {g : List Code} {n : Nat}
    {S t : Store} {records : List CallRecord} {cfg : Val} {input : String} {pos stop : Nat}
    (room : 200 < k) (apart : c ≠ d) (ops : Ops (atomMap k c at_ d way) w W)
    (checked : low g = true)
    (cfgSolid : solid cfg = true) (value : solid (t 0) = true)
    (cfgHeld : sub (S d) way = some cfg)
    (held : sub (S c) at_ = some (Owner input pos (.ref d way)))
    (ran : runCalls w g n 0 (leafFrame (ownerValue input pos) cfg) = some (t,records))
    (next : t ownerSlot = ownerValue input stop) (cfgKept : t configSlot = cfg)
    (answers : ∀ r ∈ records, Answers (atomMap k c at_ d way) W r) (more : Nat) :
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (t 0,S.set c Y) := by
  have start := atom_enter (extra := []) room cfgSolid rfl cfgHeld held rfl leaf_config
    (atom_old_local (ownerValue input pos) cfg)
  exact leaf_frame_run (atomPairing room apart) ops checked start
    (enter_tail k [.ref c at_] S) cfgSolid value cfgHeld held ran next cfgKept answers more
end Frame

/-- Transfer is needed only for the services reached by the previously proved
body. Those services may update the parser and must retain its configuration. -/
def AtomCalls (k blocks : Nat) (input : String) (pos : Nat) (cfg : Val) (w W : World) : Prop :=
  ∀ c at_ d way, c ≠ d → ∀ t records,
    runCalls w code56131 blocks 0 (leafFrame (ownerValue input pos) cfg) = some (t,records) →
    (∃ stop, t ownerSlot = ownerValue input stop) → solid (t 0) = true →
    ∀ r ∈ records, r.caller configSlot = cfg →
      r.returned configSlot = cfg ∧ Answers (atomMap k c at_ d way) W r

def InstalledAtom (W : World) (k blocks : Nat) (input : String) (pos stop : Nat) (cfg v : Val) : Prop :=
  ∀ more S c at_ d way, c ≠ d → sub (S d) way = some cfg →
    sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W code56131 (blocks+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (v,S.set c Y)

theorem atom_low : low code56131 = true := by decide

theorem atom_fixed : ParserGroup.fixed.main .atom = code56131 := rfl

private theorem atom_config_readonly : writesAwayCode configSlot code56131 = true := by decide

theorem atom_installed {img : Array String} {clip classFuel blocks k : Nat} {alt : AltCall}
    {input : String} {pos stop : Nat} {cfg v : Val} {W : World}
    (room : 200 < k) (tags : W.tagNumber = ClassParser.tags)
    (calls : AtomCalls k blocks input pos cfg (groupWorld img clip classFuel alt) W)
    (cfgSolid : solid cfg = true) (value : solid v = true)
    (old : runAtomWithAlt img clip classFuel blocks alt (ownerValue input pos) cfg =
      some (v,ownerValue input stop)) :
    InstalledAtom W k blocks input pos stop cfg v := by
  unfold runAtomWithAlt at old
  split at old
  · contradiction
  · obtain ⟨t,ran,eq⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨ret,next⟩ := Prod.mk.inj eq
    obtain ⟨records,recorded,_⟩ := runCalls_exists ran
    intro more S c at_ d way apart cfgHeld held
    have useCall : ∀ r ∈ records, r.caller configSlot = cfg →
        r.returned configSlot = cfg ∧ Answers (atomMap k c at_ d way) W r :=
      calls c at_ d way apart t records recorded ⟨stop,next⟩ (ret ▸ value)
    obtain ⟨cfgKept, cfgAtCall⟩ := runCalls_other atom_config_readonly leaf_config recorded
      (fun r mem cfgSeen => (useCall r mem cfgSeen).1)
    have ops : Ops (atomMap k c at_ d way) (groupWorld img clip classFuel alt) W :=
      ⟨fun name => congrFun tags name,fun _ _ no => by cases no⟩
    rw [← ret]
    exact atom_frame_call room apart ops atom_low cfgSolid (ret ▸ value) cfgHeld held recorded
      next cfgKept (fun r mem => (useCall r mem (cfgAtCall r mem)).2) more

/-! ### The older SCC dispatcher -/

/-- The SCC adapter checks the returned owner, so its successful observation
recovers the exact older body result. -/
theorem atom_old_run {img : Array String} {budget : ParserGroup.SccLocalBudget}
    {invoke : Invoke} {input : String} {pos stop : Nat} {cfg v : Val}
    (called : ParserGroup.sccAtom img budget invoke (Owner input pos cfg) =
      some (v,Owner input stop cfg)) :
    runAtomWithAlt img budget.atomClip budget.atomClass budget.atomBlocks
      (ParserGroup.sccRebaseAlt invoke input cfg) (ownerValue input pos) cfg =
      some (v,ownerValue input stop) := by
  change (do
    guard (ValueEquality.same (Owner input pos cfg) (Owner input pos cfg))
    let (out,t) ← runAtomWithAlt img budget.atomClip budget.atomClass budget.atomBlocks
      (ParserGroup.sccRebaseAlt invoke input cfg) (ownerValue input pos) cfg
    let next ← ParserGroup.readPos t
    guard (ValueEquality.same t (ownerValue input next))
    return (out,Owner input next cfg)) = _ at called
  have self : ValueEquality.same (Owner input pos cfg) (Owner input pos cfg) = true := by simp
  simp only [self, guard, ite_eq_left, pure, Bind.bind, Option.bind_some, Option.bind_eq_some_iff] at called
  obtain ⟨⟨out,t⟩,ran,next,_,returned⟩ := called
  by_cases checked : ValueEquality.same t (ownerValue input next) = true
  · have held := (ValueEquality.same_iff _ _).mp checked
    simp [checked] at returned
    obtain ⟨rfl,ownerEq⟩ := returned
    have positions : some next = some stop := congrArg ParserGroup.readPos ownerEq
    simpa [held,Option.some.inj positions] using ran
  · simp [checked] at returned

theorem atom_from_scc {img : Array String} {budget : ParserGroup.SccLocalBudget}
    {invoke : Invoke} {input : String} {pos stop k : Nat} {cfg v : Val} {W : World}
    (room : 200 < k) (tags : W.tagNumber = ClassParser.tags)
    (calls : AtomCalls k budget.atomBlocks input pos cfg
      (groupWorld img budget.atomClip budget.atomClass (ParserGroup.sccRebaseAlt invoke input cfg)) W)
    (cfgSolid : solid cfg = true) (value : solid v = true)
    (called : ParserGroup.sccAtom img budget invoke (Owner input pos cfg) =
      some (v,Owner input stop cfg)) :
    InstalledAtom W k budget.atomBlocks input pos stop cfg v :=
  atom_installed room tags calls cfgSolid value (atom_old_run called)

#print axioms atom_installed
#print axioms atom_from_scc
end RegexRel.OneReader.Relocate
