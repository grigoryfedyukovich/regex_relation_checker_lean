module

public import RegexRel.SourceMatch.Trust.RouteBranches
public import RegexRel.SourceMatch.Edges

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa NfaWF Transition State readState interpret)
open RustNfaClosure (Worklist)
open MatchRelA4Matches (Operand Terminator)

structure OptionFork where
  absent : Nat
  present : Nat
  invalid : Nat
  deriving DecidableEq, Repr

def decodeOptionFork (tag : Nat) (text : String) : Option OptionFork := do
  let .branch (.move register) [(0, absent), (1, present)] invalid ← decodeBranch text | none
  guard (register == tag)
  pure ⟨absent, present, invalid⟩

structure AdvancePlan where
  outer : OptionFork
  inner : OptionFork
  label : BoolEdges
  seen : BoolEdges
  deriving DecidableEq, Repr

def advanceBlock (blocks : List PublicPin.Block) (label : Nat)
    (statements : List String) (terminator : String) : Bool :=
  match blocks[label]? with
  | none => false
  | some block => block.statements == statements && block.terminator == terminator

/-- These blocks fix the data operands used by the executable plan.
The four switches are decoded separately, with their actual successors. -/
def checkAdvanceWiring (blocks : List PublicPin.Block) : Bool :=
  blocks.length == 22 &&
  advanceBlock blocks 0 ["_6 = &((*_1).0: std::vec::Vec<nfa::State>);"]
    "_5 = Vec::<State>::len(move _6) -> [return: bb1, unwind unreachable];" &&
  advanceBlock blocks 1 []
    "_4 = std::vec::from_elem::<bool>(const false, move _5) -> [return: bb2, unwind unreachable];" &&
  advanceBlock blocks 2 []
    "_7 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];" &&
  advanceBlock blocks 3 []
    "_8 = <&[usize] as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];" &&
  advanceBlock blocks 4 ["_9 = move _8;"]
    "goto -> bb5;" &&
  advanceBlock blocks 5 ["_11 = &mut _9;"]
    "_10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11) -> [return: bb6, unwind unreachable];" &&
  advanceBlock blocks 7 []
    "unreachable;" &&
  advanceBlock blocks 8 ["_13 = copy ((_10 as Some).0: &usize);", "_17 = &((*_1).0: std::vec::Vec<nfa::State>);", "_18 = copy (*_13);"]
    "_16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18) -> [return: bb10, unwind unreachable];" &&
  advanceBlock blocks 9 ["_36 = move _7;"]
    "_0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36) -> [return: bb20, unwind unreachable];" &&
  advanceBlock blocks 10 ["_15 = &((*_16).1: std::vec::Vec<nfa::Transition>);"]
    "_14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15) -> [return: bb11, unwind unreachable];" &&
  advanceBlock blocks 11 ["_19 = move _14;"]
    "goto -> bb12;" &&
  advanceBlock blocks 12 ["_21 = &mut _19;"]
    "_20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21) -> [return: bb13, unwind unreachable];" &&
  advanceBlock blocks 14 ["_23 = copy ((_20 as Some).0: &nfa::Transition);", "_25 = &((*_23).0: charset::CharSet);"]
    "_24 = CharSet::contains(move _25, copy _3) -> [return: bb15, unwind unreachable];" &&
  advanceBlock blocks 16 ["_28 = &_4;", "_29 = copy ((*_23).1: usize);"]
    "_27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29) -> [return: bb17, unwind unreachable];" &&
  advanceBlock blocks 18 ["_31 = &mut _4;", "_32 = copy ((*_23).1: usize);"]
    "_30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32) -> [return: bb19, unwind unreachable];" &&
  advanceBlock blocks 19 ["(*_30) = const true;", "_34 = &mut _7;", "_35 = copy ((*_23).1: usize);"]
    "_33 = Vec::<usize>::push(move _34, move _35) -> [return: bb12, unwind unreachable];" &&
  advanceBlock blocks 20 []
    "drop(_4) -> [return: bb21, unwind unreachable];" &&
  advanceBlock blocks 21 []
    "return;"

def decodeAdvance (blocks : List PublicPin.Block) : Option AdvancePlan := do
  guard (checkAdvanceWiring blocks)
  let outer ← blocks[6]?
  let inner ← blocks[13]?
  let seen ← blocks[17]?
  guard (outer.statements == ["_12 = discriminant(_10);"] &&
    inner.statements == ["_22 = discriminant(_20);"] &&
    seen.statements == ["_26 = copy (*_27);"])
  pure ⟨← decodeOptionFork 12 outer.terminator,
    ← decodeOptionFork 22 inner.terminator,
    ← decodeEmptySwitch blocks 15 24,
    ← decodeBoolEdges 26 seen.terminator⟩

def pinnedAdvance : AdvancePlan :=
  ⟨⟨9, 8, 7⟩, ⟨5, 14, 7⟩, ⟨12, 16⟩, ⟨18, 12⟩⟩

theorem decoded_advance : decodeAdvance PublicPin.pin51507.blocks = some pinnedAdvance := by
  decide +kernel

/-- Exact local declarations, including borrowing modes and referent types. -/
def advancePreamble : List String :=
  ["    debug self => _1;",
   "    debug subset => _2;",
   "    debug ch => _3;",
   "    let mut _0: std::vec::Vec<usize>;",
   "    let mut _4: std::vec::Vec<bool>;",
   "    let mut _5: usize;",
   "    let mut _6: &std::vec::Vec<nfa::State>;",
   "    let mut _8: std::slice::Iter<'_, usize>;",
   "    let mut _10: std::option::Option<&usize>;",
   "    let mut _11: &mut std::slice::Iter<'_, usize>;",
   "    let mut _12: isize;",
   "    let mut _14: std::slice::Iter<'_, nfa::Transition>;",
   "    let mut _15: &std::vec::Vec<nfa::Transition>;",
   "    let _16: &nfa::State;",
   "    let mut _17: &std::vec::Vec<nfa::State>;",
   "    let mut _18: usize;",
   "    let mut _20: std::option::Option<&nfa::Transition>;",
   "    let mut _21: &mut std::slice::Iter<'_, nfa::Transition>;",
   "    let mut _22: isize;",
   "    let mut _24: bool;",
   "    let mut _25: &charset::CharSet;",
   "    let mut _26: bool;",
   "    let mut _27: &bool;",
   "    let mut _28: &std::vec::Vec<bool>;",
   "    let mut _29: usize;",
   "    let mut _30: &mut bool;",
   "    let mut _31: &mut std::vec::Vec<bool>;",
   "    let mut _32: usize;",
   "    let _33: ();",
   "    let mut _34: &mut std::vec::Vec<usize>;",
   "    let mut _35: usize;",
   "    let mut _36: std::vec::Vec<usize>;",
   "    scope 1 {",
   "        debug seen => _4;",
   "        let mut _7: std::vec::Vec<usize>;",
   "        scope 2 {",
   "            debug targets => _7;",
   "            let mut _9: std::slice::Iter<'_, usize>;",
   "            scope 3 {",
   "                debug iter => _9;",
   "                let _13: &usize;",
   "                scope 4 {",
   "                    debug state_id => _13;",
   "                    let mut _19: std::slice::Iter<'_, nfa::Transition>;",
   "                    scope 5 {",
   "                        debug iter => _19;",
   "                        let _23: &nfa::Transition;",
   "                        scope 6 {",
   "                            debug transition => _23;",
   "                        }",
   "                    }",
   "                }",
   "            }",
   "        }",
   "    }",
   ""]

structure AdvanceCertificate (rows : List String) where
  body : PublicPin.Bound PublicPin.pin51507 rows
  types : PublicPin.pin51507.localDecls rows = advancePreamble
  plan : AdvancePlan
  decoded : decodeAdvance PublicPin.pin51507.blocks = some plan

def certifyAdvance (rows : List String) : Option (AdvanceCertificate rows) :=
  if bound : PublicPin.pin51507.check rows = true then
    if types : PublicPin.pin51507.localDecls rows = advancePreamble then
      some ⟨PublicPin.Body.check_iff.mp bound, types, pinnedAdvance, decoded_advance⟩
    else none
  else none

theorem AdvanceCertificate.plan_eq {rows} (cert : AdvanceCertificate rows) :
    cert.plan = pinnedAdvance :=
  Option.some.inj (cert.decoded.symm.trans decoded_advance)

theorem certify_advance_iff {rows} :
    (certifyAdvance rows).isSome = true ↔
      PublicPin.Bound PublicPin.pin51507 rows ∧ PublicPin.pin51507.localDecls rows = advancePreamble := by
  by_cases body : PublicPin.pin51507.check rows = true
  · have bound := PublicPin.Body.check_iff.mp body
    by_cases types : PublicPin.pin51507.localDecls rows = advancePreamble <;>
      simp [certifyAdvance, body, bound, types]
  · have rejected : ¬ PublicPin.Bound PublicPin.pin51507 rows :=
      fun good => body (PublicPin.Body.check_iff.mpr good)
    simp [certifyAdvance, body, rejected]

/-- The label callback borrows the current transition's immutable label.
Closure consumes the owned vector of direct targets in insertion order. -/
structure AdvanceCalls where
  contains : RustAstAdapter.CheckedSet → Scalar → Option Bool
  close : Nfa → Nat → List Nat → Option (List Nat)

structure AdvanceCalls.Agree (calls : AdvanceCalls) : Prop where
  contains : ∀ label scalar, calls.contains label scalar = some (RustIntervals.test label.val scalar)
  close : ∀ graph slots seeds, calls.close graph slots seeds = RustNfaSubset.closureSubset graph slots seeds

def modelAdvanceCalls : AdvanceCalls where
  contains := fun label scalar => some (RustIntervals.test label.val scalar)
  close := Epsilon.close

theorem model_advance_calls_agree : modelAdvanceCalls.Agree :=
  ⟨fun _ _ => rfl, Epsilon.close_eq⟩

/-- Execute bb14–19 after the inner iterator yields its `Some` payload.
`Worklist.pending` stores vector contents in reverse, so a push is a cons.
Indices and optional workspace availability are checked by the model. -/
def AdvancePlan.visit (plan : AdvancePlan) (calls : AdvanceCalls) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (frame : Worklist) : Option Worklist := do
  let hit ← calls.contains edge.label scalar
  if plan.label.select hit = 12 then return frame
  else
    guard (plan.label.select hit == 16)
    let marked ← frame.marks[edge.target]?
    if plan.seen.select marked = 12 then return frame
    else
      guard (plan.seen.select marked == 18)
      guard (frame.pending.length < slots)
      pure ⟨frame.marks.set edge.target true, edge.target :: frame.pending⟩

/-- List suffixes give the read and advance semantics of both borrowed
iterators. Only `None` and `Some` can occur in these local values. -/
def AdvancePlan.scan (plan : AdvancePlan) (calls : AdvanceCalls) (slots : Nat) (scalar : Scalar) :
    List Transition → Worklist → Option Worklist
  | [], frame => if plan.inner.absent = 5 then some frame else none
  | edge :: suffix, frame => do
    guard (plan.inner.present == 14)
    let advanced ← plan.visit calls slots scalar edge frame
    plan.scan calls slots scalar suffix advanced

def AdvancePlan.collect (plan : AdvancePlan) (calls : AdvanceCalls) (g : Nfa)
    (slots : Nat) (scalar : Scalar) : List Nat → Worklist → Option Worklist
  | [], frame => if plan.outer.absent = 9 then some frame else none
  | origin :: suffix, frame => do
    guard (plan.outer.present == 8)
    let row ← g.states[origin]?
    let advanced ← plan.scan calls slots scalar row.transitions frame
    plan.collect calls g slots scalar suffix advanced

def AdvancePlan.seeds (plan : AdvancePlan) (calls : AdvanceCalls) (g : Nfa)
    (slots : Nat) (ids : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (plan.collect calls g slots scalar ids ⟨List.replicate g.states.length false, []⟩).map
    (fun frame => frame.pending.reverse)

def checkedAdvance {rows} (cert : AdvanceCertificate rows) (calls : AdvanceCalls)
    (g : Nfa) (slots : Nat) (ids : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (cert.plan.seeds calls g slots ids scalar).bind (calls.close g slots)

private theorem advance_visit_eq (calls : AdvanceCalls) (agreement : calls.Agree) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (frame : Worklist) :
    pinnedAdvance.visit calls slots scalar edge frame =
      if RustNfaStep.labelMatches scalar edge then RustNfaClosure.mark slots edge.target frame
      else some frame := by
  have call : calls.contains edge.label scalar = some (RustNfaStep.labelMatches scalar edge) :=
    agreement.contains edge.label scalar
  cases hit : RustNfaStep.labelMatches scalar edge with
  | false => simp [AdvancePlan.visit, call, hit, pinnedAdvance, BoolEdges.select]
  | true =>
    cases seen : frame.marks[edge.target]? with
    | none =>
      simp [AdvancePlan.visit, call, hit, pinnedAdvance, BoolEdges.select, RustNfaClosure.mark, seen]
    | some marked =>
      cases marked <;> by_cases room : frame.pending.length < slots <;>
        simp [AdvancePlan.visit, call, hit, pinnedAdvance, BoolEdges.select,
          RustNfaClosure.mark, seen, guard, room]

private theorem advance_scan_eq (calls : AdvanceCalls) (agreement : calls.Agree) (slots : Nat)
    (scalar : Scalar) (edges : List Transition) (frame : Worklist) :
    pinnedAdvance.scan calls slots scalar edges frame = RustNfaStep.collectRow slots scalar edges frame := by
  induction edges generalizing frame with
  | nil => rfl
  | cons edge rest ih =>
    rw [AdvancePlan.scan, RustNfaStep.collectRow]
    change (pinnedAdvance.visit calls slots scalar edge frame).bind
      (fun next => pinnedAdvance.scan calls slots scalar rest next) = _
    rw [advance_visit_eq calls agreement]
    split <;> simp [ih]

private theorem advance_collect_eq (calls : AdvanceCalls) (agreement : calls.Agree) (g : Nfa)
    (slots : Nat) (scalar : Scalar) (ids : List Nat) (frame : Worklist) :
    pinnedAdvance.collect calls g slots scalar ids frame =
      RustNfaStep.collectRows g slots scalar ids frame := by
  induction ids generalizing frame with
  | nil => rfl
  | cons origin rest ih =>
    rw [AdvancePlan.collect, RustNfaStep.collectRows]
    change (g.states[origin]?).bind (fun row =>
      (pinnedAdvance.scan calls slots scalar row.transitions frame).bind
        (fun next => pinnedAdvance.collect calls g slots scalar rest next)) = _
    simp only [readState, advance_scan_eq calls agreement, ih, Option.bind_eq_bind]

theorem checked_advance_targets {rows} (cert : AdvanceCertificate rows)
    (calls : AdvanceCalls) (agreement : calls.Agree) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    cert.plan.seeds calls g slots ids scalar = RustNfaStep.targets g slots scalar ids := by
  rw [cert.plan_eq, AdvancePlan.seeds, advance_collect_eq calls agreement]
  rfl

/-- The decoded advance needs two local service laws. Neither law mentions
the result of `RustNfaStep.step` or assumes the outgoing iteration. -/
theorem checked_advance_eq {rows} (cert : AdvanceCertificate rows)
    (calls : AdvanceCalls) (agreement : calls.Agree) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    checkedAdvance cert calls g slots ids scalar = RustNfaStep.step g slots ids scalar := by
  rw [checkedAdvance, checked_advance_targets cert calls agreement, RustNfaStep.step]
  rw [show calls.close g slots = RustNfaSubset.closureSubset g slots from funext (agreement.close g slots)]

theorem checked_advance_semantic {rows rs} (cert : AdvanceCertificate rows) (calls : AdvanceCalls)
    (agreement : calls.Agree) {g : Nfa} (wf : NfaWF rs g) (slots : Nat)
    (room : g.states.length ≤ slots) (ids : List Nat) (scalar : Scalar)
    (canonical : RustNfaSubset.Canonical g.states.length ids) :
    ∃ next, checkedAdvance cert calls g slots ids scalar = some next ∧
      RustNfaSubset.Canonical g.states.length next ∧
      RustNfaStep.represented g next = (interpret g wf).toMathlib.stepSet (RustNfaStep.represented g ids) scalar := by
  rw [checked_advance_eq cert calls agreement]
  exact RustNfaStep.step_semantic wf slots room ids scalar canonical

end RegexRel.SourceMatch.Trust
