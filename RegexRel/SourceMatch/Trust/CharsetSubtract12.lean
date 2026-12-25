module

public import RegexRel.SourceMatch.Trust.CharsetGraph12
public import RegexRel.MatchRelA3CharsetSetOpsRefine

/-! Normal-return slice for the two iterator loops of `CharSet::subtract`.
Block 9 reads the next removed interval. Blocks 11 and 12 skip disjoint
intervals. Blocks 13 through 19 may push a prefix and advance the cursor.
Block 20 decides whether to push the tail. An exhausting iterator reaches
the same tail block as the early break. Vector and iterator primitives
are modeled by finite lists and Interval::new by its checked constructor.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetSubtract12

open PublicPin (Body pin30460)
open CharsetGraph12 (Test scaffold readTest bodyFor certify)
open RepeatGuard10 (Comparison enclosed)
open MatchRelA3Charset (SetFault SubtractProgram BoundField pinnedSubtract)
open RustCharsetPrimitives (u32Max)

structure Graph where
  past : Test
  outside : Test
  cutTest : Test
  stop : Test
  tail : Test
  predecessor : Nat
  advance : Nat
  deriving DecidableEq, Repr

def canonical : Graph :=
  ⟨⟨.lt, false, 12, 9⟩, ⟨.gt, false, 13, 9⟩, ⟨.gt, false, 17, 14⟩,
    ⟨.gt, false, 9, 20⟩, ⟨.le, false, 3, 21⟩, 1, 1⟩

/-- Validate the entire block while extracting a constant. The two
occurrences of the subtraction constant must agree. -/
def readPredecessor (body : Body) : Option Nat := do
  let block ← body.blocks[14]?
  let [borrow, cursor, lower, sub] := block.statements | none
  let d ← enclosed sub "_34 = SubWithOverflow(copy _33, const " "_u32);"
  guard (borrow == "_29 = &mut _3;" && cursor == "_31 = copy _11;" &&
    lower == "_33 = copy ((*_18).0: u32);")
  guard (block.terminator ==
    r###"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const "### ++
      d ++ "_u32) -> [success: bb15, unwind unreachable];")
  d.toNat?

def readAdvance (body : Body) : Option Nat := do
  let block ← body.blocks[17]?
  guard (block.statements == ["_36 = copy _11;", "_38 = copy ((*_18).1: u32);"])
  (← enclosed block.terminator "_37 = core::num::<impl u32>::saturating_add(move _38, const "
    "_u32) -> [return: bb18, unwind unreachable];").toNat?

def readGraph (body : Body) : Option Graph := do
  guard (scaffold pin30460 body [11, 12, 13, 14, 17, 19, 20])
  return ⟨← readTest pin30460 body 11 19 "move _20" "move _21",
    ← readTest pin30460 body 12 22 "move _23" "move _24",
    ← readTest pin30460 body 13 25 "move _26" "move _27",
    ← readTest pin30460 body 19 39 "move _40" "move _41",
    ← readTest pin30460 body 20 42 "move _43" "move _44",
    ← readPredecessor body, ← readAdvance body⟩

def decodeBodies (bodies : List Body) : Option {p : Graph // p = canonical} :=
  certify canonical ((bodyFor pin30460 bodies).bind readGraph)

theorem decoded_body {bodies : List Body} {p : {p : Graph // p = canonical}}
    (accepted : decodeBodies bodies = some p) :
    ∃ body ∈ bodies, readGraph body = some p.val := by
  have graph := CharsetGraph12.certify_read (show
    certify canonical ((bodyFor pin30460 bodies).bind readGraph) = some p from accepted)
  obtain ⟨body, selected, decoded⟩ := Option.bind_eq_some_iff.mp graph
  exact ⟨body, CharsetGraph12.bodyFor_mem selected, decoded⟩

theorem bound_body {mir : String} {bodies : List Body} {p : {p : Graph // p = canonical}}
    (image : PublicPin.Image mir.toUTF8 bodies) (accepted : decodeBodies bodies = some p) :
    ∃ body, PublicPin.Bound body (Artifact.rows mir) ∧ readGraph body = some p.val := by
  obtain ⟨body, member, decoded⟩ := decoded_body accepted
  exact ⟨body, image.read member, decoded⟩

/-- The two output paths use the ordered interval constructor. With the
release branch and subtrahend this guard succeeds before every prefix push. -/
def interval (low high : Nat) : Except SetFault (List Interval) :=
  if low ≤ high then .ok [⟨low, high⟩] else .error .intervalOrder

def Graph.finish (p : Graph) (cursor ending : Nat) : Except SetFault (List Interval) :=
  if p.tail.target cursor ending == 21 then interval cursor ending else .ok []

def Graph.cut (p : Graph) (cursor lower : Nat) : Except SetFault (List Interval) :=
  if p.cutTest.target lower cursor == 14 then
    if p.predecessor ≤ lower then interval cursor (lower - p.predecessor) else .error .subtraction
  else .ok []

def Graph.scan (p : Graph) (ceiling ending : Nat) :
    Nat → List Interval → Except SetFault (List Interval)
  | cursor, [] => p.finish cursor ending
  | cursor, removed :: rest =>
    if p.past.target removed.hi cursor == 9 || p.outside.target removed.lo ending == 9 then
      p.scan ceiling ending cursor rest
    else do
      let emitted ← p.cut cursor removed.lo
      let next := max cursor (min ceiling (removed.hi + p.advance))
      let later ← if p.stop.target next ending == 20 then p.finish next ending
        else p.scan ceiling ending next rest
      return emitted ++ later

def Graph.run (p : Graph) (source removed : List Interval) : Except SetFault (List Interval) := do
  let parts ← source.mapM (fun row => p.scan u32Max row.hi row.lo removed)
  return parts.flatten

theorem finish_exact (cursor ending : Nat) :
    canonical.finish cursor ending = .ok (SubtractProgram.tail cursor ending) := by
  by_cases h : cursor ≤ ending <;>
    simp [Graph.finish, Test.target, canonical, Comparison.eval, interval, SubtractProgram.tail, h]

theorem cut_exact (cursor low : Nat) : canonical.cut cursor low = pinnedSubtract.cut cursor low := by
  by_cases h : cursor < low
  · have positive : 1 ≤ low := by omega
    have ordered : cursor ≤ low - 1 := by omega
    simp [Graph.cut, Test.target, canonical, Comparison.eval, interval, SubtractProgram.cut,
      pinnedSubtract, h, positive, ordered]
  · simp [Graph.cut, Test.target, canonical, Comparison.eval, SubtractProgram.cut, h]

theorem scan_exact (ceiling ending cursor : Nat) (removed : List Interval) :
    canonical.scan ceiling ending cursor removed =
      pinnedSubtract.scan ceiling ending cursor removed := by
  induction removed generalizing cursor with
  | nil => exact finish_exact cursor ending
  | cons first rest ih =>
    have past : (canonical.past.target first.hi cursor == 9) = decide (first.hi < cursor) := by
      by_cases h : first.hi < cursor <;> simp [canonical, Test.target, Comparison.eval, h]
    have outside : (canonical.outside.target first.lo ending == 9) = decide (ending < first.lo) := by
      by_cases h : ending < first.lo <;> simp [canonical, Test.target, Comparison.eval, h]
    have stop (next : Nat) : (canonical.stop.target next ending == 20) = decide (ending < next) := by
      by_cases h : ending < next <;> simp [canonical, Test.target, Comparison.eval, h]
    simp only [Graph.scan, SubtractProgram.scan, past, outside, Bool.or_eq_true,
      decide_eq_true_eq, show pinnedSubtract.removedLower = .lower by rfl,
      show pinnedSubtract.removedUpper = .upper by rfl, BoundField.read,
      show canonical.advance = 1 by rfl, show pinnedSubtract.saturatingAddend = 1 by rfl,
      stop, cut_exact, finish_exact, ih]

theorem run_exact (source removed : List Interval) :
    canonical.run source removed = pinnedSubtract.execute source removed := by
  simp only [Graph.run, SubtractProgram.execute, scan_exact,
    show pinnedSubtract.initial = .lower by rfl, show pinnedSubtract.sourceEnd = .upper by rfl,
    BoundField.read]

theorem decoded_run {bodies : List Body} {p : {p : Graph // p = canonical}}
    (_ : decodeBodies bodies = some p) (source removed : List Interval) :
    p.val.run source removed = .ok (RustCharsetSubtract.subtract u32Max source removed) := by
  rw [p.property, run_exact, MatchRelA3Charset.pinned_subtract_exact]

/-- A taken bb14 branch gives a checked u32 predecessor and a valid
`Interval::new` call before bb16 pushes into the vector. -/
theorem predecessor_safe (cursor low : Nat) (bound : low ≤ u32Max)
    (take : canonical.cutTest.target low cursor = 14) :
    1 ≤ low ∧ cursor ≤ low - 1 ∧ low - 1 ≤ u32Max := by
  by_cases before : cursor < low
  · omega
  · simp [canonical, Test.target, Comparison.eval, before] at take

/-- The saturating result at bb17 and the maximum at bb18 both fit in u32. -/
theorem cursor_fits (cursor high : Nat) (before : cursor ≤ u32Max) :
    max cursor (min u32Max (high + canonical.advance)) ≤ u32Max :=
  Nat.max_le.mpr ⟨before, Nat.min_le_left _ _⟩

/-- DEL is the final ASCII scalar. The equality path must enter subtraction,
and the tail path must retain a singleton when its endpoints coincide. -/
theorem del_boundaries :
    canonical.run [⟨0, 127⟩] [⟨127, 127⟩] = .ok [⟨0, 126⟩] ∧
    canonical.run [⟨0, 127⟩] [⟨0, 126⟩] = .ok [⟨127, 127⟩] := by
  constructor <;> rfl

end RegexRel.SourceMatch.Trust.CharsetSubtract12
