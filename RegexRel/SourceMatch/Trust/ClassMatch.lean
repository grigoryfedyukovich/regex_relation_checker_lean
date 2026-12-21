module

public import RegexRel.SourceMatch.Trust.DecodedMatch
public import RegexRel.SourceMatch.Trust.ClassCompilation

/-! Interpret the interval normalizer's sorted-input loop and the sort-key
closure, then use its outputs in class range normalization and class
publication before the timed worker and byte-backed validation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassMatch

open PublicPin (pin29550 pin29690)
open MatchRelA3Charset (BoundField KeyProgram PushProgram pinnedNormalize pinnedSubtract pinnedIntersect
  ClassFault prepareCapturedClass)
open MatchRelB2MirEndpoint (Address confirmed confirmed_ok)
open ClassCompilation (boundField)
open ShorthandRoute (block fields edgeText)
open RustCharsetPrimitives (u32Max)
open RegexSourceLanguage (Policy ClassItem)
open RustParserStream (Entry)
open RustParserRecursive (Parsed)
open RustParserClass (ClassWalk)
open RustParserAnchors (eraseAnchors)
open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelA4Unsupported (FrontendError)
open ParserSites (Result Layer abortAt)

namespace Normalization

structure Program where
  key : KeyProgram
  push : PushProgram
  item : Atom.Targets
  last : Atom.Targets
  compare : Atom.Targets
  iteratorDrop : Option Nat
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨pinnedNormalize.key, pinnedNormalize.merge,
    [("0", 10), ("1", 9), ("otherwise", 8)],
    [("1", 13), ("0", 17), ("otherwise", 8)],
    [("0", 17), ("otherwise", 15)], some 18⟩

def readKey (rows : List String) : Option KeyProgram := do
  let [first, second, result, ret] ← block rows 0 | none
  let [a, low] ← fields first "_" ": u32);" [" = copy ((*_2)."] | none
  let [b, high] ← fields second "_" ": u32);" [" = copy ((*_2)."] | none
  let [lo, hi] ← fields result "_0 = (move _" ");" [", move _"] | none
  guard (ret == "return;" && a != b)
  let lookup := fun slot => if slot = a then boundField low else if slot = b then boundField high else none
  return ⟨← lookup lo, ← lookup hi⟩

def readMerge (rows : List String) : Option PushProgram := do
  let [takeLast, incoming, fromLast, saturate] ← block rows 13 | none
  guard (takeLast == "_19 = move ((_15 as Some).0: &mut charset::Interval);")
  let field := fun line lead => (edgeText line lead ": u32);").bind (fun n => n.toNat?.bind boundField)
  let add ← (← edgeText saturate "_22 = core::num::<impl u32>::saturating_add(move _23, const "
      "_u32) -> [return: bb14, unwind unreachable];").toNat?
  guard (add < 2^32)
  let [condition, _] ← block rows 14 | none
  let inclusive ← if condition == "_20 = Le(move _21, move _22);" then some true
    else if condition == "_20 = Lt(move _21, move _22);" then some false else none
  let [old, fresh, maximum] ← block rows 15 | none
  guard (maximum == "_24 = <u32 as Ord>::max(move _25, move _26) -> [return: bb16, unwind unreachable];")
  let [write, back] ← block rows 16 | none
  guard (write == "((*_19).1: u32) = move _24;" && back == "goto -> bb6;")
  return ⟨← field incoming "_21 = copy (_14.", ← field fromLast "_23 = copy ((*_19).",
    add, inclusive, ← field old "_25 = copy ((*_19).", ← field fresh "_26 = copy (_14."⟩

def candidate (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let code := Artifact.rows (pin29550.codeAt image)
  let [sort] ← block code 1 | none
  let callback ← edgeText sort
    "_2 = std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), "
    "}) -> [return: bb2, unwind unreachable];"
  guard (callback ==
    "{closure@src/charset.rs:54:31: 54:41}>(copy _3, const ZeroSized: {closure@src/charset.rs:54:31: 54:41")
  let [dropIter] ← block code 10 | none
  let release := (edgeText dropIter "drop(_10) -> [return: bb" ", unwind unreachable];").bind String.toNat?
  let [nextBorrow, next] ← block code 6 | none
  guard (nextBorrow == "_12 = &mut _10;" &&
    next == "_11 = <std::vec::IntoIter<Interval> as Iterator>::next(copy _12) -> [return: bb7, unwind unreachable];")
  let [projection, _, _] ← block code 9 | none
  guard (projection == "_14 = copy ((_11 as Some).0: charset::Interval);")
  let [last] ← block code 11 | none
  guard (last == "_15 = core::slice::<impl [Interval]>::last_mut(copy _16) -> [return: bb12, unwind unreachable];")
  let [appendBorrow, append] ← block code 17 | none
  guard (appendBorrow == "_28 = &mut _5;" &&
    append == "_27 = Vec::<Interval>::push(move _28, copy _14) -> [return: bb6, unwind unreachable];")
  let [moveResult, result, ret] ← block code 18 | none
  guard (moveResult == "_29 = move _5;" && result == "_0 = CharSet { intervals: move _29 };" && ret == "return;")
  return ⟨← readKey (Artifact.rows (pin29690.codeAt image)), ← readMerge code,
    ← Parser.branchPairs code 13, ← Parser.branchPairs code 18, ← Parser.branchPairs code 20, release⟩

/-- The last_mut operation borrows the head of the reversed initialized
accumulator. The branch appends, updates that cell, or moves the accumulator
to the result on the decoded exit edge. -/
def join (p : Program) (reversed : List Interval) (coming : Interval) :
    Option (Bool × List Interval) := do
  let last ← Parser.branchTarget p.last (if reversed.isEmpty then "0" else "1")
  if last = 17 then return (false, coming :: reversed)
  else if last = 18 then return (true, reversed)
  else if last = 13 then
    let head :: rest := reversed | none
    let x := p.push.coming.read coming
    let edge := min u32Max (p.push.ending.read head + p.push.addition)
    let adjacent := if p.push.inclusive then decide (x ≤ edge) else decide (x < edge)
    let branch ← Parser.branchTarget p.compare (if adjacent then "otherwise" else "0")
    if branch = 17 then return (false, coming :: reversed)
    else if branch = 15 then return (false,
      ⟨head.lo, max (p.push.oldMax.read head) (p.push.newMax.read coming)⟩ :: rest)
    else none
  else none

def loop (p : Program) : List Interval → List Interval → Option (List Interval)
  | reversed, [] =>
    if Parser.branchTarget p.item "0" = some 10 && p.iteratorDrop = some 18 then
      some reversed.reverse
    else none
  | reversed, next :: tail => do
    guard (Parser.branchTarget p.item "1" = some 9)
    let (finished, output) ← join p reversed next
    if finished then return output.reverse else loop p output tail

def run (p : Program) (items : List Interval) : Option (List Interval) :=
  loop p [] (items.mergeSort (p.key.compare true))

theorem join_exact (acc : List Interval) (item : Interval) :
    join canonical acc item = some (false, pinnedNormalize.merge.push u32Max acc item) := by
  cases acc with
  | nil => rfl
  | cons last rest =>
    by_cases nearby : item.lo ≤ min u32Max (last.hi + 1) <;>
      simp [join, canonical, pinnedNormalize, PushProgram.push, BoundField.read,
        Parser.branchTarget, nearby, Bind.bind, Option.bind, Pure.pure]

theorem loop_exact (items acc : List Interval) :
    loop canonical acc items = some ((items.foldl (pinnedNormalize.merge.push u32Max) acc).reverse) := by
  induction items generalizing acc with
  | nil => rfl
  | cons head tail ih =>
    unfold loop
    simp only [join_exact, Bind.bind, Option.bind_some, List.foldl_cons]
    exact ih _

theorem run_exact (items : List Interval) :
    run canonical items = some (pinnedNormalize.run items) := by
  unfold run MatchRelA3Charset.NormalizeProgram.run
  exact loop_exact _ []

structure Image (mir : String) where
  classes : ClassCompilation.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  normalizer : PublicPin.Bound pin29550 (Artifact.rows mir)
  keyClosure : PublicPin.Bound pin29690 (Artifact.rows mir)

def attach {mir : String} (cls : ClassCompilation.Image mir) : Option (Image mir) := do
  let p ← match h : candidate mir with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if eq : p.val = canonical then
    return ⟨cls, p.val, p.property, eq, cls.bound pin29550 (by simp [ClassCompilation.bodies]),
      cls.bound pin29690 (by simp [ClassCompilation.bodies])⟩
  else none

def decode (mir : String) : Option (Image mir) := do
  let parsed ← candidate mir
  guard (decide (parsed = canonical))
  (ClassCompilation.decode mir).bind attach

end Normalization

variable {mir : String}

def domain (norm : Normalization.Program) (sh : ShorthandRoute.Program) (alphabet : Alphabet) :
    Option (List Interval) :=
  match Parser.branchTarget sh.domain (if alphabet = .ascii then "0" else "1") with
  | some 3 => Normalization.run norm sh.ascii
  | some 2 => Normalization.run norm sh.unicode
  | _ => none

theorem domain_exact (norm : Normalization.Image mir) (alphabet : Alphabet) :
    domain norm.program norm.classes.sh.program alphabet =
      ShorthandRoute.domainRanges norm.classes.sh.program alphabet := by
  rw [norm.expected, norm.classes.sh.expected]
  cases alphabet <;> exact Normalization.run_exact _

def publish (norm : Normalization.Program) (p : ClassCompilation.Program)
    (sh : ShorthandRoute.Program) (alphabet : Alphabet) (inverted : Bool) (accum : List Interval) :
    Option (Except MatchRelA3Charset.SetFault (List Interval)) := do
  let target ← Parser.branchTarget p.finishTest (if inverted then "otherwise" else "0")
  let (_, op) ← p.publish.find? (·.1 == target)
  guard op.live
  match op.action with
  | .complement => do
    let domainVec ← domain norm sh alphabet
    return if sh.universeRight then pinnedSubtract.execute accum domainVec
      else pinnedSubtract.execute domainVec accum
  | .clip => (domain norm sh alphabet).map (fun domainVec =>
    if p.clipSwapped then pinnedIntersect.execute domainVec accum else pinnedIntersect.execute accum domainVec)

theorem publish_exact (norm : Normalization.Image mir) (alphabet : Alphabet)
    (inverted : Bool) (accum : List Interval) :
    publish norm.program norm.classes.program norm.classes.sh.program alphabet inverted accum =
      ClassCompilation.publish norm.classes.program norm.classes.sh.program alphabet inverted accum := by
  simp only [publish, ClassCompilation.publish, domain_exact, ShorthandRoute.complement]
  rfl

def executeClass (norm : Normalization.Program) (p : ClassCompilation.Program)
    (sh : ShorthandRoute.Program) (alphabet : Alphabet) (inverted : Bool)
    (items : List (ClassItem × List Interval)) : Option (Except ClassFault (List Interval)) := do
  guard (p.init == 9 && p.initEdge == 10)
  match ← ClassCompilation.accumulate p [] items with
  | .error e => return .error (.merge e)
  | .ok accum => (publish norm p sh alphabet inverted accum).map (Except.mapError .finish)

theorem class_execution_exact (im : Normalization.Image mir) (alphabet : Alphabet) (inverted : Bool)
    (items : List (ClassItem × List Interval)) :
    executeClass im.program im.classes.program im.classes.sh.program alphabet inverted items =
      ClassCompilation.execute im.classes.program im.classes.sh.program alphabet inverted items := by
  simp only [executeClass, ClassCompilation.execute, publish_exact]
  rfl

def normalized (im : Normalization.Image mir) (items : List Interval) : List Interval :=
  let actual := Normalization.run im.program items
  have exactRun : actual = some (pinnedNormalize.run items) := by
    dsimp only [actual]
    rw [im.expected, Normalization.run_exact]
  actual.get (Option.isSome_iff_exists.mpr ⟨_, exactRun⟩)

theorem normalized_exact (im : Normalization.Image mir) (items : List Interval) :
    normalized im items = RustCharsetNormalize.normalizeIntervals u32Max items := by
  rw [← MatchRelA3Charset.pinned_normalize_exact]
  exact Option.get_of_eq_some _ (by rw [im.expected, Normalization.run_exact])

/-- A literal range runs the normalizer on its ordered endpoints, the
first-party call made by from_interval after initializing its single cell.
The domain projection uses the existing encoding of class-member intervals. -/
def lower (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (entry : ClassItem × CharClass) : Except ShorthandRoute.CallFault (ClassItem × List Interval) :=
  match entry with
  | (item@(.range _ _), .interval interval) =>
    if interval.lo ≤ interval.hi then
      .ok (item, RustCharsetAlphabet.clipped policy.alphabet (normalized im [interval]))
    else .ok (item, [])
  | _ => ClassCompilation.lower im.classes a policy entry

theorem lower_exact (im : Normalization.Image mir) (a : Address) (policy : Policy) :
    lower im a policy = ClassCompilation.lower im.classes a policy := by
  funext entry
  rcases entry with ⟨item, value⟩
  cases item with
  | unit => rfl
  | range x y =>
    cases value with
    | interval bounds =>
      change (if bounds.lo ≤ bounds.hi then
          Except.ok (ClassItem.range x y, RustCharsetAlphabet.clipped policy.alphabet (normalized im [bounds]))
        else Except.ok (ClassItem.range x y, [])) = _
      by_cases ordered : bounds.lo ≤ bounds.hi
      · rw [ite_eq_left ordered]
        rw [normalized_exact, ClassCompilation.lower,
          ShorthandRoute.lower_checked_exact, MatchRelB2MirEndpoint.itemRanges]
        simp [RustCharsetAlphabet.encodeClass, ordered, Except.map, Pure.pure, Except.pure]
      · rw [ite_eq_right ordered, ClassCompilation.lower, ShorthandRoute.lower_checked_exact,
          MatchRelB2MirEndpoint.itemRanges]
        simp [RustCharsetAlphabet.encodeClass, ordered, Except.map, Pure.pure, Except.pure]
    | union | inter | complement | universal => rfl

private theorem lowered (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (invert : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.classes.sh.esc policy s i = .ok (invert, walked)) :
    walked.entries.mapM (ClassCompilation.lower im.classes a policy) =
      .ok (walked.entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) := by
  let base := im.classes.sh.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, walked) :=
    ((EscapeRoute.entries_exact im.classes.sh.esc policy s i).trans
      (ClassRoute.entries_exact im.classes.sh.esc.cls policy s i)).symm.trans read
  apply ClassCompilation.lower_all
  rw [ShorthandRoute.lower_checked_exact, ← ClassEscape.lower_exact base]
  exact ClassEscape.lower_all base a policy s.state.input i invert walked good

def finish (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (invert : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.classes.sh.esc policy s i = .ok (invert, walked)) :
    Option (Except ClassFault (List Interval)) :=
  let prepared := walked.entries.mapM (lower im a policy)
  have exactRun : prepared =
      .ok (walked.entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) := by
    dsimp only [prepared]
    rw [lower_exact]
    exact lowered im a policy s i invert walked read
  executeClass im.program im.classes.program im.classes.sh.program policy.alphabet invert
    (confirmed prepared ⟨_, exactRun⟩)

theorem finish_exact (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (invert : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.classes.sh.esc policy s i = .ok (invert, walked)) :
    finish im a policy s i invert walked read = ClassCompilation.finish im.classes a policy s i invert walked read := by
  have made : walked.entries.mapM (lower im a policy) =
      .ok (walked.entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) := by
    rw [lower_exact]
    exact lowered im a policy s i invert walked read
  unfold finish ClassCompilation.finish
  dsimp only
  rw [confirmed_ok _ _ made _, confirmed_ok _ _ (lowered im a policy s i invert walked read) _,
    class_execution_exact]

def ranges (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match read : EscapeRoute.entries im.classes.sh.esc policy s i with
  | .error e => .error e
  | .ok (invert, walked) =>
    match finish im a policy s i invert walked read with
    | some (.ok result) => .ok (result, walked.stop)
    | _ => .error (abortAt s.state.input i)

theorem ranges_exact (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ranges im a policy s i = ClassCompilation.ranges im.classes a policy s i := by
  simp only [ranges, ClassCompilation.ranges, finish_exact]
  rfl

def classNode (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((ClassCompilation.ranges_exact im.classes a policy s i).trans
        ((ShorthandRoute.ranges_exact im.classes.sh a policy s i).trans
          ((EscapeRoute.ranges_exact im.classes.sh.esc a policy s i).trans
            ((ClassRoute.ranges_exact im.classes.sh.esc.cls a policy s i).trans
              ((ClassEscape.ranges_exact im.classes.sh.esc.cls.cursor.lexical.parser a policy s.state.input i).trans
                (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i)))))))

theorem class_node_exact (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    classNode im a policy s i = ClassCompilation.classNode im.classes a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def dispatch (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  if im.classes.sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character = 16 then
    classNode im a policy s i
  else ClassCompilation.dispatch im.classes a policy s alt i next e

theorem dispatch_exact (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = ClassCompilation.dispatch im.classes a policy s alt i next e := by
  unfold dispatch
  split
  · rename_i bracket
    rw [ClassCompilation.dispatch, bracket, class_node_exact]
    rfl
  · rfl

def atom (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let base := im.classes.sh.esc.cls.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.classes.sh.esc.cls.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget base.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget base.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Normalization.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) :
    atom im a policy s alt = ClassCompilation.atom im.classes a policy s alt := by
  funext i
  simp only [atom, ClassCompilation.atom, dispatch_exact]
  rfl

def layer (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => ClassCompilation.layer im.classes a policy s 0
  | n + 1 =>
    let prev := layer im a policy s n
    let cursor := im.classes.sh.esc.cls.cursor
    ⟨atom im a policy s prev.alt, CursorRoute.sequenceStep cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches cursor s.state prev.cat prev.branches,
      CursorRoute.alternate cursor s.state prev.cat prev.branches⟩

theorem layer_exact (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (fuel : Nat) :
    layer im a policy s fuel = ClassCompilation.layer im.classes a policy s fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, ClassCompilation.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recurse im a policy s = ClassCompilation.recurse im.classes a policy s := by
  simp only [recurse, ClassCompilation.recurse, layer_exact]
  rfl

def inner (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let cursor := im.classes.sh.esc.cls.cursor
  let parser := cursor.lexical.parser.base
  match recurse im a policy s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Normalization.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    inner im a policy s = ClassCompilation.inner im.classes a policy s := by
  simp only [inner, ClassCompilation.inner, recurse_exact]
  rfl

def parse (im : Normalization.Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    let cls := im.classes.sh.esc.cls
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted cls.cursor.lexical.parser.base.parser e)
  else none

theorem parse_substitute (im : Normalization.Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = ClassCompilation.parse im.classes cfg input := by
  unfold parse ClassCompilation.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width]
    simp only [inner_exact]
    rfl
  · rw [dite_eq_right width, dite_eq_right width]

theorem parse_exact (im : Normalization.Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (parse_substitute im cfg input).trans (ClassCompilation.parse_exact im.classes cfg input width)

structure Certificate (files : PublicPin.Files) where
  decoded : DecodedMatch.Certificate files
  normalization : Normalization.Image decoded.base.prior.base.shared.outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← DecodedMatch.certify files
  let classes ← ClassCompilation.attach (DecodedMatch.parser base)
  return ⟨base, ← Normalization.attach classes⟩

variable {files : PublicPin.Files}

def parser (c : Certificate files) :
    Normalization.Image c.decoded.base.prior.base.shared.outer.core.exec.base.report.text :=
  {c.normalization with classes := {c.normalization.classes with sh := DecodedMatch.parser c.decoded}}

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option MatchPipeline.Prepared := do
  let base := c.decoded.base
  match ← parse (parser c) cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let graph ← ConstructorRoute.fromExpr base.nodes base.prior.base.shared.compiler
      base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree, graph)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = DecodedMatch.prepare c.decoded rs cfg pattern := by
  simp only [prepare, DecodedMatch.prepare, parse_substitute, ClassCompilation.substitute]
  rfl

/-- The prepared graph uses the normalized class labels. The same graph
and subject go to the decoded timed worker and witness validation. -/
def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun graph =>
    DecodedMatch.analyzePrepared c.decoded rs time cfg graph input).bind
      (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = DecodedMatch.execute c.decoded rs time cfg pattern input := by
  rw [execute, DecodedMatch.execute, prepare_exact]

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (DecodedMatch.public_eq c.decoded domain)

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact]
  exact DecodedMatch.complete c.decoded domain

/-- Both rejection arms use the exact frontend diagnostic before any graph
or timed worker is invoked. The subject and its budgets are unrestricted. -/
theorem early (c : Certificate files) (width : pattern.utf8ByteSize < 2^64)
    {error : FrontendError} (failed : Parse.run cfg pattern = .error error) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error error) := by
  rw [execute_exact, DecodedMatch.early c.decoded width failed]

end RegexRel.SourceMatch.Trust.ClassMatch
