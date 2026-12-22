module

public import RegexRel.SourceMatch.Trust.SetPrimitive

/-! Carry the decoded set loops through stand-alone shorthand escapes,
bracket members and the final publication of a bracket class. The parser
feeds those intervals to the same graph constructor and Match worker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetMatch

open MatchRelA3Charset (ClassFault SetFault)
open MatchRelB2MirEndpoint (Address confirmed_ok)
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
open ShorthandRoute (CallFault)

variable {mir : String}

def complement (ops : SetPrimitive.Program) (norm : ClassMatch.Normalization.Program)
    (sh : ShorthandRoute.Program) (alphabet : Alphabet) (ranges : List Interval) :
    Option (Except SetFault (List Interval)) := do
  let domain ← ClassMatch.domain norm sh alphabet
  return if sh.universeRight then SetPrimitive.subtract ops ranges domain
    else SetPrimitive.subtract ops domain ranges

theorem complement_exact (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (ranges : List Interval) :
    complement ops.program norm.program norm.classes.sh.program alphabet ranges =
      ShorthandRoute.complement norm.classes.sh.program alphabet ranges := by
  simp only [complement, ShorthandRoute.complement, ClassMatch.domain_exact, SetPrimitive.subtract_exact]

def produce (ops : SetPrimitive.Program) (norm : ClassMatch.Normalization.Program)
    (sh : ShorthandRoute.Program) (arm : ShorthandRoute.Arm) (alphabet : Alphabet)
    (allocation : Option UInt64) : Option (Except CallFault (List Interval)) := do
  let base := (ShorthandRoute.construct sh allocation arm.kind).mapError Sum.inl
  guard (arm.optionDest == 21 && arm.next == 31)
  match arm.negate with
  | none =>
    guard (arm.optionArg == arm.dest && arm.dropLocal.isNone)
    return base
  | some neg =>
    guard (neg.base == arm.dest && neg.borrowArg == neg.borrow &&
      neg.parserLocal == 1 && neg.configField == 3 && neg.configLocal == neg.config &&
      neg.alphabetField == 0 && neg.alphabetArg == neg.alphabet && neg.output != arm.dest &&
      arm.optionArg == neg.output && arm.dropLocal == some arm.dest)
    match base with
    | .error fault => return .error fault
    | .ok live => (complement ops norm sh alphabet live).map (Except.mapError Sum.inr)

theorem produce_exact (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (arm : ShorthandRoute.Arm) (alphabet : Alphabet) (allocation : Option UInt64) :
    produce ops.program norm.program norm.classes.sh.program arm alphabet allocation =
      ShorthandRoute.Arm.produce norm.classes.sh.program arm alphabet allocation := by
  simp only [produce, ShorthandRoute.Arm.produce, complement_exact]
  rfl

def runShorthand (ops : SetPrimitive.Program) (norm : ClassMatch.Normalization.Program)
    (sh : ShorthandRoute.Program) (alphabet : Alphabet) (allocation : Option UInt64) (c : Char) :
    Option (Except CallFault (Option (List Interval))) := do
  let label := sh.table.target c
  if label = 15 then
    guard (Parser.branchTarget sh.targets "0" == some 34)
    return .ok none
  else
    let (_, arm) ← sh.arms.find? (·.1 == label)
    if sh.commit.accept sh.targets then
      (produce ops norm sh arm alphabet allocation).map (Except.map some)
    else none

theorem shorthand_exact (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (allocation : Option UInt64) (c : Char) :
    runShorthand ops.program norm.program norm.classes.sh.program alphabet allocation c =
      ShorthandRoute.run norm.classes.sh.program alphabet allocation c := by
  simp only [runShorthand, ShorthandRoute.run, produce_exact]

def publish (ops : SetPrimitive.Program) (norm : ClassMatch.Normalization.Program)
    (p : ClassCompilation.Program) (sh : ShorthandRoute.Program)
    (alphabet : Alphabet) (inverted : Bool) (accum : List Interval) :
    Option (Except SetFault (List Interval)) := do
  let target ← Parser.branchTarget p.finishTest (if inverted then "otherwise" else "0")
  let (_, op) ← p.publish.find? (·.1 == target)
  guard op.live
  match op.action with
  | .complement => complement ops norm sh alphabet accum
  | .clip => (ClassMatch.domain norm sh alphabet).map (fun domain =>
    if p.clipSwapped then SetPrimitive.intersect ops domain accum else SetPrimitive.intersect ops accum domain)

theorem publish_exact (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (accum : List Interval) :
    publish ops.program norm.program norm.classes.program norm.classes.sh.program alphabet inverted accum =
      ClassMatch.publish norm.program norm.classes.program norm.classes.sh.program alphabet inverted accum := by
  simp only [publish, ClassMatch.publish, complement, SetPrimitive.intersect_exact, SetPrimitive.subtract_exact]
  rfl

open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (Bounded NumericMember)
open RustIntervals (Normalized)

theorem publish_captured (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (accum : List Interval) :
    publish ops.program norm.program norm.classes.program norm.classes.sh.program alphabet inverted accum =
      some (if inverted then
        MatchRelA3Charset.complementCaptured MatchRelA3Charset.pinnedSubtract alphabet accum
      else MatchRelA3Charset.clippedCaptured MatchRelA3Charset.pinnedIntersect alphabet accum) := by
  rw [publish_exact, ClassMatch.publish_exact, norm.classes.expected, norm.classes.sh.expected,
    ClassCompilation.publish_exact]

/-- The class's published vector is normalized and admits exactly the
expected scalars. Neither route emits entries in the surrogate gap. -/
theorem published_membership (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (accum : List Interval)
    (bounded : Bounded u32Max accum) (ordered : Normalized accum) :
    ∃ out,
      publish ops.program norm.program norm.classes.program norm.classes.sh.program alphabet inverted accum =
        some (.ok out) ∧
      Bounded u32Max out ∧ Normalized out ∧
      (∀ letter, RustIntervals.test out letter =
        (alphabet.admits letter &&
          (if inverted then !RustIntervals.test accum letter else RustIntervals.test accum letter))) ∧
      ∀ value, 0xD800 ≤ value → value ≤ 0xDFFF → ¬ NumericMember out value := by
  rw [publish_captured]
  cases inverted with
  | false =>
    have fits : accum.length < 2^64 :=
      (MatchRelA3Charset.normalized_interval_count _ bounded ordered).trans_lt (by decide)
    obtain ⟨out, returned, bounds, normal, members, gap⟩ :=
      MatchRelA3Charset.captured_clip_membership alphabet accum fits bounded ordered
    exact ⟨out, congrArg some returned, bounds, normal, members, gap⟩
  | true =>
    obtain ⟨out, returned, bounds, normal, members, gap⟩ :=
      MatchRelA3Charset.captured_complement_membership alphabet accum bounded ordered
    exact ⟨out, congrArg some returned, bounds, normal, members, gap⟩

def executeClass (ops : SetPrimitive.Program) (norm : ClassMatch.Normalization.Program)
    (p : ClassCompilation.Program) (sh : ShorthandRoute.Program) (alphabet : Alphabet) (inverted : Bool)
    (items : List (ClassItem × List Interval)) : Option (Except ClassFault (List Interval)) := do
  guard (p.init == 9 && p.initEdge == 10)
  match ← ClassCompilation.accumulate p [] items with
  | .error e => return .error (.merge e)
  | .ok accum => (publish ops norm p sh alphabet inverted accum).map (Except.mapError .finish)

theorem class_execution_exact (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (items : List (ClassItem × List Interval)) :
    executeClass ops.program norm.program norm.classes.program norm.classes.sh.program alphabet inverted items =
      ClassMatch.executeClass norm.program norm.classes.program norm.classes.sh.program alphabet inverted items := by
  simp only [executeClass, ClassMatch.executeClass, publish_exact]
  rfl

structure Image (mir : String) where
  norm : ClassMatch.Normalization.Image mir
  ops : SetPrimitive.Image mir

def attach (norm : ClassMatch.Normalization.Image mir) : Option (Image mir) := do
  return ⟨norm, ← SetPrimitive.attach norm.classes⟩

def decode (mir : String) : Option (Image mir) := do
  let p ← SetPrimitive.candidate mir
  guard (decide (p = SetPrimitive.canonical))
  (ClassMatch.Normalization.decode mir).bind attach

private theorem run_policy_exact (im : Image mir) (a : Address) (policy : Policy) (inside : Bool) (c : Char) :
    runShorthand im.ops.program im.norm.program im.norm.classes.sh.program policy.alphabet (some a.value) c =
      some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape inside c)).map
        (RustCharsetAlphabet.encodeClass policy.alphabet))) := by
  rw [shorthand_exact, im.norm.classes.sh.expected, ShorthandRoute.run_policy_exact policy a inside]

def escapeNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  let sh := im.norm.classes.sh
  let fallback := EscapeRoute.escapeNode sh.esc a policy s i
  match got : ClassRoute.take sh.esc.cls.cursor.program s.state (i + 1) with
  | none => fallback
  | some (e, _) =>
    match ranges : runShorthand im.ops.program im.norm.program sh.program policy.alphabet (some a.value) e.character with
    | some (.ok (some intervals)) =>
      have read : (RustParserStream.peek s.state.input (i + 1)).map (·.character) = some e.character := by
        rw [ClassRoute.take_exact sh.esc.cls s] at got
        cases present : RustParserStream.peek s.state.input (i + 1) with
        | none => simp [present] at got
        | some x =>
          rw [present] at got
          cases got
          rfl
      have made : (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape false e.character)).map
          (RustCharsetAlphabet.encodeClass policy.alphabet) = some intervals := by
        rw [run_policy_exact im a policy false] at ranges
        exact Except.ok.inj (Option.some.inj ranges)
      .ok (ShorthandRoute.checkedSet policy s.state.input i e.character read intervals made)
    | _ => fallback

theorem escape_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) :
    escapeNode im a policy s i = ShorthandRoute.escapeNode im.norm.classes.sh a policy s i := by
  rw [ShorthandRoute.escape_node_exact]
  unfold escapeNode
  dsimp only
  split
  · rfl
  · split
    · rw [EscapeRoute.escape_node_exact, EscapeRoute.rules,
        ClassEscape.escape_program im.norm.classes.sh.esc.cls.cursor.lexical.parser, Atom.Escape.node_exact,
        MatchRelB2MirEndpoint.escape_node_exact]
      symm
      apply ShorthandRoute.checked_set_exact
    · rfl

def lower (im : Image mir) (a : Address) (policy : Policy) (entry : ClassItem × CharClass) :
    Except CallFault (ClassItem × List Interval) :=
  match entry.1 with
  | .unit (.escaped c) =>
    let regular := RustCharsetAlphabet.encodeClass policy.alphabet entry.2
    let result := (runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
      policy.alphabet (some a.value) c).map (Except.map (fun ranges => ranges.getD regular))
    (result.getD (.error (.inl .allocation))).map (entry.1, ·)
  | _ => ClassMatch.lower im.norm a policy entry

theorem lower_exact (im : Image mir) (a : Address) (policy : Policy) :
    lower im a policy = ClassMatch.lower im.norm a policy := by
  funext entry
  rcases entry with ⟨item, value⟩
  cases item with
  | range => rfl
  | unit unit =>
    cases unit with
    | raw => rfl
    | escaped c =>
      simp only [lower, shorthand_exact, ClassMatch.lower, ClassCompilation.lower,
        ShorthandRoute.lowerChecked, ShorthandRoute.lower]

private theorem lowered (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (invert : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.norm.classes.sh.esc policy s i = .ok (invert, walked)) :
    walked.entries.mapM (ClassMatch.lower im.norm a policy) =
      .ok (walked.entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) := by
  rw [ClassMatch.lower_exact]
  let base := im.norm.classes.sh.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, walked) :=
    ((EscapeRoute.entries_exact im.norm.classes.sh.esc policy s i).trans
      (ClassRoute.entries_exact im.norm.classes.sh.esc.cls policy s i)).symm.trans read
  apply ClassCompilation.lower_all
  rw [ShorthandRoute.lower_checked_exact, ← ClassEscape.lower_exact base]
  exact ClassEscape.lower_all base a policy s.state.input i invert walked good

def finish (im : Image mir) (a : Address) (policy : Policy) (invert : Bool) (walked : ClassWalk) :
    Option (Except ClassFault (List Interval)) := do
  let .ok prepared := walked.entries.mapM (lower im a policy) | none
  executeClass im.ops.program im.norm.program im.norm.classes.program im.norm.classes.sh.program
    policy.alphabet invert prepared

theorem finish_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (invert : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.norm.classes.sh.esc policy s i = .ok (invert, walked)) :
    finish im a policy invert walked = ClassMatch.finish im.norm a policy s i invert walked read := by
  have made := lowered im a policy s i invert walked read
  unfold finish ClassMatch.finish
  dsimp only
  rw [lower_exact, confirmed_ok _ _ made _, made]
  exact class_execution_exact im.ops im.norm _ _ _

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match EscapeRoute.entries im.norm.classes.sh.esc policy s i with
  | .error e => .error e
  | .ok (invert, walked) =>
    match finish im a policy invert walked with
    | some (.ok result) => .ok (result, walked.stop)
    | _ => .error (abortAt s.state.input i)

theorem ranges_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ranges im a policy s i = ClassMatch.ranges im.norm a policy s i := by
  simp only [ranges, ClassMatch.ranges, ← finish_exact im]
  cases EscapeRoute.entries im.norm.classes.sh.esc policy s i with
  | error _ => rfl
  | ok result => cases result; rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((ClassMatch.ranges_exact im.norm a policy s i).trans
        ((ClassCompilation.ranges_exact im.norm.classes a policy s i).trans
          ((ShorthandRoute.ranges_exact im.norm.classes.sh a policy s i).trans
            ((EscapeRoute.ranges_exact im.norm.classes.sh.esc a policy s i).trans
              ((ClassRoute.ranges_exact im.norm.classes.sh.esc.cls a policy s i).trans
                ((ClassEscape.ranges_exact im.norm.classes.sh.esc.cls.cursor.lexical.parser a policy s.state.input i).trans
                  (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i))))))))

theorem class_node_exact (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    classNode im a policy s i = ClassMatch.classNode im.norm a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def dispatch (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  let sh := im.norm.classes.sh
  let target := sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character
  if target = 16 then classNode im a policy s i
  else if target = 14 then escapeNode im a policy s i
  else ClassMatch.dispatch im.norm a policy s alt i next e

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = ClassMatch.dispatch im.norm a policy s alt i next e := by
  dsimp only [dispatch]
  split
  · rename_i bracket
    rw [ClassMatch.dispatch, bracket, class_node_exact]
    rfl
  · rename_i notBracket
    split
    · rename_i escape
      simp [ClassMatch.dispatch, ClassCompilation.dispatch, escape, escape_node_exact]
    · rfl

def atom (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let base := im.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.norm.classes.sh.esc.cls.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget base.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget base.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Result Parsed) :
    atom im a policy s alt = ClassMatch.atom im.norm a policy s alt := by
  funext i
  simp only [atom, ClassMatch.atom, dispatch_exact]
  rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => ClassMatch.layer im.norm a policy s 0
  | n + 1 =>
    let prev := layer im a policy s n
    let cursor := im.norm.classes.sh.esc.cls.cursor
    ⟨atom im a policy s prev.alt, CursorRoute.sequenceStep cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches cursor s.state prev.cat prev.branches,
      CursorRoute.alternate cursor s.state prev.cat prev.branches⟩

theorem layer_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (fuel : Nat) :
    layer im a policy s fuel = ClassMatch.layer im.norm a policy s fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, ClassMatch.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recurse im a policy s = ClassMatch.recurse im.norm a policy s := by
  simp only [recurse, ClassMatch.recurse, layer_exact]
  rfl

def inner (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let cursor := im.norm.classes.sh.esc.cls.cursor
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

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    inner im a policy s = ClassMatch.inner im.norm a policy s := by
  simp only [inner, ClassMatch.inner, recurse_exact]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    let cls := im.norm.classes.sh.esc.cls
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted cls.cursor.lexical.parser.base.parser e)
  else none

theorem parse_substitute (im : Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = ClassMatch.parse im.norm cfg input := by
  unfold parse ClassMatch.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width]
    simp only [inner_exact]
    rfl
  · rw [dite_eq_right width, dite_eq_right width]

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (parse_substitute im cfg input).trans (ClassMatch.parse_exact im.norm cfg input width)

structure Certificate (files : PublicPin.Files) where
  base : ClassMatch.Certificate files
  ops : SetPrimitive.Image base.decoded.base.prior.base.shared.outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ClassMatch.certify files
  return ⟨base, ← SetPrimitive.attach base.normalization.classes⟩

variable {files : PublicPin.Files}

def parser (c : Certificate files) :
    Image c.base.decoded.base.prior.base.shared.outer.core.exec.base.report.text :=
  ⟨ClassMatch.parser c.base, c.ops⟩

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option MatchPipeline.Prepared := do
  let base := c.base.decoded.base
  match ← parse (parser c) cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let graph ← ConstructorRoute.fromExpr base.nodes base.prior.base.shared.compiler
      base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree, graph)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = ClassMatch.prepare c.base rs cfg pattern := by
  simp only [prepare, ClassMatch.prepare, parse_substitute]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun graph =>
    DecodedMatch.analyzePrepared c.base.decoded rs time cfg graph input).bind
      (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = ClassMatch.execute c.base rs time cfg pattern input := by
  rw [execute, ClassMatch.execute, prepare_exact]

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (ClassMatch.public_eq c.base domain)

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact]
  exact ClassMatch.complete c.base domain

theorem early (c : Certificate files) (width : pattern.utf8ByteSize < 2^64)
    {error : FrontendError} (failed : Parse.run cfg pattern = .error error) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error error) := by
  rw [execute_exact, ClassMatch.early c.base width failed]

/-- Every successful typed member contributes a bounded, normalized interval
vector. This gives enough machine index room at each merge and at the final
intersection, even when the member count is unbounded. The assembled vector
is returned including when the result is empty. -/
theorem execute_class_admitted (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (items : List (ClassItem × List Interval))
    (admitted : ∀ item ∈ items, Bounded u32Max item.2 ∧ Normalized item.2) :
    let accum := (items.map Prod.snd).foldl (RustCharsetUnion.union u32Max) []
    ∃ out,
      executeClass ops.program norm.program norm.classes.program norm.classes.sh.program alphabet inverted items =
        some (.ok out) ∧
      Bounded u32Max out ∧ Normalized out ∧
      (∀ letter, RustIntervals.test out letter =
        (alphabet.admits letter &&
          (if inverted then !RustIntervals.test accum letter else RustIntervals.test accum letter))) ∧
      ∀ value, 0xD800 ≤ value → value ≤ 0xDFFF → ¬ NumericMember out value := by
  dsimp only
  have ready : Bounded u32Max [] ∧ Normalized [] := by
    simp [Bounded, Normalized, RustIntervals.WellFormed]
  have members : ∀ values ∈ items.map Prod.snd, Bounded u32Max values ∧ Normalized values := by
    intro values present
    obtain ⟨entry, found, rfl⟩ := List.mem_map.mp present
    exact admitted entry found
  obtain ⟨accumulated, bounds, normal⟩ := MatchRelA3Charset.bounded_class_accumulate
    (items.map Prod.snd) [] ready members
  obtain ⟨out, returned, outBounds, outNormal, test, gap⟩ :=
    published_membership ops norm alphabet inverted _ bounds normal
  have merged : ClassCompilation.accumulate norm.classes.program [] items = some (.ok
      ((items.map Prod.snd).foldl (RustCharsetUnion.union u32Max) [])) := by
    rw [norm.classes.expected, ClassCompilation.accumulate_exact, accumulated]
  have initialized : (norm.classes.program.init == 9 && norm.classes.program.initEdge == 10) = true := by
    rw [norm.classes.expected]
    rfl
  refine ⟨out, ?_, outBounds, outNormal, test, gap⟩
  simp [executeClass, initialized, merged, returned, guard, Bind.bind, Option.bind, Except.mapError]

/-- Once the checked scanner has returned its typed entries, their decoded
construction has a successful return and yields the exact published class.
This eliminates the class merge, width and subtraction fault branches on
successfully scanned inputs. -/
theorem finish_scanned (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (inverted : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.norm.classes.sh.esc policy s i = .ok (inverted, walked)) :
    finish im a policy inverted walked = some (.ok (RustParserClass.finish policy inverted walked.entries)) := by
  let base := im.norm.classes.sh.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (inverted, walked) :=
    ((EscapeRoute.entries_exact im.norm.classes.sh.esc policy s i).trans
      (ClassRoute.entries_exact im.norm.classes.sh.esc.cls policy s i)).symm.trans read
  have admitted := (MatchRelB2MirClassRefine.captured_class_entries policy s.state.input i inverted walked
    ((ClassEscape.entries_exact base policy s.state.input i).symm.trans good)).2
  unfold finish
  rw [lower_exact, lowered im a policy s i inverted walked read]
  change executeClass im.ops.program im.norm.program im.norm.classes.program im.norm.classes.sh.program
    policy.alphabet inverted (walked.entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) = _
  rw [class_execution_exact im.ops im.norm, ClassMatch.class_execution_exact im.norm,
    im.norm.classes.expected, im.norm.classes.sh.expected, ClassCompilation.execute_exact]
  simpa only [List.map_map, Function.comp_def] using congrArg some
    (MatchRelA3Charset.captured_class_exact policy inverted walked.entries admitted)

theorem ranges_scanned (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (inverted : Bool) (walked : ClassWalk)
    (read : EscapeRoute.entries im.norm.classes.sh.esc policy s i = .ok (inverted, walked)) :
    ranges im a policy s i = .ok (RustParserClass.finish policy inverted walked.entries, walked.stop) := by
  simp only [ranges, read, finish_scanned im a policy s i inverted walked read]

end RegexRel.SourceMatch.Trust.CharsetMatch
