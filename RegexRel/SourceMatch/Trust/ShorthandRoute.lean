module

public import RegexRel.SourceMatch.Trust.EscapeRoute

/-! Normal-return execution of the six shorthand constructor calls and
their complement and expression continuations. The vector layout, interval
normalizer and subtraction loop use the existing interval contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ShorthandRoute

open PublicPin (Body pin56705 pin29704 pin29716 pin29807 pin30663 pin33110
  pin33139 pin33160 pin33173 pin33195)
open RegexSourceLanguage (Policy ClassItem)
open RustParserStream (Entry sourceSpan)
open RustParserRecursive (Parsed)
open RustAstAdapter (Span)
open RustParserClass (ClassWalk)
open MatchRelB2MirEndpoint (Address confirmed confirmed_ok)
open MatchRelA3Charset (Fault SetFault pinnedDigits pinnedWord pinnedSpace intervalBox
  pinnedNormalize pinnedSubtract pinnedUnion pinnedIntersect prepareCapturedClass)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open ParserSites (Result Layer abortAt)

inductive Kind where
  | digits | word | space
  deriving DecidableEq, Repr

structure Negate where
  borrow : Nat
  base : Nat
  config : Nat
  parserLocal : Nat
  configField : Nat
  alphabet : Nat
  configLocal : Nat
  alphabetField : Nat
  output : Nat
  borrowArg : Nat
  alphabetArg : Nat
  resume : Nat
  deriving DecidableEq, Repr

structure Arm where
  kind : Kind
  dest : Nat
  resume : Nat
  negate : Option Negate
  optionDest : Nat
  optionArg : Nat
  dropLocal : Option Nat
  next : Nat
  deriving DecidableEq, Repr

structure Commit where
  optionLocal : Nat
  optionTag : Nat
  setLocal : Nat
  fromOption : Nat
  kindLocal : Nat
  fromSet : Nat
  exprLocal : Nat
  fromKind : Nat
  spanLocal : Nat
  resume : Nat
  fromExpr : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Program where
  table : Atom.Table
  targets : Atom.Targets
  arms : List (Nat × Arm)
  commit : Commit
  digits : Char × Char
  word : List (UInt32 × UInt32)
  space : List (UInt32 × UInt32)
  ascii : List Interval
  unicode : List Interval
  domain : Atom.Targets
  universeRight : Bool
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨Atom.Escape.canonical.shorthand, Atom.Escape.canonical.setTest,
    [(16, ⟨.space, 35, 29, some ⟨34, 35, 63, 1, 3, 36, 63, 0, 33, 34, 36, 30⟩, 21, 33, some 35, 31⟩),
     (17, ⟨.space, 32, 28, none, 21, 32, none, 31⟩),
     (18, ⟨.word, 30, 26, some ⟨29, 30, 62, 1, 3, 31, 62, 0, 28, 29, 31, 27⟩, 21, 28, some 30, 31⟩),
     (19, ⟨.word, 27, 25, none, 21, 27, none, 31⟩),
     (20, ⟨.digits, 25, 23, some ⟨24, 25, 61, 1, 3, 26, 61, 0, 23, 24, 26, 24⟩, 21, 23, some 25, 31⟩),
     (21, ⟨.digits, 22, 22, none, 21, 22, none, 31⟩)],
    ⟨21, 37, 38, 21, 40, 38, 39, 40, 17, 33, 39, 63⟩, ('0', '9'),
    pinnedWord.endpoints, pinnedSpace.endpoints, [⟨0, 127⟩],
    [⟨0, 55295⟩, ⟨57344, 1114111⟩], [("0", 3), ("1", 2), ("otherwise", 1)], false⟩

def block (rows : List String) (label : Nat) : Option (List String) := do
  let start ← rows.findIdx? (· == ("    bb" ++ toString label ++ ": {"))
  return ((rows.drop (start + 1)).takeWhile (· != "    }")).map (fun l => (l.drop 8).toString)

def edgeText (line first last : String) : Option String := do
  guard (line.startsWith first && line.endsWith last && first.length + last.length ≤ line.length)
  return ((line.drop first.length).toString.dropEnd last.length).toString

def fields (line : String) (first last : String) (breaks : List String) : Option (List Nat) := do
  let middle ← edgeText line first last
  let pieces ← breaks.foldlM (fun (parts, tail) sep => do
    let [a, b] := tail.splitOn sep | none
    return (a :: parts, b)) ([], middle)
  (pieces.2 :: pieces.1).reverse.mapM String.toNat?

def readKind : String → Option Kind
  | "digits" => some .digits
  | "word" => some .word
  | "space" => some .space
  | _ => none

def readNegate (lines : List String) : Option Negate := do
  let [borrow, config, alphabet, call] := lines | none
  let [r, base] ← fields borrow "_" ";" [" = &_"] | none
  let [cfg, self, field] ← fields config "_" ": &config::Config);" [" = no_retag copy ((*_", ")."] | none
  let [a, sourceSlot, projection] ← fields alphabet "_" ": config::Alphabet);" [" = copy ((*_", ")."] | none
  let [dest, refArg, alphabetArg, edge] ← fields call "_" ", unwind unreachable];"
    [" = CharSet::complement(move _", ", move _", ") -> [return: bb"] | none
  return ⟨r, base, cfg, self, field, a, sourceSlot, projection, dest, refArg, alphabetArg, edge⟩

def readFinish (lines : List String) : Option (Nat × Nat × Option Nat × Nat) := do
  let [pack, edge] := lines | none
  let [opt, value] ← fields pack "_" ");" [" = std::option::Option::<CharSet>::Some(move _"] | none
  if edge.startsWith "drop(_" then
    let [dropSlot, next] ← fields edge "drop(_" ", unwind unreachable];" [") -> [return: bb"] | none
    return (opt, value, some dropSlot, next)
  else
    let next ← (← edgeText edge "goto -> bb" ";").toNat?
    return (opt, value, none, next)

def readArm (rows : List String) (label : Nat) : Option Arm := do
  let [call] ← block rows label | none
  let [dest, rest] := call.splitOn " = CharSet::ascii_" | none
  let [kind, edge] := rest.splitOn "() -> [return: bb" | none
  let register ← (← edgeText dest "_" "").toNat?
  let resume ← (← edgeText edge "" ", unwind unreachable];").toNat?
  let lines ← block rows resume
  match readNegate lines with
  | some neg =>
    let (opt, arg, release, next) ← (← block rows neg.resume) |> readFinish
    return ⟨← readKind kind, register, resume, some neg, opt, arg, release, next⟩
  | none =>
    let (opt, arg, release, next) ← readFinish lines
    return ⟨← readKind kind, register, resume, none, opt, arg, release, next⟩

def readCommit (rows : List String) : Option Commit := do
  let [discrim, _] ← block rows 31 | none
  let [tag, opt] ← fields discrim "_" ");" [" = discriminant(_"] | none
  let [project, kind, call] ← block rows 32 | none
  let [dest, source] ← fields project "_" " as Some).0: charset::CharSet);" [" = move ((_"] | none
  let [k, value] ← fields kind "_" ");" [" = ExprKind::CharSet(copy _"] | none
  let [result, arg, span, resume] ← fields call "_" ", unwind unreachable];"
    [" = Expr::new(move _", ", copy _", ") -> [return: bb"] | none
  let [ret, goto] ← block rows resume | none
  let sourceSlot ← (← edgeText ret "_0 = Result::<Expr, FrontendError>::Ok(move _" ");").toNat?
  let next ← (← edgeText goto "goto -> bb" ";").toNat?
  return ⟨opt, tag, dest, source, k, value, result, arg, span, resume, sourceSlot, next⟩

def readDigits (rows : List String) : Option (Char × Char) := do
  let [call] ← block rows 0 | none
  let data ← edgeText call "_0 = CharSet::from_interval(const '" "') -> [return: bb1, unwind unreachable];"
  let [a, b] := data.splitOn "', const '" | none
  return (← EscapeRoute.charLiteral a, ← EscapeRoute.charLiteral b)

def readCell (rows : List String) (label : Nat) : Option (Nat × (UInt32 × UInt32)) := do
  let [first, second, call] ← block rows label | none
  let cast := fun line => do
    let midd ← edgeText line "_" "' as u32 (IntToInt);"
    let [slot, c] := midd.splitOn " = const '" | none
    return (← slot.toNat?, (← EscapeRoute.charLiteral c).toNat.toUInt32)
  let (lo, a) ← cast first
  let (hi, b) ← cast second
  let [result, fromLo, fromHi, next] ← fields call "_" ", unwind unreachable];"
    [" = Interval::new(move _", ", move _", ") -> [return: bb"] | none
  guard (lo == fromLo && hi == fromHi && next == label + 1)
  return (result, (a, b))

def readArray (rows : List String) (cells allocWrite : Nat) : Option (List (UInt32 × UInt32)) := do
  let [allocation] ← block rows 0 | none
  guard (allocation == s!"_2 = Box::<[Interval; {cells}]>::new_uninit() -> [return: bb1, unwind unreachable];")
  let built ← (List.range cells).mapM (fun i => readCell rows (i + 1))
  let [write, _] ← block rows allocWrite | none
  let [_type, values] := write.splitOn "]) = [" | none
  let total ← edgeText values "" "];"
  let places ← (total.splitOn ", ").mapM (fun s => (edgeText s "move _" "").bind String.toNat?)
  guard (places.length == cells)
  places.mapM (fun slot => (built.find? (fun item => item.1 == slot)).map Prod.snd)

def readDomain (rows : List String) : Option (List Interval) :=
  (rows.filter (·.contains " = Interval { start: const ")).mapM (fun line => do
    let [_, sourceSlot, ceiling] ← fields line "        _" "_u32 };" [" = Interval { start: const ", "_u32, end: const "] | none
    guard (sourceSlot < 2^32 && ceiling < 2^32)
    return ⟨sourceSlot, ceiling⟩)

def readComplement (rows : List String) : Option Bool := do
  let [entry] ← block rows 0 | none
  let [clone] ← block rows 1 | none
  let [normalize] ← block rows 2 | none
  let [borrow, subtract] ← block rows 3 | none
  let [release] ← block rows 4 | none
  guard (entry == "_5 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];" &&
    clone == "_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];" &&
    normalize == "_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];" &&
    borrow == "_6 = &_3;" && release == "drop(_3) -> [return: bb5, unwind unreachable];")
  if subtract == "_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];" then
    some false
  else if subtract == "_0 = CharSet::subtract(copy _1, move _6) -> [return: bb4, unwind unreachable];" then
    some true
  else none

def candidate (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let code := fun (body : Body) => Artifact.rows (body.codeAt image)
  let escape := code pin56705
  let [selector] ← block escape 14 | none
  let table ← Atom.parseTable "switchInt(copy _14) -> [" selector
  let targets ← Parser.branchPairs escape 37
  let arms ← [16, 17, 18, 19, 20, 21].mapM (fun label => do return (label, ← readArm escape label))
  return ⟨table, targets, arms, ← readCommit escape, ← readDigits (code pin29704),
    ← readArray (code pin29716) 4 9, ← readArray (code pin29807) 2 7,
    ← readDomain (code pin33160), ← readDomain (code pin33195), ← Parser.branchPairs (code pin33110) 2,
    ← readComplement (code pin30663)⟩

def bodies : List Body :=
  [pin29704, pin29716, pin29807, pin30663, pin33110, pin33139, pin33160, pin33173, pin33195]

structure Image (mir : String) where
  esc : EscapeRoute.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir)

def attach {mir : String} (esc : EscapeRoute.Image mir) : Option (Image mir) := do
  let p ← match h : candidate mir with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if expected : p.val = canonical then
    if checked : PublicPin.checkImage mir.toUTF8 bodies = true then
      return ⟨esc, p.val, p.property, expected, fun _ mem => (PublicPin.image_iff.mp checked).read mem⟩
    else none
  else none

def decode (mir : String) : Option (Image mir) := do
  let p ← candidate mir
  guard (decide (p = canonical))
  (EscapeRoute.decode mir).bind attach

abbrev CallFault := Fault ⊕ SetFault

def construct (p : Program) (address : Option UInt64) : Kind → Except Fault (List Interval)
  | .digits => (⟨RustDebugChar.ofChar p.digits.1, RustDebugChar.ofChar p.digits.2⟩ :
      MatchRelA3Charset.DigitProgram).execute address
  | .word => (⟨4, p.word⟩ : MatchRelA3Charset.ShorthandArray).execute address
  | .space => (⟨2, p.space⟩ : MatchRelA3Charset.ShorthandArray).execute address

def domainRanges (p : Program) (alphabet : Alphabet) : Option (List Interval) :=
  match Parser.branchTarget p.domain (if alphabet = .ascii then "0" else "1") with
  | some 3 => some (pinnedNormalize.run p.ascii)
  | some 2 => some (pinnedNormalize.run p.unicode)
  | _ => none

def complement (p : Program) (alphabet : Alphabet) (ranges : List Interval) :
    Option (Except SetFault (List Interval)) := do
  let width ← domainRanges p alphabet
  return if p.universeRight then pinnedSubtract.execute ranges width
    else pinnedSubtract.execute width ranges

/-- The caller owns one initialized base slot at the first return.
The borrowed reference must select that slot. The complement's result is
independently owned, and the base must be dropped before the caller joins
the common Option block. The model tracks these slots, without modelling
Rust's allocator or provenance. -/
def Arm.produce (p : Program) (arm : Arm) (alphabet : Alphabet) (allocation : Option UInt64) :
    Option (Except CallFault (List Interval)) := do
  let base := (construct p allocation arm.kind).mapError Sum.inl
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
    | .ok live => (complement p alphabet live).map (Except.mapError Sum.inr)

/-- Project the initialized Some payload through ExprKind and Expr.
The terminating expression owns the consumed value. -/
def Commit.accept (p : Commit) (targets : Atom.Targets) : Bool :=
  p.optionLocal == 21 && p.optionTag == 37 && Parser.branchTarget targets "1" == some 32 &&
  p.fromOption == p.optionLocal && p.fromSet == p.setLocal && p.fromKind == p.kindLocal &&
  p.spanLocal == 17 && p.fromExpr == p.exprLocal && p.next == 63

def run (p : Program) (alphabet : Alphabet) (allocation : Option UInt64) (c : Char) :
    Option (Except CallFault (Option (List Interval))) := do
  let label := p.table.target c
  if label = 15 then
    guard (Parser.branchTarget p.targets "0" == some 34)
    return .ok none
  else
    let (_, arm) ← p.arms.find? (·.1 == label)
    if p.commit.accept p.targets then (arm.produce p alphabet allocation).map (Except.map some)
    else none

theorem universe_exact (alphabet : Alphabet) :
    domainRanges canonical alphabet = some (pinnedNormalize.run (MatchRelA3Charset.pinnedAlphabet.intervals alphabet)) := by
  cases alphabet <;> rfl

theorem complement_exact (alphabet : Alphabet) (ranges : List Interval) :
    complement canonical alphabet ranges =
      some (MatchRelA3Charset.complementCaptured pinnedSubtract alphabet ranges) := by
  rw [complement, universe_exact]
  rfl

open MatchRelB2MirShorthand (ClassCall Plan)

theorem run_exact (policy : Policy) (allocation : Option UInt64) (c : Char) :
    run canonical policy.alphabet allocation c =
      some (MatchRelB2MirShorthandCaptured.captured.run policy allocation c) := by
  have invert (kind : Kind) (call : ClassCall)
      (rel : construct canonical allocation kind = call.construct allocation) :
      (match (construct canonical allocation kind).mapError (Sum.inl : Fault → CallFault) with
        | .error fault => some (.error fault)
        | .ok live => (complement canonical policy.alphabet live).map (Except.mapError Sum.inr))
      = some (do
          let values ← (call.construct allocation).mapError (Sum.inl : Fault → CallFault)
          (MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values).mapError Sum.inr) := by
    rw [rel]
    cases call.construct allocation <;> simp [complement_exact, Bind.bind, Except.bind, Except.mapError]
  have digits := invert .digits .digits rfl
  have word := invert .word .word rfl
  have space := invert .space .space rfl
  rw [MatchRelB2MirShorthandCaptured.captured_operands]
  by_cases d : c = 'd'
  · subst c; rfl
  by_cases D : c = 'D'
  · subst c
    change Option.map (Except.map some) _ = _
    refine (congrArg (Option.map (Except.map some)) digits).trans ?_
    change _ = some (do
      let values ← (ClassCall.digits.construct allocation).mapError (Sum.inl : Fault → CallFault)
      some <$> (MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values).mapError Sum.inr)
    cases ClassCall.digits.construct allocation with
    | error _ => rfl
    | ok values => cases MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values <;> rfl
  by_cases w : c = 'w'
  · subst c; rfl
  by_cases W : c = 'W'
  · subst c
    change Option.map (Except.map some) _ = _
    refine (congrArg (Option.map (Except.map some)) word).trans ?_
    change _ = some (do
      let values ← (ClassCall.word.construct allocation).mapError (Sum.inl : Fault → CallFault)
      some <$> (MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values).mapError Sum.inr)
    cases ClassCall.word.construct allocation with
    | error _ => rfl
    | ok values => cases MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values <;> rfl
  by_cases s : c = 's'
  · subst c; rfl
  by_cases S : c = 'S'
  · subst c
    change Option.map (Except.map some) _ = _
    refine (congrArg (Option.map (Except.map some)) space).trans ?_
    change _ = some (do
      let values ← (ClassCall.space.construct allocation).mapError (Sum.inl : Fault → CallFault)
      some <$> (MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values).mapError Sum.inr)
    cases ClassCall.space.construct allocation with
    | error _ => rfl
    | ok values => cases MatchRelA3Charset.complementCaptured pinnedSubtract policy.alphabet values <;> rfl
  simp [run, canonical, Atom.Escape.canonical, Atom.Table.target, Atom.lookup, d, D, w, W, s, S,
    Plan.run, Plan.select, MatchRelB2MirShorthand.standard, Parser.branchTarget, Pure.pure, Except.pure]

theorem run_policy_exact (policy : Policy) (a : Address) (inside : Bool) (c : Char) :
    run canonical policy.alphabet (some a.value) c =
      some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape inside c)).map
        (RustCharsetAlphabet.encodeClass policy.alphabet))) := by
  rw [run_exact, MatchRelB2MirShorthandRefine.captured_dispatch policy a.value a.aligned a.live inside c,
    MatchRelB2MirEscapeCaptured.captured_escape_operands, MatchRelB2MirEscape.standard_dispatch]

variable {mir : String}

/-- Construct the AST from the interval vector returned by the selected
call, retaining the byte span and scalar cursor from the escape read. -/
def checkedSet (policy : Policy) (input : String) (i : Nat) (code : Char)
    (read : (RustParserStream.peek input (i + 1)).map (·.character) = some code)
    (ranges : List Interval)
    (made : (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape false code)).map
      (RustCharsetAlphabet.encodeClass policy.alphabet) = some ranges) : Parsed :=
  let span := sourceSpan input i (i + 1 + 1)
  have well : RustIntervals.Normalized ranges := by
    cases selected : RegexSourceLanguage.escape false code with
    | error d => simp [selected, MatchRelB2MirShorthandRefine.setOf] at made
    | ok v =>
      cases v with
      | literal c => simp [selected, MatchRelB2MirShorthandRefine.setOf] at made
      | charSet set =>
        have same : RustCharsetAlphabet.encodeClass policy.alphabet set = ranges :=
          Option.some.inj (by simpa only [selected, MatchRelB2MirShorthandRefine.setOf,
            Option.map_some] using made)
        rw [← same]
        have leaf : RustParserLeaves.parseEscape policy false input (i + 1) =
            .ok ⟨.charSet set, span, i + 1 + 1⟩ := by
          cases present : RustParserStream.peek input (i + 1) with
          | none => rw [present] at read; contradiction
          | some e =>
            have scalar : e.character = code := by simpa only [present, Option.map_some, Option.some.injEq] using read
            rw [RustParserLeaves.parseEscape, present]
            simp [scalar, selected, span]
        exact (RustCharsetAlphabet.encode_class_correct policy.alphabet set
          (RustParserLeaves.parsed_escape_set_fits policy false input (i + 1) set span _ leaf)).2.1
  ⟨.charSet ⟨ranges, well.wellFormed, well.separated⟩ span, i + 1 + 1⟩

theorem checked_set_exact (policy : Policy) (input : String) (i : Nat) (code : Char)
    (read : (RustParserStream.peek input (i + 1)).map (·.character) = some code)
    (ranges : List Interval)
    (made : (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape false code)).map
      (RustCharsetAlphabet.encodeClass policy.alphabet) = some ranges) :
    ParserSites.escapeAt policy input i = .ok (checkedSet policy input i code read ranges made) := by
  cases selected : RegexSourceLanguage.escape false code with
  | error d => simp [selected, MatchRelB2MirShorthandRefine.setOf] at made
  | ok v =>
    cases v with
    | literal c => simp [selected, MatchRelB2MirShorthandRefine.setOf] at made
    | charSet set =>
      have same : RustCharsetAlphabet.encodeClass policy.alphabet set = ranges :=
        Option.some.inj (by simpa only [selected, MatchRelB2MirShorthandRefine.setOf,
          Option.map_some] using made)
      have leaf : RustParserLeaves.parseEscape policy false input (i + 1) =
          .ok ⟨.charSet set, sourceSpan input i (i + 1 + 1), i + 1 + 1⟩ := by
        cases present : RustParserStream.peek input (i + 1) with
        | none => rw [present] at read; contradiction
        | some e =>
          have scalar : e.character = code := by simpa only [present, Option.map_some, Option.some.injEq] using read
          rw [RustParserLeaves.parseEscape, present]
          simp [scalar, selected]
      unfold ParserSites.escapeAt RustParserRecursive.escapeNode
      split
      all_goals
        rename_i old
        rw [leaf] at old
        cases old
      unfold ParserSites.annotate checkedSet
      subst ranges
      rfl

def escapeNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  let fallback := EscapeRoute.escapeNode im.esc a policy s i
  match got : ClassRoute.take im.esc.cls.cursor.program s.state (i + 1) with
  | none => fallback
  | some (e, _) =>
    match ranges : run im.program policy.alphabet (some a.value) e.character with
    | some (.ok (some intervals)) =>
      have read : (RustParserStream.peek s.state.input (i + 1)).map (·.character) = some e.character := by
        rw [ClassRoute.take_exact im.esc.cls s] at got
        cases present : RustParserStream.peek s.state.input (i + 1) with
        | none => simp [present] at got
        | some x =>
          rw [present] at got
          cases got
          rfl
      have made : (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape false e.character)).map
          (RustCharsetAlphabet.encodeClass policy.alphabet) = some intervals := by
        rw [im.expected, run_policy_exact policy a false] at ranges
        exact Except.ok.inj (Option.some.inj ranges)
      .ok (checkedSet policy s.state.input i e.character read intervals made)
    | _ => fallback

theorem escape_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) :
    escapeNode im a policy s i = EscapeRoute.escapeNode im.esc a policy s i := by
  unfold escapeNode
  split
  · rfl
  · split
    · rw [EscapeRoute.escape_node_exact, EscapeRoute.rules,
        ClassEscape.escape_program im.esc.cls.cursor.lexical.parser, Atom.Escape.node_exact,
        MatchRelB2MirEndpoint.escape_node_exact]
      symm
      apply checked_set_exact
    · rfl

/-- Use the returned shorthand vector at each committed class unit.
Raw literals and ranges retain the scanner's earlier endpoint checks. -/
def lower (im : Image mir) (a : Address) (policy : Policy) (entry : ClassItem × CharClass) :
    Option (Except CallFault (List Interval)) :=
  let regular := RustCharsetAlphabet.encodeClass policy.alphabet entry.2
  match entry.1 with
  | .unit (.escaped c) => (run im.program policy.alphabet (some a.value) c).map
      (Except.map (fun ranges => ranges.getD regular))
  | _ => some (.ok regular)

theorem lower_exact (im : Image mir) (a : Address) (policy : Policy) (entry : ClassItem × CharClass) :
    lower im a policy entry = some (MatchRelB2MirEndpoint.itemRanges a policy entry) := by
  rcases entry with ⟨item, value⟩
  cases item with
  | range => rfl
  | unit t =>
    cases t with
    | raw => rfl
    | escaped c =>
      simp only [lower, im.expected, run_exact policy, MatchRelB2MirEndpoint.itemRanges]
      cases MatchRelB2MirShorthandCaptured.captured.run policy (some a.value) c <;> rfl

def lowerChecked (im : Image mir) (a : Address) (policy : Policy) (entry : ClassItem × CharClass) :
    Except CallFault (List Interval) :=
  (lower im a policy entry).getD (.error (.inl .allocation))

theorem lower_checked_exact (im : Image mir) (a : Address) (policy : Policy) :
    lowerChecked im a policy = MatchRelB2MirEndpoint.itemRanges a policy := by
  funext entry
  rw [lowerChecked, lower_exact]
  rfl

def finish (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (invert : Bool) (scanned : ClassWalk) (read : EscapeRoute.entries im.esc policy s i = .ok (invert, scanned)) :
    List Interval :=
  let base := im.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, scanned) :=
    ((EscapeRoute.entries_exact im.esc policy s i).trans
      (ClassRoute.entries_exact im.esc.cls policy s i)).symm.trans read
  let encoded := scanned.entries.mapM (lowerChecked im a policy)
  have vec : encoded = .ok (scanned.entries.map
      (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2)) := by
    rw [show encoded = scanned.entries.mapM (lowerChecked im a policy) from rfl,
      lower_checked_exact, ← ClassEscape.lower_exact base]
    exact ClassEscape.lower_all base a policy s.state.input i invert scanned good
  let result := prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet invert
      (confirmed encoded ⟨_, vec⟩)
  have ok : result = .ok (RustParserClass.finish policy invert scanned.entries) := by
    dsimp only [result]
    rw [confirmed_ok encoded _ vec _]
    exact MatchRelA3Charset.captured_class_exact policy invert scanned.entries
      (MatchRelB2MirClassRefine.captured_class_entries policy s.state.input i invert scanned
        ((ClassEscape.entries_exact base policy s.state.input i).symm.trans good)).2
  confirmed result ⟨_, ok⟩

theorem finish_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (invert : Bool) (scanned : ClassWalk)
    (read : EscapeRoute.entries im.esc policy s i = .ok (invert, scanned)) :
    finish im a policy s i invert scanned read =
      ClassEscape.finish im.esc.cls.cursor.lexical.parser a policy s.state.input i invert scanned
        (((EscapeRoute.entries_exact im.esc policy s i).trans
          (ClassRoute.entries_exact im.esc.cls policy s i)).symm.trans read) := by
  rw [ClassEscape.finish_exact]
  let base := im.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, scanned) :=
    ((EscapeRoute.entries_exact im.esc policy s i).trans
      (ClassRoute.entries_exact im.esc.cls policy s i)).symm.trans read
  have vec : scanned.entries.mapM (lowerChecked im a policy) = .ok (scanned.entries.map
      (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2)) := by
    rw [lower_checked_exact, ← ClassEscape.lower_exact base]
    exact ClassEscape.lower_all base a policy s.state.input i invert scanned good
  unfold finish
  apply confirmed_ok
  rw [confirmed_ok _ _ vec _]
  exact MatchRelA3Charset.captured_class_exact policy invert scanned.entries
    (MatchRelB2MirClassRefine.captured_class_entries policy s.state.input i invert scanned
      ((ClassEscape.entries_exact base policy s.state.input i).symm.trans good)).2

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match read : EscapeRoute.entries im.esc policy s i with
  | .error e => .error e
  | .ok (invert, scanned) => .ok (finish im a policy s i invert scanned read, scanned.stop)

theorem ranges_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ranges im a policy s i = EscapeRoute.ranges im.esc a policy s i := by
  unfold ranges EscapeRoute.ranges
  split
  all_goals
    rename_i read
    split <;> rename_i got <;> rw [got] at read <;> cases read
    first | rw [finish_exact] | rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((EscapeRoute.ranges_exact im.esc a policy s i).trans
        ((ClassRoute.ranges_exact im.esc.cls a policy s i).trans
          ((ClassEscape.ranges_exact im.esc.cls.cursor.lexical.parser a policy s.state.input i).trans
            (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i)))))

theorem class_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    classNode im a policy s i = EscapeRoute.classNode im.esc a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def dispatch (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  match im.esc.cls.cursor.lexical.parser.base.atom.select.target e.character with
  | 16 => classNode im a policy s i
  | 14 => escapeNode im a policy s i
  | _ => ClassRoute.dispatch im.esc.cls a policy s alt i next e

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = EscapeRoute.dispatch im.esc a policy s alt i next e := by
  simp only [dispatch, EscapeRoute.dispatch, class_node_exact, escape_node_exact]
  rfl

def atom (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let program := im.esc.cls.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.esc.cls.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget program.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget program.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) :
    atom im a policy s alt = EscapeRoute.atom im.esc a policy s alt := by
  funext i
  simp only [atom, EscapeRoute.atom, dispatch_exact im a policy s alt]
  rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => EscapeRoute.layer im.esc a policy s 0
  | n + 1 =>
    let prev := layer im a policy s n
    ⟨atom im a policy s prev.alt,
      CursorRoute.sequenceStep im.esc.cls.cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches im.esc.cls.cursor s.state prev.cat prev.branches,
      CursorRoute.alternate im.esc.cls.cursor s.state prev.cat prev.branches⟩

theorem all_depths (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (n : Nat) :
    layer im a policy s n = EscapeRoute.layer im.esc a policy s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, EscapeRoute.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recurse im a policy s = EscapeRoute.recurse im.esc a policy s := by
  simp only [recurse, EscapeRoute.recurse, all_depths]
  rfl

def inner (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let parser := im.esc.cls.cursor.lexical.parser.base
  match recurse im a policy s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek im.esc.cls.cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    inner im a policy s = EscapeRoute.inner im.esc a policy s := by
  simp only [inner, EscapeRoute.inner, recurse_exact]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot im.esc.cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e)
  else none

theorem substitute (im : Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = EscapeRoute.parse im.esc cfg input := by
  unfold parse EscapeRoute.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width, inner_exact]
    rfl
  · rw [dite_eq_right width, dite_eq_right width]

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (substitute im cfg input).trans (EscapeRoute.parse_exact im.esc cfg input width)

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

def read (im : Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty input => do
    match ← parse im cfg input with
    | .error e => return .error (frontendFailure .regex e)
    | .ok result => return .ok (.single (.source input result.expr))
  | .pair query left right => do
    match ← parse im cfg left with
    | .error e => return .error (frontendFailure .left e)
    | .ok first =>
      match ← parse im cfg right with
      | .error e => return .error (frontendFailure .right e)
      | .ok second => return .ok (.paired query (.source left first.expr) (.source right second.expr))

theorem read_exact (im : Image mir) (cfg : NativeConfig) (x : Request) :
    read im cfg x = EscapeRoute.read im.esc cfg x := by
  cases x <;> simp only [read, EscapeRoute.read, substitute] <;> rfl

end RegexRel.SourceMatch.Trust.ShorthandRoute
