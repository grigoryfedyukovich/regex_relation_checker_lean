module

public import RegexRel.SourceMatch.Trust.ShorthandRoute
public import RegexRel.SourceMatch.Trust.ConstructorRoute

/-! Execute the checked class accumulator and publication before passing the
span-bearing syntax to the decoded recursive Thompson builder. The lexical
scanner keeps responsibility for rejecting malformed and unsupported items. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassCompilation

open PublicPin (Body pin57282 pin29407 pin30035 pin30736 pin30701 pin30293 pin30460 pin29550 pin29690)
open ShorthandRoute (block fields edgeText)
open MatchRelA3Charset (BoundField PushProgram UnionProgram ClassProgram ClassFault ClassAction
  pinnedUnion pinnedSubtract pinnedIntersect pinnedNormalize pinnedAlphabet prepareCapturedClass)
open RegexSourceLanguage (Policy ClassItem)
open RustParserClass (ClassWalk)
open RustParserRecursive (Parsed)
open RustParserStream (Entry)
open MatchRelB2MirEndpoint (Address confirmed confirmed_ok)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open ParserSites (Result Layer abortAt)

structure UnionFrame where
  baseRef : Nat
  base : Nat
  itemRef : Nat
  item : Nat
  itemField : Option Nat
  out : Nat
  baseArg : Nat
  itemArg : Nat
  dropBase : Option Nat
  restore : Nat
  restoredFrom : Nat
  cleanup : List Nat
  deriving DecidableEq, Repr

structure Publish where
  action : ClassAction
  refSlot : Nat
  baseSlot : Nat
  cfgSlot : Nat
  parserSlot : Nat
  cfgField : Nat
  alphabetSlot : Nat
  fromCfg : Nat
  alphabetField : Nat
  writeSlot : Nat
  baseArg : Nat
  alphabetArg : Nat
  edge : Nat

instance : DecidableEq ClassAction
  | .clip, .clip => isTrue rfl
  | .complement, .complement => isTrue rfl
  | .clip, .complement => isFalse (fun h => nomatch h)
  | .complement, .clip => isFalse (fun h => nomatch h)
deriving instance DecidableEq for Publish

structure Program where
  union : UnionProgram
  init : Nat
  initEdge : Nat
  unitFrame : UnionFrame
  rangeFrame : UnionFrame
  finishTest : Atom.Targets
  publish : List (Nat × Publish)
  clipSwapped : Bool
  deriving DecidableEq

def canonical : Program :=
  ⟨pinnedUnion, 9, 10,
   ⟨93, 9, 94, 34, some 0, 92, 93, 94, some 9, 9, 92, [34]⟩,
   ⟨89, 9, 90, 91, none, 88, 89, 90, some 9, 9, 88, [91, 53, 34]⟩,
   [("0", 22), ("otherwise", 21)],
   [(21, ⟨.complement, 24, 9, 96, 1, 3, 25, 96, 0, 22, 24, 25, 23⟩),
    (22, ⟨.clip, 26, 9, 97, 1, 3, 27, 97, 0, 22, 26, 27, 23⟩)],
   false⟩

def boundField : Nat → Option BoundField
  | 0 => some .lower
  | 1 => some .upper
  | _ => none

def readPush (rows : List String) : Option PushProgram := do
  let [projection, incoming, ending, saturating] ← block rows 3 | none
  guard (projection == "_6 = move ((_3 as Some).0: &mut charset::Interval);")
  let number := fun l lead => (edgeText l lead ": u32);").bind String.toNat?
  let [comparison, branch] ← block rows 4 | none
  guard (branch == "switchInt(move _7) -> [0: bb7, otherwise: bb5];")
  let inclusive ← if comparison == "_7 = Le(move _8, move _9);" then some true
    else if comparison == "_7 = Lt(move _8, move _9);" then some false else none
  let add ← (← edgeText saturating "_9 = core::num::<impl u32>::saturating_add(move _10, const "
      "_u32) -> [return: bb4, unwind unreachable];").toNat?
  let [old, fresh, maximum] ← block rows 5 | none
  guard (maximum == "_11 = <u32 as Ord>::max(move _12, move _13) -> [return: bb6, unwind unreachable];")
  let [write, _] ← block rows 6 | none
  guard (write == "((*_6).1: u32) = move _11;")
  return ⟨← boundField (← number incoming "_8 = copy (_2."),
    ← boundField (← number ending "_10 = copy ((*_6)."), add, inclusive,
    ← boundField (← number old "_12 = copy ((*_6)."), ← boundField (← number fresh "_13 = copy (_2.")⟩

def readKey (rows : List String) (start : Nat) (first second : String) :
    Option MatchRelA3Charset.KeyProgram := do
  let startLine ← (← block rows start).head?
  let endLine ← (← block rows (start + 1)).head?
  let fld := fun l lead => (edgeText l lead ": u32);").bind (fun n => n.toNat?.bind boundField)
  return ⟨← fld startLine first, ← fld endLine second⟩

def readUnion (rows : List String) (merge : PushProgram) : Option UnionProgram := do
  let left ← readKey rows 16 "_31 = copy ((*_32)." "_35 = copy ((*_36)."
  let right ← readKey rows 18 "_41 = copy ((*_42)." "_45 = copy ((*_46)."
  let [_, _, _, compare] ← block rows 19 | none
  let order ← edgeText compare "_20 = <(u32, u32) as PartialOrd>::"
    "(move _29, move _39) -> [return: bb20, unwind unreachable];"
  let inclusive ← if order == "le" then some true else if order == "lt" then some false else none
  return ⟨left, right, inclusive, merge⟩

def readBorrow (line : String) : Option (Nat × Nat × Option Nat) := do
  if line.contains " = &(_" then
    let [slot, object, field] ← fields line "_" ": charset::CharSet);" [" = &(_", "."] | none
    return (slot, object, some field)
  else
    let [slot, object] ← fields line "_" ";" [" = &_"] | none
    return (slot, object, none)

def readRelease (line : String) : Option (Nat × Nat) := do
  let [place, next] ← fields line "drop(_" ", unwind unreachable];" [") -> [return: bb"] | none
  return (place, next)

def readNext (line : String) : Option (Option Nat × Nat) :=
  match readRelease line with
  | some (dropped, next) => some (some dropped, next)
  | none => ((edgeText line "goto -> bb" ";").bind String.toNat?).map (none, ·)

def readFrame (rows : List String) (entry : Nat) (range : Bool) : Option UnionFrame := do
  let (base, baseBorrow, item, call) ← if range then do
    let [refBorrow, ctor] ← block rows entry | none
    let [slot, edge] ← fields ctor "_" ", unwind unreachable];"
      [" = CharSet::from_interval(copy _59, copy _60) -> [return: bb"] | none
    let (baseRef, base, none) ← readBorrow refBorrow | none
    let [value, call] ← block rows edge | none
    let (_, temp, none) ← readBorrow value | none
    guard (slot == temp)
    pure (base, baseRef, value, call)
  else do
    let [refBorrow, value, call] ← block rows entry | none
    let (baseRef, base, none) ← readBorrow refBorrow | none
    pure (base, baseRef, value, call)
  let (itemRef, itemBase, itemField) ← readBorrow item
  let [out, baseArg, itemArg, resume] ← fields call "_" ", unwind unreachable];"
    [" = CharSet::union(move _", ", copy _", ") -> [return: bb"] | none
  let [release] ← block rows resume | none
  let (dropBase, next) ← readNext release
  let [restore, dropOrGoto] ← block rows next | none
  let [restored, sourceSlot] ← fields restore "_" ";" [" = move _"] | none
  let (dropTemp, afterTemp) ← readNext dropOrGoto
  let (dropSecond, tail) ← if range then do
    let [second] ← block rows afterTemp | none
    readNext second
  else pure (none, afterTemp)
  let [last] ← block rows tail | none
  let (dropFirst, back) ← readNext last
  guard (back == 11)
  return ⟨baseBorrow, base, itemRef, itemBase, itemField, out, baseArg, itemArg,
    dropBase, restored, sourceSlot, [dropTemp, dropSecond, dropFirst].filterMap id⟩

def readPublish (rows : List String) (label : Nat) : Option Publish := do
  let [borrow, config, alphabet, call] ← block rows label | none
  let (refSlot, base, none) ← readBorrow borrow | none
  let [cfg, parser, field] ← fields config "_" ": &config::Config);" [" = no_retag copy ((*_", ")."] | none
  let [alpha, sourceSlot, projection] ← fields alphabet "_" ": config::Alphabet);" [" = copy ((*_", ")."] | none
  let tail := ", unwind unreachable];"
  let (action, verb) := if call.contains " = CharSet::clipped(" then (ClassAction.clip, "clipped")
    else (.complement, "complement")
  let [out, baseArg, alphabetArg, resume] ← fields call "_" tail
    [" = CharSet::" ++ verb ++ "(move _", ", move _", ") -> [return: bb"] | none
  return ⟨action, refSlot, base, cfg, parser, field, alpha, sourceSlot, projection, out, baseArg, alphabetArg, resume⟩

def readClip (rows : List String) : Option Bool := do
  let [borrow, op] ← block rows 3 | none
  guard (borrow == "_3 = &_4;")
  if op == "_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];" then some false
  else if op == "_0 = CharSet::intersect(copy _3, copy _1) -> [return: bb4, unwind unreachable];" then some true
  else none

def candidate (mir : String) : Option Program := do
  let rows := Artifact.rows mir
  let code := fun (body : Body) => Artifact.rows (body.codeAt rows)
  let cls := code pin57282
  let [call] ← block cls 9 | none
  let [init, edge] ← fields call "_" ", unwind unreachable];" [" = CharSet::empty() -> [return: bb"] | none
  return ⟨← readUnion (code pin30035) (← readPush (code pin30736)), init, edge,
    ← readFrame cls 69 false, ← readFrame cls 57 true,
    ← Parser.branchPairs cls 23, [(21, ← readPublish cls 21), (22, ← readPublish cls 22)],
    ← readClip (code pin30701)⟩

def bodies : List Body :=
  [pin57282, pin29407, pin30035, pin30736, pin30701, pin30293, pin30460, pin29550, pin29690]

structure Image (mir : String) where
  sh : ShorthandRoute.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir)

def attach {mir : String} (sh : ShorthandRoute.Image mir) : Option (Image mir) := do
  let p ← match h : candidate mir with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if expected : p.val = canonical then
    if checked : PublicPin.checkImage mir.toUTF8 bodies = true then
      return ⟨sh, p.val, p.property, expected, fun _ mem => (PublicPin.image_iff.mp checked).read mem⟩
    else none
  else none

def decode (mir : String) : Option (Image mir) := do
  let p ← candidate mir
  guard (decide (p = canonical))
  (ShorthandRoute.decode mir).bind attach

def UnionFrame.owned (frame : UnionFrame) (range : Bool) : Bool :=
  frame.base == 9 && frame.item != frame.base && frame.baseRef == frame.baseArg &&
  frame.itemRef == frame.itemArg && frame.out != frame.base && frame.out != frame.item &&
  frame.dropBase == some frame.base && frame.restore == frame.base && frame.restoredFrom == frame.out &&
  if range then frame.itemField.isNone && frame.cleanup == [frame.item, 53, 34]
  else frame.item == 34 && frame.itemField == some 0 && frame.cleanup == [frame.item]

def frame (p : Program) : ClassItem → UnionFrame × Bool
  | .unit _ => (p.unitFrame, false)
  | .range _ _ => (p.rangeFrame, true)

/-- Retain only the newly owned vector after the return and old accumulator
drop. Range temporaries and class-atom cleanup follow the selected frame. -/
def accumulate (p : Program) : List Interval → List (ClassItem × List Interval) →
    Option (Except MatchRelA3Charset.MergeFault (List Interval))
  | acc, [] => some (.ok acc)
  | acc, (item, values) :: rest => do
    let (callee, range) := frame p item
    guard (callee.owned range)
    match p.union.run acc values with
    | .error e => return .error e
    | .ok next => accumulate p next rest

theorem accumulate_exact (items : List (ClassItem × List Interval)) (acc : List Interval) :
    accumulate canonical acc items =
      some (ClassProgram.accumulate pinnedUnion acc (items.map Prod.snd)) := by
  induction items generalizing acc with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨item, values⟩
    cases item <;>
      change (match pinnedUnion.run acc values with
        | .error e => some (.error e)
        | .ok next => accumulate canonical next rest) =
        some (do
          let next ← pinnedUnion.run acc values
          ClassProgram.accumulate pinnedUnion next (rest.map Prod.snd))
    all_goals
      cases pinnedUnion.run acc values with
      | error _ => rfl
      | ok next => exact ih next

def Publish.live (p : Publish) : Bool :=
  p.baseSlot == 9 && p.refSlot == p.baseArg && p.parserSlot == 1 && p.cfgField == 3 &&
  p.cfgSlot == p.fromCfg && p.alphabetField == 0 && p.alphabetSlot == p.alphabetArg &&
  p.writeSlot == 22 && p.edge == 23

def publish (p : Program) (sh : ShorthandRoute.Program) (alphabet : Alphabet) (inverted : Bool)
    (accum : List Interval) : Option (Except MatchRelA3Charset.SetFault (List Interval)) := do
  let target ← Parser.branchTarget p.finishTest (if inverted then "otherwise" else "0")
  let (_, op) ← p.publish.find? (·.1 == target)
  guard op.live
  match op.action with
  | .complement => ShorthandRoute.complement sh alphabet accum
  | .clip => (ShorthandRoute.domainRanges sh alphabet).map (fun domain =>
    if p.clipSwapped then pinnedIntersect.execute domain accum
    else pinnedIntersect.execute accum domain)

theorem publish_exact (alphabet : Alphabet) (inverted : Bool) (accum : List Interval) :
    publish canonical ShorthandRoute.canonical alphabet inverted accum =
      some (if inverted then MatchRelA3Charset.complementCaptured pinnedSubtract alphabet accum
        else MatchRelA3Charset.clippedCaptured pinnedIntersect alphabet accum) := by
  cases inverted
  · change (ShorthandRoute.domainRanges ShorthandRoute.canonical alphabet).map
        (fun domain => pinnedIntersect.execute accum domain) = _
    rw [ShorthandRoute.universe_exact]
    rfl
  · exact ShorthandRoute.complement_exact alphabet accum

def execute (p : Program) (sh : ShorthandRoute.Program) (alphabet : Alphabet) (inverted : Bool)
    (items : List (ClassItem × List Interval)) : Option (Except ClassFault (List Interval)) := do
  guard (p.init == 9 && p.initEdge == 10)
  match ← accumulate p [] items with
  | .error e => return .error (.merge e)
  | .ok accum => (publish p sh alphabet inverted accum).map (Except.mapError ClassFault.finish)

theorem execute_exact (alphabet : Alphabet) (inverted : Bool)
    (items : List (ClassItem × List Interval)) :
    execute canonical ShorthandRoute.canonical alphabet inverted items =
      some (prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect alphabet inverted
        (items.map Prod.snd)) := by
  change (do
    match ← accumulate canonical [] items with
    | .error e => return Except.error (ClassFault.merge e)
    | .ok accum =>
      (publish canonical ShorthandRoute.canonical alphabet inverted accum).map (Except.mapError ClassFault.finish)) = _
  rw [accumulate_exact]
  unfold prepareCapturedClass
  cases result : ClassProgram.accumulate pinnedUnion [] (items.map Prod.snd) with
  | error _ => rfl
  | ok acc =>
    simp only [Bind.bind, Option.bind, Except.bind, Except.mapError, publish_exact]
    cases inverted <;> rfl

variable {mir : String}

def lower (im : Image mir) (a : Address) (policy : Policy) (entry : ClassItem × CharClass) :
    Except ShorthandRoute.CallFault (ClassItem × List Interval) :=
  (ShorthandRoute.lowerChecked im.sh a policy entry).map (entry.1, ·)

theorem lower_all (im : Image mir) (a : Address) (policy : Policy) (entries : List (ClassItem × CharClass))
    (ready : entries.mapM (ShorthandRoute.lowerChecked im.sh a policy) = .ok
      (entries.map (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2))) :
    entries.mapM (lower im a policy) =
      .ok (entries.map (fun e => (e.1, RustCharsetAlphabet.encodeClass policy.alphabet e.2))) := by
  induction entries with
  | nil => rfl
  | cons item rest ih =>
    rw [List.mapM_cons] at ready
    cases one : ShorthandRoute.lowerChecked im.sh a policy item with
    | error e => simp [one, Bind.bind, Except.bind] at ready
    | ok xs =>
      cases tail : rest.mapM (ShorthandRoute.lowerChecked im.sh a policy) with
      | error e => simp [one, tail, Bind.bind, Except.bind] at ready
      | ok ys =>
        simp only [one, tail, Bind.bind, Except.bind, Pure.pure, Except.pure, List.map_cons,
          Except.ok.injEq, List.cons.injEq] at ready
        obtain ⟨same, restReady⟩ := ready
        simp only [lower, List.mapM_cons, one, Except.map, Bind.bind, Except.bind,
          ih (tail.trans (congrArg Except.ok restReady)), Pure.pure, Except.pure, List.map_cons, same]

def finish (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (invert : Bool) (scanned : ClassWalk) (read : EscapeRoute.entries im.sh.esc policy s i = .ok (invert, scanned)) :
    Option (Except ClassFault (List Interval)) :=
  let base := im.sh.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, scanned) :=
    ((EscapeRoute.entries_exact im.sh.esc policy s i).trans
      (ClassRoute.entries_exact im.sh.esc.cls policy s i)).symm.trans read
  let encoded := scanned.entries.mapM (lower im a policy)
  have ready : scanned.entries.mapM (ShorthandRoute.lowerChecked im.sh a policy) =
      .ok (scanned.entries.map (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2)) := by
    rw [ShorthandRoute.lower_checked_exact, ← ClassEscape.lower_exact base]
    exact ClassEscape.lower_all base a policy s.state.input i invert scanned good
  execute im.program im.sh.program policy.alphabet invert (confirmed encoded ⟨_, lower_all im a policy _ ready⟩)

theorem finish_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (invert : Bool) (scanned : ClassWalk)
    (read : EscapeRoute.entries im.sh.esc policy s i = .ok (invert, scanned)) :
    finish im a policy s i invert scanned read =
      some (.ok (ShorthandRoute.finish im.sh a policy s i invert scanned read)) := by
  let base := im.sh.esc.cls.cursor.lexical.parser
  have good : ClassEscape.entries base policy s.state.input i = .ok (invert, scanned) :=
    ((EscapeRoute.entries_exact im.sh.esc policy s i).trans
      (ClassRoute.entries_exact im.sh.esc.cls policy s i)).symm.trans read
  have ready : scanned.entries.mapM (ShorthandRoute.lowerChecked im.sh a policy) =
      .ok (scanned.entries.map (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2)) := by
    rw [ShorthandRoute.lower_checked_exact, ← ClassEscape.lower_exact base]
    exact ClassEscape.lower_all base a policy s.state.input i invert scanned good
  unfold finish
  dsimp only
  rw [confirmed_ok _ _ (lower_all im a policy scanned.entries ready) _, im.expected, im.sh.expected,
    execute_exact, ShorthandRoute.finish_exact, ClassEscape.finish_exact]
  simp only [List.map_map]
  change some (prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet invert
    (scanned.entries.map (fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2))) = _
  rw [MatchRelA3Charset.captured_class_exact policy invert scanned.entries
    (MatchRelB2MirClassRefine.captured_class_entries policy s.state.input i invert scanned
      ((ClassEscape.entries_exact base policy s.state.input i).symm.trans good)).2]

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match read : EscapeRoute.entries im.sh.esc policy s i with
  | .error e => .error e
  | .ok (invert, scanned) =>
    match finish im a policy s i invert scanned read with
    | some (.ok result) => .ok (result, scanned.stop)
    | _ => .error (abortAt s.state.input i)

theorem ranges_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ranges im a policy s i = ShorthandRoute.ranges im.sh a policy s i := by
  unfold ranges ShorthandRoute.ranges
  split
  · rename_i read
    split <;> rename_i got <;> rw [got] at read <;> cases read
    rfl
  · rename_i read
    rw [finish_exact]
    simp only
    split <;> rename_i got <;> rw [got] at read <;> cases read
    rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((ShorthandRoute.ranges_exact im.sh a policy s i).trans
        ((EscapeRoute.ranges_exact im.sh.esc a policy s i).trans
          ((ClassRoute.ranges_exact im.sh.esc.cls a policy s i).trans
            ((ClassEscape.ranges_exact im.sh.esc.cls.cursor.lexical.parser a policy s.state.input i).trans
              (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i))))))

theorem class_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    classNode im a policy s i = ShorthandRoute.classNode im.sh a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def dispatch (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  match im.sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character with
  | 16 => classNode im a policy s i
  | 14 => ShorthandRoute.escapeNode im.sh a policy s i
  | _ => ClassRoute.dispatch im.sh.esc.cls a policy s alt i next e

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = ShorthandRoute.dispatch im.sh a policy s alt i next e := by
  simp only [dispatch, ShorthandRoute.dispatch, class_node_exact]
  rfl

def atom (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let program := im.sh.esc.cls.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.sh.esc.cls.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget program.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget program.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) :
    atom im a policy s alt = ShorthandRoute.atom im.sh a policy s alt := by
  funext i
  simp only [atom, ShorthandRoute.atom, dispatch_exact im a policy s alt]
  rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => ShorthandRoute.layer im.sh a policy s 0
  | n + 1 =>
    let prev := layer im a policy s n
    ⟨atom im a policy s prev.alt,
      CursorRoute.sequenceStep im.sh.esc.cls.cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches im.sh.esc.cls.cursor s.state prev.cat prev.branches,
      CursorRoute.alternate im.sh.esc.cls.cursor s.state prev.cat prev.branches⟩

theorem all_depths (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (n : Nat) :
    layer im a policy s n = ShorthandRoute.layer im.sh a policy s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ShorthandRoute.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recurse im a policy s = ShorthandRoute.recurse im.sh a policy s := by
  simp only [recurse, ShorthandRoute.recurse, all_depths]
  rfl

def inner (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let parser := im.sh.esc.cls.cursor.lexical.parser.base
  match recurse im a policy s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek im.sh.esc.cls.cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    inner im a policy s = ShorthandRoute.inner im.sh a policy s := by
  simp only [inner, ShorthandRoute.inner, recurse_exact]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot im.sh.esc.cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted im.sh.esc.cls.cursor.lexical.parser.base.parser e)
  else none

theorem substitute (im : Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = ShorthandRoute.parse im.sh cfg input := by
  unfold parse ShorthandRoute.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width, inner_exact]
    rfl
  · rw [dite_eq_right width, dite_eq_right width]

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (substitute im cfg input).trans (ShorthandRoute.parse_exact im.sh cfg input width)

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
    read im cfg x = ShorthandRoute.read im.sh cfg x := by
  cases x <;> simp only [read, ShorthandRoute.read, substitute] <;> rfl


open RustNfaArena (Resources)
open RustNfaBackend (Compiled)

def prepare (im : Image mir) (ctor : ConstructorRoute.Image) (cfg : NativeConfig)
    (resources : Resources) (input : String) : Option (Except FrontendError Compiled) := do
  match ← parse im cfg input with
  | .error e => return .error e
  | .ok tree => (ConstructorRoute.compileTree ctor resources tree).map Except.ok

theorem preparation_exact (im : Image mir) (ctor : ConstructorRoute.Image)
    (loaded : ConstructorRoute.load mir = some ctor) (cfg : NativeConfig)
    (resources : Resources) (input : String) (width : input.utf8ByteSize < 2^64) :
    prepare im ctor cfg resources input =
      match Parse.run cfg input with
      | .error e => some (.error e)
      | .ok tree => (Preparation.compileTree ctor.compiler resources tree).map Except.ok := by
  rw [prepare, parse_exact im cfg input width]
  cases Parse.run cfg input with
  | error _ => rfl
  | ok _ => simp [Bind.bind, Option.bind, ConstructorRoute.compile_tree_exact loaded]

open RustSearchMachine (ProductQuery)
open RegexAbsenceCertificate (Prepared)

def parsePair (im : Image mir) (cfg : NativeConfig) (left right : String) :
    Option (Except FrontendFailure (Parsed × Parsed)) := do
  match ← parse im cfg left with
  | .error e => return .error (frontendFailure .left e)
  | .ok a =>
    match ← parse im cfg right with
    | .error e => return .error (frontendFailure .right e)
    | .ok b => return .ok (a, b)

theorem parse_pair_exact (im : Image mir) (cfg : NativeConfig) (left right : String)
    (l : left.utf8ByteSize < 2^64) (r : right.utf8ByteSize < 2^64) :
    parsePair im cfg left right = some (SourceRelation.parsePair cfg left right) := by
  simp only [parsePair, parse_exact im cfg left l, parse_exact im cfg right r, SourceRelation.parsePair]
  cases Parse.run cfg left <;> cases Parse.run cfg right <;> rfl

def preparePair (im : Image mir) (ctor : ConstructorRoute.Image) (cfg : NativeConfig) (kind : ProductQuery)
    (left right : String) (l r : Resources) : Option (Except FrontendFailure Prepared) := do
  match ← parsePair im cfg left right with
  | .error e => return .error e
  | .ok trees => (ConstructorRoute.preparedPair ctor kind l r trees).map Except.ok

theorem preparation_pair_exact (im : Image mir) (ctor : ConstructorRoute.Image)
    (loaded : ConstructorRoute.load mir = some ctor) (cfg : NativeConfig) (kind : ProductQuery)
    (left right : String) (l r : Resources)
    (leftWidth : left.utf8ByteSize < 2^64) (rightWidth : right.utf8ByteSize < 2^64) :
    preparePair im ctor cfg kind left right l r =
      match SourceRelation.parsePair cfg left right with
      | .error e => some (.error e)
      | .ok trees => (SourceRelation.buildPair kind l r trees).map Except.ok := by
  rw [preparePair, parse_pair_exact im cfg left right leftWidth rightWidth]
  cases SourceRelation.parsePair cfg left right with
  | error _ => rfl
  | ok trees =>
    simp only [Bind.bind, Option.bind_some]
    rw [← Preparation.build_pair_exact (ConstructorRoute.load_parts loaded).2.2]
    simp only [ConstructorRoute.preparedPair, Preparation.buildPair, ConstructorRoute.compile_tree_exact loaded]

theorem left_failure (im : Image mir) (ctor : ConstructorRoute.Image) (cfg : NativeConfig)
    (kind : ProductQuery) (left right : String) (l r : Resources)
    (width : left.utf8ByteSize < 2^64) (err : FrontendError) (failed : Parse.run cfg left = .error err) :
    preparePair im ctor cfg kind left right l r = some (.error (frontendFailure .left err)) := by
  simp [preparePair, parsePair, parse_exact im cfg left width, failed]

theorem right_failure (im : Image mir) (ctor : ConstructorRoute.Image) (cfg : NativeConfig)
    (kind : ProductQuery) (left right : String) (l r : Resources)
    (leftWidth : left.utf8ByteSize < 2^64) (rightWidth : right.utf8ByteSize < 2^64)
    (tree : Parsed) (err : FrontendError)
    (parsed : Parse.run cfg left = .ok tree) (failed : Parse.run cfg right = .error err) :
    preparePair im ctor cfg kind left right l r = some (.error (frontendFailure .right err)) := by
  simp [preparePair, parsePair, parse_exact im cfg left leftWidth,
    parse_exact im cfg right rightWidth, parsed, failed]

end RegexRel.SourceMatch.Trust.ClassCompilation
