module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.ParserFrames
public import RegexRel.SourceMatch.Trust.Decode

/-! Execute the nine blocks of the pinned dot-set constructor. The
alphabet slice is copied into its own vector and consumed by normalization.
Removing newline borrows two live sets, drops the old
set, moves the difference, and drops the singleton before returning. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafDotFrames

open PublicPin (Block pin29880)
open MatchRelB2MirEndpoint (Address)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (Policy)

structure Transfer where
  destination : Nat
  source : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Code where
  alphabetSet : Transfer
  copySlice : Transfer
  normalize : Transfer
  flag : Nat
  exclude : Nat
  keep : Nat
  alphabetBorrow : Nat × Nat
  newlineSlot : Nat
  newlineNext : Nat
  newlineBorrow : Nat × Nat
  subtractSlot : Nat
  subtractLeft : Nat
  subtractRight : Nat
  subtractNext : Nat
  oldDrop : Nat × Nat
  replace : Nat × Nat
  newlineDrop : Nat × Nat
  result : Nat × Nat
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨5,1,1⟩,⟨4,5,2⟩,⟨3,4,3⟩,2,4,8,⟨7,3⟩,9,5,⟨8,9⟩,6,7,8,6,
    ⟨3,7⟩,⟨3,6⟩,⟨9,8⟩,⟨0,3⟩⟩

def scan : List Char → List Char → Option (List Nat)
  | [], [] => some []
  | [], _ => none
  | '§' :: rest, actual => do
    let value ← natural (String.ofList (actual.takeWhile Char.isDigit))
    return value :: (← scan rest (actual.dropWhile Char.isDigit))
  | _ :: _, [] => none
  | c :: rest, d :: tail => if c == d then scan rest tail else none

def fields (line pattern : String) : Option (List Nat) :=
  scan pattern.toList line.toList

def read (blocks : List Block) : Option Code := do
  let [domain,copy,normalize,choose,beforeSubtract,subtract,dropOld,replace,done] := blocks | none
  let [] := domain.statements | none
  let [] := copy.statements | none
  let [] := normalize.statements | none
  let [] := choose.statements | none
  let [borrowDomain] := beforeSubtract.statements | none
  let [borrowNewline] := subtract.statements | none
  let [] := dropOld.statements | none
  let [replacement] := replace.statements | none
  let [output] := done.statements | none
  guard (done.terminator == "return;")
  let [a,b,c] ← fields domain.terminator
    "_§ = Alphabet::scalar_intervals(copy _§) -> [return: bb§, unwind unreachable];" | none
  let [d,e,f] ← fields copy.terminator
    "_§ = std::slice::<impl [Interval]>::to_vec(copy _§) -> [return: bb§, unwind unreachable];" | none
  let [g,h,j] ← fields normalize.terminator
    "_§ = CharSet::from_u32_intervals(move _§) -> [return: bb§, unwind unreachable];" | none
  let [flag,exclude,keep] ← fields choose.terminator
    "switchInt(copy _§) -> [0: bb§, otherwise: bb§];" | none
  let [domainRef,domainOwner] ← fields borrowDomain "_§ = &_§;" | none
  let [newlineSlot,newlineNext] ← fields beforeSubtract.terminator
    "_§ = CharSet::singleton(const '\\n') -> [return: bb§, unwind unreachable];" | none
  let [newlineRef,newlineOwner] ← fields borrowNewline "_§ = &_§;" | none
  let [subSlot,subLeft,subRight,subNext] ← fields subtract.terminator
    "_§ = CharSet::subtract(move _§, copy _§) -> [return: bb§, unwind unreachable];" | none
  let [old,oldNext] ← fields dropOld.terminator "drop(_§) -> [return: bb§, unwind unreachable];" | none
  let [newOwner,newSource] ← fields replacement "_§ = move _§;" | none
  let [removed,removedNext] ← fields replace.terminator "drop(_§) -> [return: bb§, unwind unreachable];" | none
  let [returned,source] ← fields output "_§ = move _§;" | none
  return ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,j⟩,flag,exclude,keep,⟨domainRef,domainOwner⟩,
    newlineSlot,newlineNext,⟨newlineRef,newlineOwner⟩,subSlot,subLeft,subRight,subNext,
    ⟨old,oldNext⟩,⟨newOwner,newSource⟩,⟨removed,removedNext⟩,⟨returned,source⟩⟩

def pinned : Option Code := read pin29880.blocks

set_option maxRecDepth 8192 in
theorem pinned_exact : pinned = some canonical := by decide +kernel

def decode (mir : String) : Option Code := do
  guard (pin29880.check (Artifact.rows mir))
  pinned

theorem decode_bound {mir : String} (bound : PublicPin.Bound pin29880 (Artifact.rows mir)) :
    decode mir = pinned := by
  simp [decode, PublicPin.Body.check_iff.mpr bound, guard]

inductive Value where
  | alphabet (mode : Alphabet)
  | flag (matchNewline : Bool)
  | slice (rows : List Interval)
  | vector (rows : List Interval)
  | set (rows : List Interval)
  | borrowed (owner : Nat)

def Value.owned : Value → Bool
  | .vector _ | .set _ => true
  | _ => false

inductive Effect where
  | copySlice (source destination : Nat)
  | move (source destination : Nat)
  | borrow (owner reference : Nat)
  | singleton (destination : Nat)
  | subtract (movedRef copiedRef destination : Nat)
  | drop (pc owner : Nat)
  deriving DecidableEq, Repr

structure State where
  live : List (Nat × Value)
  effects : List Effect := []

def State.store (s : State) (reg : Nat) (value : Value) : Option State := do
  guard ((s.live.lookup reg).isNone)
  return {s with live := (reg,value) :: s.live}

def State.take (s : State) (reg : Nat) : Option (Value × State) := do
  let value ← s.live.lookup reg
  return (value,{s with live := s.live.filter (fun slot => slot.1 != reg)})

def State.note (s : State) (effect : Effect) : State :=
  {s with effects := s.effects ++ [effect]}

def State.borrowSet (s : State) (reference owner : Nat) : Option State := do
  let .set _ ← s.live.lookup owner | none
  let s ← s.store reference (.borrowed owner)
  return s.note (.borrow owner reference)

def State.readSet (s : State) (value : Value) : Option (List Interval) := do
  let .borrowed owner := value | none
  let .set rows ← s.live.lookup owner | none
  return rows

def State.release (s : State) (pc reg : Nat) : Option State := do
  let (.set _,s) ← s.take reg | none
  let live := s.live.filter fun (_, value) =>
    match value with
    | .borrowed owner => owner != reg
    | _ => true
  return {s with live}.note (.drop pc reg)

def State.moveSet (s : State) (destination source : Nat) : Option State := do
  let (.set rows,rest) ← s.take source | none
  let moved ← rest.store destination (.set rows)
  return moved.note (.move source destination)

structure Receipt where
  rows : List Interval
  blocks : List Nat
  effects : List Effect

def alphabetRows (im : CharsetMatch.Image mir) (mode : Alphabet) : Option (List Interval) :=
  let sh := im.norm.classes.sh.program
  match Parser.branchTarget sh.domain (if mode = .ascii then "0" else "1") with
  | some 3 => some sh.ascii
  | some 2 => some sh.unicode
  | _ => none

def prepare (code : Code) (im : CharsetMatch.Image mir) (p : Policy) : Option State := do
  let initial : State := ⟨[(1,.alphabet p.alphabet),(2,.flag p.dotMatchesNewline)], []⟩
  let .alphabet mode ← initial.live.lookup code.alphabetSet.source | none
  let alphabet ← alphabetRows im mode
  let haveSlice ← initial.store code.alphabetSet.destination (.slice alphabet)
  guard (code.alphabetSet.next == 1)
  let .slice rows ← haveSlice.live.lookup code.copySlice.source | none
  let haveVec ← haveSlice.store code.copySlice.destination (.vector rows)
  let haveVec := haveVec.note (.copySlice code.copySlice.source code.copySlice.destination)
  guard (code.copySlice.next == 2)
  let (.vector consumed,afterMove) ← haveVec.take code.normalize.source | none
  let normalized ← ClassMatch.Normalization.run im.norm.program consumed
  let haveSet ← afterMove.store code.normalize.destination (.set normalized)
  guard (code.normalize.next == 3)
  return haveSet.note (.move code.normalize.source code.normalize.destination)

def newlineSet (a : Address) : Except MatchRelA3Charset.Fault (List Interval) :=
  MatchRelA3Charset.pinnedSingleton.run MatchRelA3Charset.pinnedInterval MatchRelA3Charset.intervalBox
    id (some a.value) RustCharsetAlphabet.newline RustCharsetAlphabet.newline

theorem newline_exact (a : Address) :
    newlineSet a = .ok (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) :=
  MatchRelA3Charset.graph_literal_call RustCharsetAlphabet.newline a.value a.aligned a.live

def removeNewline (code : Code) (im : CharsetMatch.Image mir) (a : Address)
    (base : State) : Option State := do
  let haveLeft ← base.borrowSet code.alphabetBorrow.1 code.alphabetBorrow.2
  let .ok singleton := newlineSet a | none
  let haveNewline ← haveLeft.store code.newlineSlot (.set singleton)
  let haveNewline := haveNewline.note (.singleton code.newlineSlot)
  guard (code.newlineNext == 5)
  let ready ← haveNewline.borrowSet code.newlineBorrow.1 code.newlineBorrow.2
  let (left,afterBorrow) ← ready.take code.subtractLeft
  let right ← afterBorrow.live.lookup code.subtractRight
  let source ← afterBorrow.readSet left
  let removed ← afterBorrow.readSet right
  let .ok difference := SetPrimitive.subtract im.ops.program source removed | none
  let haveDiff ← afterBorrow.store code.subtractSlot (.set difference)
  let haveDiff := haveDiff.note (.subtract code.subtractLeft code.subtractRight code.subtractSlot)
  guard (code.subtractNext == 6)
  let released ← haveDiff.release 6 code.oldDrop.1
  guard (code.oldDrop.2 == 7)
  let updated ← released.moveSet code.replace.1 code.replace.2
  let ready ← updated.release 7 code.newlineDrop.1
  guard (code.newlineDrop.2 == 8)
  return ready

def finish (code : Code) (entered : List Nat) (s : State) : Option Receipt := do
  let moved ← s.moveSet code.result.1 code.result.2
  let (.set rows,after) ← moved.take 0 | none
  guard (after.live.all fun (_,value) => !value.owned)
  return ⟨rows,entered ++ [8],after.effects⟩

def execute (code : Code) (im : CharsetMatch.Image mir) (a : Address) (p : Policy) : Option Receipt := do
  let initial ← prepare code im p
  let .flag matchNewline ← initial.live.lookup code.flag | none
  match (if matchNewline then code.keep else code.exclude) with
  | 8 => finish code [0,1,2,3] initial
  | 4 => do
    let revised ← removeNewline code im a initial
    finish code [0,1,2,3,4,5,6,7] revised
  | _ => none

def run (im : CharsetMatch.Image mir) (a : Address) (p : Policy) : Option Receipt :=
  pinned.bind (fun code => execute code im a p)

def expected (p : Policy) : Receipt :=
  let rows := RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline
  let head : List Effect := [.copySlice 5 4, .move 4 3]
  if p.dotMatchesNewline then ⟨rows, [0,1,2,3,8], head ++ [.move 3 0]⟩
  else ⟨rows, [0,1,2,3,4,5,6,7,8],
    head ++ [.borrow 3 7, .singleton 9, .borrow 9 8, .subtract 7 8 6,
      .drop 6 3, .move 6 3, .drop 7 9, .move 3 0]⟩

open RustCharsetNormalize (normalizeIntervals sortIntervals pushMerged lexOrder saturatingSuccessor)

private theorem normal_ascii :
    MatchRelA3Charset.pinnedNormalize.run [⟨0,127⟩] =
      RustCharsetPrimitives.alphabetIntervals .ascii := by
  rw [MatchRelA3Charset.pinned_normalize_exact]
  simp [normalizeIntervals, sortIntervals, pushMerged, RustCharsetPrimitives.alphabetIntervals]

private theorem normal_unicode :
    MatchRelA3Charset.pinnedNormalize.run [⟨0,55295⟩,⟨57344,1114111⟩] =
      RustCharsetPrimitives.alphabetIntervals .unicode := by
  have ordered : ([⟨0,55295⟩,⟨57344,1114111⟩] : List Interval).Pairwise
      (fun a b => lexOrder a b = true) := by decide +kernel
  rw [MatchRelA3Charset.pinned_normalize_exact, normalizeIntervals, sortIntervals,
    List.mergeSort_of_pairwise ordered]
  simp [pushMerged, saturatingSuccessor, RustCharsetPrimitives.u32Max,
    RustCharsetPrimitives.alphabetIntervals]

theorem execute_exact {mir : String} (im : CharsetMatch.Image mir) (a : Address) (p : Policy) :
    execute canonical im a p = some (expected p) := by
  unfold execute prepare alphabetRows
  simp only [im.norm.classes.sh.expected, im.norm.expected, ClassMatch.Normalization.run_exact]
  cases mode : p.alphabet <;> cases flag : p.dotMatchesNewline <;>
    simp [expected, mode, flag, removeNewline, newline_exact, SetPrimitive.subtract_exact,
      canonical, ShorthandRoute.canonical, Parser.branchTarget, State.store, State.take,
      State.note, State.borrowSet, State.readSet, State.release, State.moveSet,
      finish, Value.owned, Bind.bind, Pure.pure, Option.bind, guard, List.lookup,
      RustCharsetAlphabet.dotIntervals, RustCharsetAlphabet.complement, normal_ascii, normal_unicode,
      MatchRelA3Charset.pinned_subtract_exact]

theorem run_exact {mir : String} (im : CharsetMatch.Image mir) (a : Address) (p : Policy) :
    run im a p = some (expected p) := by
  unfold run
  rw [pinned_exact]
  exact execute_exact im a p

theorem expected_rows (p : Policy) :
    (expected p).rows = RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline := by
  unfold expected
  split <;> rfl

def admitted (im : CharsetMatch.Image mir) (a : Address) (p : Policy) : Receipt :=
  (run im a p).get (by rw [run_exact]; rfl)

theorem admitted_exact (im : CharsetMatch.Image mir) (a : Address) (p : Policy) :
    admitted im a p = expected p :=
  Option.get_of_eq_some _ (run_exact im a p)

def checkedSet (im : CharsetMatch.Image mir) (a : Address) (p : Policy) : RustAstAdapter.CheckedSet :=
  let rows := (admitted im a p).rows
  have same : rows = RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline :=
    congrArg Receipt.rows (admitted_exact im a p) |>.trans (expected_rows p)
  let normal : RustIntervals.Normalized rows :=
    same.symm ▸ (RustCharsetAlphabet.dot_contract p.alphabet p.dotMatchesNewline).2.1
  ⟨rows, normal.wellFormed, normal.separated⟩

def parsed (im : CharsetMatch.Image mir) (a : Address) (p : Policy) (span : Span) (next : Nat) : Parsed :=
  ⟨.charSet (checkedSet im a p) span, next⟩

theorem parsed_exact (im : CharsetMatch.Image mir) (a : Address) (p : Policy) (span : Span) (next : Nat) :
    parsed im a p span next = ⟨RustParserRecursive.dotNode p span, next⟩ := by
  unfold parsed RustParserRecursive.dotNode
  congr 2
  exact Subtype.ext ((congrArg Receipt.rows (admitted_exact im a p)).trans (expected_rows p))

theorem run_decoded {mir : String} (im : CharsetMatch.Image mir) (a : Address) (p : Policy)
    (bound : PublicPin.Bound pin29880 (Artifact.rows mir)) :
    run im a p = (decode mir).bind (fun code => execute code im a p) := by
  rw [decode_bound bound]
  rfl

theorem library_body {mir : String} (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    PublicPin.Bound pin29880 (Artifact.rows mir) :=
  image.read (List.mem_of_getElem? (i := 54) rfl)

theorem library_run {mir : String} (im : CharsetMatch.Image mir) (a : Address) (p : Policy)
    (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    run im a p = (decode mir).bind (fun code => execute code im a p) :=
  run_decoded im a p (library_body image)

end RegexRel.SourceMatch.Trust.LeafDotFrames
