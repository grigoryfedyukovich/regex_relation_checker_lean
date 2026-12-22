module

public import RegexRel.SourceMatch.Trust.ParserCleanup

/-! Ownership of the local buffers in parse_alt, parse_concat, and parse_repeat.
The projection counts the initialized values owned by each local and follows
normal-return drop and move edges. The cursor, nested storage and primitive
box/vector services have the domains of the decoded parser. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RecursiveCleanup

open PublicPin (Body pin54102 pin54411 pin54657 pin56131)
open ParserCleanup (Drop)
open ParserSites (Result abortAt)
open RustParserRecursive (Parsed Sequence concatNode)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)

structure Exit where
  block : Nat
  slot : Nat
  target : Nat
  deriving DecidableEq, Repr

structure Cleanup where
  clear : Nat
  live : Exit
  deriving DecidableEq, Repr

structure Program where
  altFirst : Exit
  altLater : Exit
  altFinish : Cleanup
  catFailure : Exit
  catFinish : Cleanup
  repeatFinish : Cleanup
  groupFailure : Exit
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨8,6,37⟩,⟨22,4,37⟩,⟨36,⟨39,4,36⟩⟩,
    ⟨15,4,33⟩,⟨32,⟨35,4,32⟩⟩,⟨58,⟨60,2,58⟩⟩,⟨70,28,71⟩⟩

def readBody (image : List String) (body : Body) : Option (List PublicPin.Block) := do
  let code ← stripSuffix "\n}\n" (body.codeAt image)
  ((code.splitOn "\n\n").zipIdx).mapM fun (raw, pc) => MatchExecution.readBlock raw pc

def exit (blocks : List PublicPin.Block) (pc : Nat) : Option Exit := do
  let drop ← ParserCleanup.readDrop blocks pc
  return ⟨pc, drop.localId, drop.next⟩

def cleanup (blocks : List PublicPin.Block) (pc reg : Nat) : Option Cleanup := do
  let block ← blocks[pc]?
  let text ← stripPrefix (s!"switchInt(copy _{reg}) -> [0: bb") block.terminator
  let text ← stripSuffix "];" text
  let [clear,live] := text.splitOn ", otherwise: bb" | none
  return ⟨← clear.toNat?, ← exit blocks (← live.toNat?)⟩

def candidate (image : List String) : Option Program := do
  let alt ← readBody image pin54102
  let cat ← readBody image pin54411
  let rep ← readBody image pin54657
  let atom ← readBody image pin56131
  return ⟨← exit alt 8, ← exit alt 22, ← cleanup alt 35 40,
    ← exit cat 15, ← cleanup cat 31 35, ← cleanup rep 61 88, ← exit atom 70⟩

def bodies : List Body := [pin54102, pin54411, pin54657, pin56131]

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let p ← candidate image
  if bodies.all (·.check image) && decide (p = canonical) then some p else none

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    candidate (Artifact.rows mir) = some p ∧ p = canonical ∧
      ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows mir) := by
  obtain ⟨q, read, checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · rename_i accepted
    cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨read, accepted.2, fun b hb =>
      PublicPin.Body.check_iff.mp (List.all_eq_true.mp accepted.1 b hb)⟩
  · contradiction

inductive Local where
  | altSeed | altItems | catItems | repeatAtom | groupTree
  | classAccumulator | classLeft | classRight | classRange | classPublished
  deriving DecidableEq, Repr

def Local.slot : Local → Nat
  | .altSeed => 6
  | .altItems | .catItems => 4
  | .repeatAtom => 2
  | .groupTree => 28
  | .classAccumulator => 9
  | .classLeft => 34
  | .classRight => 53
  | .classRange => 91
  | .classPublished => 22

structure Owner where
  kind : Local
  children : Nat
  deriving DecidableEq, Repr

inductive Action where
  | drop | pop | transfer
  deriving DecidableEq, Repr

structure Event where
  action : Action
  block : Nat
  owner : Owner
  deriving DecidableEq, Repr

structure Run (α : Type) where
  output : Result α
  events : List Event := []

def Run.prepend (events : List Event) (r : Run α) : Run α :=
  {r with events := events ++ r.events}

theorem Run.prepend_output (events : List Event) (r : Run α) :
    (r.prepend events).output = r.output := rfl

def Run.map (f : α → β) (r : Run α) : Run β :=
  ⟨r.output.map f, r.events⟩

/-- A destructor consumes a live local with the decoded slot and successor.
The returned frame has no local owner. -/
def release (path : Exit) (resume : Nat) : Option Owner → Option (Option Owner × List Event)
  | none => none
  | some o => do
    guard (path.slot == o.kind.slot && path.target == resume)
    return (none,[⟨.drop,path.block,o⟩])

def leave (path : Cleanup) (resume : Nat) (o : Option Owner) : Option (List Event) := do
  guard (path.clear == resume)
  match o with
  | none => return []
  | some owned =>
    let (after, events) ← release path.live resume (some owned)
    guard after.isNone
    return events

def returning (input : String) (i : Nat) (out : Result α) : Option (List Event) → Run α
  | some events => ⟨out,events⟩
  | none => ⟨.error (abortAt input i),[]⟩

def failed (path : Exit) (pc : Nat) (o : Owner) (input : String) (i : Nat) (e : ParserSites.Fault) : Run α :=
  returning input i (.error e) ((release path pc (some o)).map Prod.snd)

theorem release_once {path : Exit} {resume : Nat} {o after : Option Owner} {events : List Event}
    (released : release path resume o = some (after, events)) :
    after = none ∧ release path resume after = none := by
  cases o with
  | none => contradiction
  | some owned =>
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp released
    have h := congrArg Prod.fst (Option.some.inj eq)
    change none = after at h
    subst after
    exact ⟨rfl, rfl⟩

def repeatValue (p : Program) (q : Repetition.Program) (policy : Policy)
    (input : String) (i : Nat) (atom : Run Parsed) : Run Parsed :=
  let go := returning (α := Parsed) input i
  let owned : Owner := ⟨.repeatAtom,1⟩
  Run.prepend atom.events (match Repetition.resumed q.atom 4 5 input i atom.output with
  | .error e => ⟨.error e,[]⟩
  | .ok a =>
    match Repetition.quant q policy input a.next with
    | .error e => go (.error e) (leave p.repeatFinish 58 (some owned))
    | .ok none =>
      let pc := if q.look.zero = 8 && (RustParserRecursive.nextChar input a.next).isNone then 8 else 9
      (go (.ok a) (leave p.repeatFinish 58 none)).prepend [⟨.transfer,pc,owned⟩]
    | .ok (some bound) =>
      match Repetition.suffix q input bound.next with
      | some e => go (.error e) (leave p.repeatFinish 58 (some owned))
      | none => ⟨.ok ⟨RustParserRepeat.repeated input a.expr bound,bound.next⟩,
          [⟨.transfer,55,owned⟩]⟩)

theorem repeat_output (q : Repetition.Program) (policy : Policy)
    (input : String) (i : Nat) (atom : Run Parsed) :
    (repeatValue canonical q policy input i atom).output =
      Repetition.afterAtom q policy input i atom.output := by
  unfold repeatValue Repetition.afterAtom Repetition.run
  dsimp only
  cases Repetition.resumed q.atom 4 5 input i atom.output with
  | error => rfl
  | ok a =>
    simp only [Bind.bind,Except.bind]
    cases Repetition.quant q policy input a.next with
    | error => rfl
    | ok qv =>
      cases qv with
      | none => rfl
      | some b =>
        dsimp only
        cases Repetition.suffix q input b.next <;> rfl

def catFinish (p : Program) (input : String) (i count : Nat) : Run Sequence :=
  let out : Result Sequence := .ok ⟨[], i⟩
  let owned : Owner := ⟨.catItems,count⟩
  match count with
  | 0 => returning input i out (leave p.catFinish 32 (some owned))
  | 1 => (returning input i out (leave p.catFinish 32 (some ⟨.catItems,0⟩))).prepend [⟨.pop,23,owned⟩]
  | _ + 2 => (returning input i out (leave p.catFinish 32 none)).prepend [⟨.transfer,22,owned⟩]

theorem cat_finish_output (input : String) (i count : Nat) :
    (catFinish canonical input i count).output = .ok ⟨[], i⟩ := by
  cases count with
  | zero => rfl
  | succ n => cases n <;> rfl

def sequence (p : Program) (im : CursorRoute.Image mir) (policy : Policy) (s : CursorRoute.State)
    (leaf : Nat → Run Parsed) (rest : Nat → Nat → Run Sequence) (i count : Nat) : Run Sequence :=
  let base := im.lexical.parser.base
  match Concatenation.decision base.concat (CursorRoute.nextChar im.program s i) with
  | some 16 => catFinish p s.input i count
  | some 9 =>
    let r := repeatValue p base.quant policy s.input i (leaf i)
    Run.prepend r.events (match r.output with
    | .error e =>
      if Parser.branchTarget base.concat.result "1" = some 14 then
        failed p.catFailure 33 ⟨.catItems,count⟩ s.input i e
      else ⟨.error (abortAt s.input i),[]⟩
    | .ok node =>
      if Parser.branchTarget base.concat.result "0" = some 13 then
        (rest node.next (count + 1)).map fun tail => (⟨node.expr :: tail.expressions,tail.next⟩ : Sequence)
      else ⟨.error (abortAt s.input i),[]⟩)
  | _ => ⟨.error (abortAt s.input i),[]⟩

theorem sequence_output (im : CursorRoute.Image mir) (policy : Policy) (s : CursorRoute.State)
    (leaf : Nat → Run Parsed) (rest : Nat → Nat → Run Sequence) (plain : Nat → Result Sequence)
    (tail : ∀ j k, (rest j k).output = plain j) (i count : Nat) :
    (sequence canonical im policy s leaf rest i count).output =
      CursorRoute.sequenceStep im policy s (fun j => (leaf j).output) plain i := by
  unfold sequence CursorRoute.sequenceStep
  dsimp only
  generalize Concatenation.decision im.lexical.parser.base.concat (CursorRoute.nextChar im.program s i) = target
  by_cases stop : target = some 16
  · subst target
    exact cat_finish_output _ _ _
  by_cases proceed : target = some 9
  · subst target
    simp only [Run.prepend_output,repeat_output,Concatenation.resumeStep]
    cases Repetition.afterAtom im.lexical.parser.base.quant policy s.input i (leaf i).output with
    | error e =>
      by_cases edge : Parser.branchTarget im.lexical.parser.base.concat.result "1" = some 14 <;>
        simp only [edge, ite_true, ite_false] <;> rfl
    | ok node =>
      by_cases edge : Parser.branchTarget im.lexical.parser.base.concat.result "0" = some 13
      · simp only [edge, ite_true, Run.map, tail, Bind.bind, Except.bind]
        cases plain node.next <;> rfl
      · simp only [edge, ite_false]
  · split <;> split <;> first | contradiction | rfl

def altFinish (p : Program) (input : String) (i count : Nat) : Run Sequence :=
  let out : Result Sequence := .ok ⟨[], i⟩
  if count = 1 then
    (returning input i out (leave p.altFinish 36 (some ⟨.altItems,0⟩))).prepend
      [⟨.pop,29,⟨.altItems,1⟩⟩]
  else if 1 < count then
    (returning input i out (leave p.altFinish 36 none)).prepend
      [⟨.transfer,32,⟨.altItems,count⟩⟩]
  else ⟨.error (abortAt input i),[]⟩

theorem alt_finish_output (input : String) (i count : Nat) (live : 0 < count) :
    (altFinish canonical input i count).output = .ok ⟨[], i⟩ := by
  by_cases one : count = 1
  · simp [altFinish, one, returning, leave, release, canonical, Run.prepend, Local.slot, guard]
  · have many : 1 < count := by omega
    simp [altFinish, one, many, returning, leave, canonical, Run.prepend, guard]

def branches (p : Program) (im : CursorRoute.Image mir) (s : CursorRoute.State)
    (cat : Nat → Run Sequence) (rest : Nat → Nat → Run Sequence) (i count : Nat) : Run Sequence :=
  let rules := im.lexical.parser.base.parser.alternation
  match Parser.Alternation.repeatDecision rules (CursorRoute.nextChar im.program s i) with
  | some 23 => altFinish p s.input i count
  | some 16 =>
    match CursorRoute.bump im.program {s with pos := i} with
    | some ⟨some _, start, _⟩ =>
      let r := cat start
      Run.prepend r.events (match r.output with
      | .error e =>
        if Parser.branchTarget rules.later "1" = some 21 then
          failed p.altLater 37 ⟨.altItems,count⟩ s.input i e
        else ⟨.error (abortAt s.input start),[]⟩
      | .ok branch =>
        if Parser.branchTarget rules.later "0" = some 20 then
          (rest branch.next (count + 1)).map fun tail =>
            (⟨concatNode s.input start branch.next branch.expressions :: tail.expressions,tail.next⟩ : Sequence)
        else ⟨.error (abortAt s.input start),[]⟩)
    | _ => ⟨.error (abortAt s.input i),[]⟩
  | _ => ⟨.error (abortAt s.input i),[]⟩

theorem branches_output (im : CursorRoute.Image mir) (s : CursorRoute.State)
    (cat : Nat → Run Sequence) (rest : Nat → Nat → Run Sequence) (plain : Nat → Result Sequence)
    (tail : ∀ j k, 0 < k → (rest j k).output = plain j) (i count : Nat) (live : 0 < count) :
    (branches canonical im s cat rest i count).output =
      CursorRoute.branches im s (fun j => (cat j).output) plain i := by
  unfold branches CursorRoute.branches
  dsimp only
  generalize Parser.Alternation.repeatDecision im.lexical.parser.base.parser.alternation
    (CursorRoute.nextChar im.program s i) = target
  by_cases stop : target = some 23
  · subst target
    exact alt_finish_output _ _ _ live
  by_cases proceed : target = some 16
  · subst target
    cases CursorRoute.bump im.program {s with pos := i} with
    | none => rfl
    | some read =>
      rcases read with ⟨item,start,blocks⟩
      cases item with
      | none => rfl
      | some entry =>
        simp only [Run.prepend_output, Parser.Alternation.concatReturn]
        cases (cat start).output with
        | error e =>
          by_cases edge : Parser.branchTarget im.lexical.parser.base.parser.alternation.later "1" = some 21 <;>
            simp only [edge, ite_true, ite_false] <;> rfl
        | ok branch =>
          by_cases edge : Parser.branchTarget im.lexical.parser.base.parser.alternation.later "0" = some 20
          · simp only [edge, ite_true, Run.map, tail _ _ (Nat.zero_lt_succ _), Bind.bind, Except.bind]
            cases plain branch.next <;> rfl
          · simp only [edge, ite_false]
            rfl
  · split <;> split <;> first | contradiction | rfl

def alternate (p : Program) (im : CursorRoute.Image mir) (s : CursorRoute.State)
    (cat : Nat → Run Sequence) (rest : Nat → Nat → Run Sequence) (i : Nat) : Run Parsed :=
  let rules := im.lexical.parser.base.parser.alternation
  match CursorRoute.offset im.program {s with pos := i} with
  | none => ⟨.error (abortAt s.input i),[]⟩
  | some start =>
    let r := cat i
    Run.prepend r.events (match r.output with
    | .error e =>
      if Parser.branchTarget rules.first "1" = some 7 then
        failed p.altFirst 37 ⟨.altSeed,0⟩ s.input i e
      else ⟨.error (abortAt s.input i),[]⟩
    | .ok first =>
      if Parser.branchTarget rules.first "0" = some 6 then
        ((rest first.next 1).map fun (tail : Sequence) =>
          let firstExpr := concatNode s.input i first.next first.expressions
          match tail.expressions with
          | [] => (⟨firstExpr,tail.next⟩ : Parsed)
          | others => ⟨.alt (firstExpr :: others) ⟨start,RustParserStream.currentOffset s.input tail.next⟩,tail.next⟩
        ).prepend [⟨.transfer,41,⟨.altSeed,1⟩⟩]
      else ⟨.error (abortAt s.input i),[]⟩)

theorem alternate_output (im : CursorRoute.Image mir) (s : CursorRoute.State)
    (cat : Nat → Run Sequence) (rest : Nat → Nat → Run Sequence) (plain : Nat → Result Sequence)
    (tail : ∀ j k, 0 < k → (rest j k).output = plain j) (i : Nat) :
    (alternate canonical im s cat rest i).output =
      CursorRoute.alternate im s (fun j => (cat j).output) plain i := by
  unfold alternate CursorRoute.alternate
  dsimp only
  cases CursorRoute.offset im.program {s with pos := i} with
  | none => rfl
  | some start =>
    simp only [Run.prepend_output,Parser.Alternation.concatReturn]
    cases (cat i).output with
    | error e =>
      by_cases edge : Parser.branchTarget im.lexical.parser.base.parser.alternation.first "1" = some 7 <;>
        simp only [edge, ite_true, ite_false] <;> rfl
    | ok first =>
      by_cases edge : Parser.branchTarget im.lexical.parser.base.parser.alternation.first "0" = some 6
      · simp only [edge, ite_true, Run.prepend_output, Run.map, tail _ _ (by decide : 0 < 1), Bind.bind, Except.bind]
        cases plain first.next with
        | error => rfl
        | ok seq =>
          rcases seq with ⟨xs,next⟩
          cases xs <;> rfl
      · simp only [edge, ite_false]
        rfl

def group (p : Program) (atom : Atom.Program) (s : String)
    (alt : Nat → Run Parsed) (i : Nat) : Run Parsed :=
  match Atom.groupTarget atom (RustParserRecursive.nextChar s (i + 1)) with
  | some 30 =>
    let child := alt (i + 1)
    Run.prepend child.events (match child.output with
    | .error e =>
      if Parser.branchTarget atom.child "1" = some 34 then ⟨.error e,[]⟩
      else ⟨.error (abortAt s i),[]⟩
    | .ok tree =>
      if Parser.branchTarget atom.child "0" = some 33 then
        match Atom.groupEnd atom s i tree with
        | .error e => failed p.groupFailure 71 ⟨.groupTree,1⟩ s i e
        | .ok result => ⟨.ok result,[⟨.transfer,50,⟨.groupTree,1⟩⟩]⟩
      else ⟨.error (abortAt s i),[]⟩)
  | _ => ⟨Atom.group atom s (fun j => (alt j).output) i,[]⟩

theorem group_output (atom : Atom.Program) (s : String) (alt : Nat → Run Parsed) (i : Nat) :
    (group canonical atom s alt i).output = Atom.group atom s (fun j => (alt j).output) i := by
  unfold group
  split
  · rename_i hit
    simp only [Atom.group,hit,Run.prepend_output]
    cases (alt (i + 1)).output with
    | error e =>
      by_cases edge : Parser.branchTarget atom.child "1" = some 34 <;>
        simp only [edge, ite_true, ite_false]
    | ok tree =>
      by_cases edge : Parser.branchTarget atom.child "0" = some 33
      · simp only [edge, ite_true]
        cases Atom.groupEnd atom s i tree <;> rfl
      · simp only [edge, ite_false]
  · rfl

def leafWith (p : Program) (im : CursorRoute.Image mir) (s : CursorRoute.State)
    (plain : (Nat → Result Parsed) → Nat → Result Parsed)
    (alt : Nat → Run Parsed) (i : Nat) : Run Parsed :=
  let atom := im.lexical.parser.base.atom
  let fallback : Run Parsed := ⟨plain (fun j => (alt j).output) i, []⟩
  match CursorRoute.bump im.program {s with pos := i} with
  | some ⟨some e, _, _⟩ =>
    if Parser.branchTarget atom.initial "0" = some 5 ∧ atom.select.target e.character = 17 then
      group p atom s.input alt i
    else fallback
  | _ => fallback

def leaf (p : Program) (im : ShorthandRoute.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Run Parsed) (i : Nat) : Run Parsed :=
  leafWith p im.esc.cls.cursor s.state (ShorthandRoute.atom im a policy s) alt i

theorem leaf_output (im : ShorthandRoute.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Run Parsed) (i : Nat) :
    (leaf canonical im a policy s alt i).output =
      ShorthandRoute.atom im a policy s (fun j => (alt j).output) i := by
  unfold leaf leafWith
  dsimp only
  split
  · rename_i e n h moved
    split
    · rename_i marks
      rw [group_output,ShorthandRoute.atom,moved]
      simp only [marks.1, ite_true, ShorthandRoute.dispatch,ClassRoute.dispatch,CursorRoute.dispatch,
        ClassEscape.dispatch, marks.2, show (17 : Nat) ≠ 9 by decide, ite_false]
      rfl
    · rfl
  · rfl

structure Layer where
  leaf : Nat → Run Parsed
  cat : Nat → Nat → Run Sequence
  branches : Nat → Nat → Run Sequence
  alt : Nat → Run Parsed

/-- Run the cleanup projection with the same chosen leaf operation at every
recursive depth. A leaf service can handle classes, escapes and literals,
while using `leafWith` to carry events from its recursive group calls. -/
def layerWith (p : Program) (cur : CursorRoute.Image mir) (policy : Policy) (s : CursorRoute.State)
    (bottom : ParserSites.Layer) (atom : (Nat → Run Parsed) → Nat → Run Parsed) : Nat → Layer
  | 0 =>
    ⟨fun i => ⟨bottom.leaf i,[]⟩,fun i _ => ⟨bottom.cat i,[]⟩,
      fun i _ => ⟨bottom.branches i,[]⟩,fun i => ⟨bottom.alt i,[]⟩⟩
  | n + 1 =>
    let prev := layerWith p cur policy s bottom atom n
    ⟨atom prev.alt,
      sequence p cur policy s prev.leaf prev.cat,
      branches p cur s (fun i => prev.cat i 0) prev.branches,
      alternate p cur s (fun i => prev.cat i 0) prev.branches⟩

def Projects (traced : Layer) (plain : ParserSites.Layer) : Prop :=
  (∀ i, (traced.leaf i).output = plain.leaf i) ∧
  (∀ i k, (traced.cat i k).output = plain.cat i) ∧
  (∀ i k, 0 < k → (traced.branches i k).output = plain.branches i) ∧
  (∀ i, (traced.alt i).output = plain.alt i)

theorem layer_with_output (p : Program) (bound : p = canonical) (cur : CursorRoute.Image mir)
    (policy : Policy) (s : CursorRoute.State) (plain : Nat → ParserSites.Layer)
    (plainAtom : (Nat → Result Parsed) → Nat → Result Parsed)
    (atom : (Nat → Run Parsed) → Nat → Run Parsed)
    (atomOutput : ∀ alt i, (atom alt i).output = plainAtom (fun j => (alt j).output) i)
    (step : ∀ n, plain (n + 1) =
      let prev := plain n
      ⟨plainAtom prev.alt, CursorRoute.sequenceStep cur policy s prev.leaf prev.cat,
        CursorRoute.branches cur s prev.cat prev.branches, CursorRoute.alternate cur s prev.cat prev.branches⟩)
    (fuel : Nat) : Projects (layerWith p cur policy s (plain 0) atom fuel) (plain fuel) := by
  subst p
  induction fuel with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨hLeaf,hCat,hBranches,hAlt⟩
    unfold Projects
    rw [layerWith, step]
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rw [atomOutput,funext hAlt]
    · intro i count
      rw [sequence_output _ _ _ _ _ _ hCat,funext hLeaf]
    · intro i count live
      rw [branches_output _ _ _ _ _ hBranches _ _ live,funext (fun j => hCat j 0)]
    · intro i
      rw [alternate_output _ _ _ _ _ hBranches,funext (fun j => hCat j 0)]

def layer (p : Program) (im : ShorthandRoute.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Nat → Layer :=
  layerWith p im.esc.cls.cursor policy s.state (ShorthandRoute.layer im a policy s 0) (leaf p im a policy s)

theorem all_depths (p : Program) (bound : p = canonical) (im : ShorthandRoute.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (fuel : Nat) :
    Projects (layer p im a policy s fuel) (ShorthandRoute.layer im a policy s fuel) := by
  subst p
  exact layer_with_output canonical rfl _ _ _ (ShorthandRoute.layer im a policy s)
    (ShorthandRoute.atom im a policy s) (leaf canonical im a policy s) (leaf_output im a policy s) (fun _ => rfl) fuel

def grammar (p : Program) (im : ShorthandRoute.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) : Run Parsed :=
  (layer p im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos

def recursiveOutput (out : Result Parsed) : Except FrontendError (Parsed × Nat) :=
  match out with
  | .ok tree => .ok (tree, tree.next)
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))

theorem grammar_output (p : Program) (bound : p = canonical) (im : ShorthandRoute.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recursiveOutput (grammar p im a policy s).output = ShorthandRoute.recurse im a policy s := by
  unfold grammar ShorthandRoute.recurse
  rw [(all_depths p bound im a policy s _).2.2.2 s.state.pos]
  cases (ShorthandRoute.layer im a policy s _).alt s.state.pos <;> rfl

structure ParsedRun where
  result : ParserCleanup.Result Parsed
  events : List Event

def finish (p : ParserCleanup.Program) (im : ShorthandRoute.Image mir)
    (s : ClassRoute.Ready) (root : Except FrontendError (Parsed × Nat)) :
    Option (ParserCleanup.Result Parsed) := do
  let parser := im.esc.cls.cursor.lexical.parser.base
  match root with
  | .error e =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    ParserCleanup.close p ⟨some s,none,[]⟩ 23 (.error e)
  | .ok (tree,pos) =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let trailing ← CursorRoute.peek im.esc.cls.cursor.program {s.state with pos}
    let frame : ParserCleanup.Frame ClassRoute.Ready Parsed := ⟨some s,some tree,[]⟩
    match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
    | some 8 =>
      let entry ← trailing
      let error ← Parser.trailingError entry
      ParserCleanup.close p frame 22 (.error error)
    | some 17 =>
      match RecursiveParser.Anchors.run parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        ParserCleanup.close p frame 20 (.ok tree)
      | .error e =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        ParserCleanup.close p frame 22 (.error e)
    | _ => none

theorem finish_exact (p : ParserCleanup.Program) (im : ShorthandRoute.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) :
    finish p im s (ShorthandRoute.recurse im a policy s) = ParserCleanup.inner p im a policy s := rfl

structure Certificate (files : PublicPin.Files) where
  base : ParserCleanup.Certificate files
  program : Program
  decoded : decode base.base.base.prior.base.shared.outer.core.exec.base.report.text = some program

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ParserCleanup.certify files
  match read : decode base.base.base.prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some program => return ⟨base,program,read⟩

def parse (p : Program) (outer : ParserCleanup.Program) (im : ShorthandRoute.Image mir)
    (cfg : NativeConfig) (input : String) : Option ParsedRun := do
  if width : input.utf8ByteSize < 2^64 then
    let s := ClassRoute.boot im.esc.cls input width
    let traced := grammar p im MatchRelB2MirEndpoint.defaultAddress cfg.policy s
    let result ← finish outer im s (recursiveOutput traced.output)
    match result.output with
    | .ok _ => return ⟨result,traced.events⟩
    | .error e =>
      let e' ← Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e
      return ⟨{result with output := .error e'},traced.events⟩
  else none

theorem parse_exact (p : Program) (bound : p = canonical) (outer : ParserCleanup.Program)
    (im : ShorthandRoute.Image mir) (cfg : NativeConfig) (input : String) :
    (parse p outer im cfg input).map ParsedRun.result = ParserCleanup.parse outer im cfg input := by
  unfold parse ParserCleanup.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width]
    dsimp only
    rw [grammar_output p bound, finish_exact]
    cases ParserCleanup.inner outer im MatchRelB2MirEndpoint.defaultAddress cfg.policy
      (ClassRoute.boot im.esc.cls input width) with
    | none => rfl
    | some result =>
      rcases result with ⟨out,drops⟩
      cases out with
      | ok => rfl
      | error e =>
        simp only [Bind.bind,Option.bind_some,Pure.pure]
        cases Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e <;> rfl
  · rw [dite_eq_right width, dite_eq_right width]
    rfl

def parseCertified {files : PublicPin.Files} (c : Certificate files) (cfg : NativeConfig)
    (input : String) : Option ParsedRun :=
  parse c.program c.base.cleanup (DecodedMatch.parser c.base.base) cfg input

def prepare {files : PublicPin.Files} (c : Certificate files) (rs : RustNfaArena.Resources)
    (cfg : NativeConfig) (pattern : String) : Option MatchPipeline.Prepared := do
  let root ← parseCertified c cfg pattern
  match root.result.output with
  | .error e => return .error e
  | .ok tree =>
    let programs := c.base.base.base
    let g ← ConstructorRoute.fromExpr programs.nodes programs.prior.base.shared.compiler
      programs.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (RustParserAnchors.eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact {files : PublicPin.Files} (c : Certificate files) (rs : RustNfaArena.Resources)
    (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = ParserCleanup.prepare c.base rs cfg pattern := by
  unfold prepare ParserCleanup.prepare parseCertified
  rw [← parse_exact c.program (decode_exact c.decoded).2.1]
  cases parse c.program c.base.cleanup (DecodedMatch.parser c.base.base) cfg pattern <;> rfl

def execute {files : PublicPin.Files} (c : Certificate files) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) : MatchRelG3Lift.Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    DecodedMatch.analyzePrepared c.base.base rs time cfg g input).bind
      (MatchRoute.finish time cfg pattern input)

theorem execute_exact {files : PublicPin.Files} (c : Certificate files) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = ParserCleanup.execute c.base rs time cfg pattern input := by
  simp only [execute, ParserCleanup.execute, prepare_exact]

theorem public_eq {files : PublicPin.Files} (c : Certificate files)
    (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (ParserCleanup.public_eq c.base domain)

end RegexRel.SourceMatch.Trust.RecursiveCleanup
