module

public import RegexRel.SourceMatch.Trust.ClassLoopFrames

/-! Enter the decoded class scanner and resume the selected terminal frame.
Publication moves the checked AST value into the return slot before
dropping the raw accumulator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassFrames

open ClassFramesCore (Pending Scan walk)
open ClassLoopFrames (always)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open NestedFrames (Attempt erase project)
open ParserReleases (Program)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed nextChar)

def scan (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat) : Option (Bool × Scan) := do
  let cls := im.norm.classes.sh.esc.cls
  let comp := im.norm.classes.program
  guard (comp.init == 9 && comp.initEdge == 10)
  match ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i with
  | none => return (false,.empty (.error
      (ClassFramesCore.ofReport (ParserSites.abortAt s.state.input i).report)
      (fun _ => ParserSites.abortAt s.state.input i)))
  | some (invert,next) =>
    let walked ← walk prog im a policy s gate i (s.state.input.toList.length+1) false next 0 Buffer.empty
    return (invert,walked)

theorem scan_at (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat) (inv : Bool) (next : Nat)
    (entered : ClassRoute.negate im.norm.classes.sh.esc.cls.program im.norm.classes.sh.esc.cls.cursor.program
      (ClassRoute.controls im.norm.classes.sh.esc.cls) s.state i = some (inv,next)) :
    scan prog im a policy s gate i =
      (walk prog im a policy s gate i (s.state.input.toList.length+1) false next 0 Buffer.empty).map
        (inv, ·) := by
  have initialized : (im.norm.classes.program.init == 9 && im.norm.classes.program.initEdge == 10) = true := by
    rw [im.norm.classes.expected]
    rfl
  unfold scan
  dsimp only
  rw [initialized,entered]
  simp only [guard,ite_true,Pure.pure,Bind.bind,Option.bind_some]
  cases walk prog im a policy s gate i (s.state.input.toList.length+1) false next 0 Buffer.empty <;> rfl

theorem scan_projects (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    let old := ClassAllocationPrefix.entries ClassCleanup.canonical im.norm.classes.sh.esc policy s i
    ∃ full, scan ParserReleases.canonical im a policy s always i = some (old.inverted,full) ∧
      ClassLoopFrames.Projects im a policy [] 0 old.scan full := by
  let cls := im.norm.classes.sh.esc.cls
  let inv := ClassLoop.negated ClassLoop.control s.state.input i
  let next := i + if inv then 2 else 1
  have entered : ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i =
    some (inv,next) := by rw [ClassRoute.controls_exact,ClassRoute.negate_exact]
  dsimp only
  unfold ClassAllocationPrefix.entries
  rw [entered,scan_at _ _ _ _ _ _ _ _ _ entered]
  obtain ⟨full,ran,projection⟩ := ClassLoopFrames.walk_projects im a policy s i
    (s.state.input.toList.length+1) false next 0 Buffer.empty ClassUnionStorage.ready_empty (Nat.le_refl _)
  exact ⟨full,by rw [ran]; rfl,projection⟩

def checkedTreeWithSpan (next : Nat) (rows : List Interval) (loc : Unit → Span) : Option Parsed :=
  if wf : rows.all (fun row => decide (row.lo ≤ row.hi)) = true then
    if separated : rows.Pairwise (fun a b : Interval => a.hi < b.lo) then
      some ⟨.charSet ⟨rows,fun row present => of_decide_eq_true (List.all_eq_true.mp wf row present),separated⟩
        (loc ()),next⟩
    else none
  else none

def tree (input : String) (i stop : Nat) (rows : List Interval)
    (wf : RustIntervals.WellFormed rows) (sep : RustIntervals.Separated rows) : Parsed :=
  ⟨.charSet ⟨rows,wf,sep⟩ (RustParserStream.sourceSpan input i stop),stop⟩

def closeTree (prog : Program) (s : ClassRoute.Ready) (i stop count : Nat)
    (acc : Buffer) (rows : List Interval) : Attempt := do
  let value ← checkedTreeWithSpan stop rows (fun _ => ClassEntrySpans.span s i stop)
  let out ← ParserReleases.close prog ParserReleases.identityResidual .characterClass 26
    [(9,.classSet (ClassFramesCore.set acc.rows)),(28,.tree value)]
  return (out.output,⟨[⟨.characterClass,i,26,out.drops⟩],
    [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator count⟩]⟩)

theorem close_tree_return (s : ClassRoute.Ready) (i stop count : Nat) (acc : Buffer)
    (rows : List Interval) (shape : RustIntervals.Normalized rows) :
    closeTree ParserReleases.canonical s i stop count acc rows =
      some (.ok (tree s.state.input i stop rows shape.1 shape.separated),
        ⟨[⟨.characterClass,i,26,[(75,9)]⟩],
          [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator count⟩]⟩) := by
  simp only [closeTree,checkedTreeWithSpan,ClassEntrySpans.span_exact,
    dite_eq_left (List.all_eq_true.mpr (fun row present => decide_eq_true (shape.1 row present))),
    dite_eq_left (show rows.Pairwise (fun a b : Interval => a.hi < b.lo) from shape.separated),
    Bind.bind,Option.bind_some,ParserReleases.class_return]
  rfl

def finish (prog : Program) (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i stop count : Nat) (invert : Bool) (acc : Buffer) : Attempt :=
  match CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program im.norm.classes.sh.program
      policy.alphabet invert acc.rows with
  | some (.ok rows) => closeTree prog s i stop count acc rows
  | _ => none

theorem finish_return (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i stop count : Nat) (invert : Bool) (acc : Buffer) (rows : List Interval)
    (read : CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program im.norm.classes.sh.program
      policy.alphabet invert acc.rows = some (.ok rows)) (shape : RustIntervals.Normalized rows) :
    finish ParserReleases.canonical im policy s i stop count invert acc =
      some (.ok (tree s.state.input i stop rows shape.1 shape.separated),
        ⟨[⟨.characterClass,i,26,[(75,9)]⟩],
          [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator count⟩]⟩) := by
  rw [finish,read]
  exact close_tree_return _ _ _ _ _ _ shape

def run (prog : Program) (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Attempt := do
  let (inv,out) ← scan prog im.base a policy s always i
  match out.ending with
  | .error native _ => some (.error native,out.trace)
  | .refused _ => none
  | .closed stop count acc => NestedFrames.before out.trace (finish prog im.base policy s i stop count inv acc)

def enter (prog : Program) (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Attempt :=
  let cur := im.base.norm.classes.sh.esc.cls.cursor
  match ClassRoute.take cur.program s.state i with
  | some (entry,_) => if entry.character = '[' then run prog im a policy s i else none
  | none => none

theorem enter_bracket (prog : Program) (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (opening : nextChar s.state.input i = some '[') :
    enter prog im a policy s i = run prog im a policy s i := by
  obtain ⟨entry,read,bracket⟩ := Option.map_eq_some_iff.mp opening
  unfold enter
  dsimp only
  rw [ClassRoute.take_exact im.base.norm.classes.sh.esc.cls s i,read]
  change (if entry.character = '[' then run prog im a policy s i else none) = _
  simp only [bracket,ite_true]

abbrev exitSites := ClassFramesCore.exitSites

private theorem source_ranges (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    (ClassCleanup.ranges im a policy s i).output = ParserSites.bracketAt policy s.state.input i :=
  (ClassCleanup.ranges_output im a policy s i).trans
    ((CharsetMatch.ranges_exact im.base a policy s i).trans
      ((ClassMatch.ranges_exact im.base.norm a policy s i).trans
        ((ClassCompilation.ranges_exact im.base.norm.classes a policy s i).trans
          ((ShorthandRoute.ranges_exact im.base.norm.classes.sh a policy s i).trans
            ((EscapeRoute.ranges_exact im.base.norm.classes.sh.esc a policy s i).trans
              ((ClassRoute.ranges_exact im.base.norm.classes.sh.esc.cls a policy s i).trans
                ((ClassEscape.ranges_exact im.base.norm.classes.sh.esc.cls.cursor.lexical.parser a policy
                  s.state.input i).trans (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i))))))))

theorem decode_err (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (fault : ParserSites.Fault)
    (read : (ClassCleanup.ranges im a policy s i).output = .error fault) :
    (ClassCleanup.classNode im a policy s i).output = .error fault := by
  have same := read.symm.trans (source_ranges im a policy s i)
  unfold ClassCleanup.classNode
  dsimp only
  rw [MatchRelB2MirClassRefine.decode_class_exact]
  unfold ParserSites.classAt
  split <;> rename_i observed <;> rw [observed] at same
  · cases same
    rfl
  · contradiction

private theorem decode_ok (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i stop : Nat) (rows : List Interval) (shape : RustIntervals.Normalized rows)
    (read : (ClassCleanup.ranges im a policy s i).output = .ok (rows,stop)) :
    (ClassCleanup.classNode im a policy s i).output =
      .ok (tree s.state.input i stop rows shape.1 shape.separated) := by
  have same := read.symm.trans (source_ranges im a policy s i)
  unfold ClassCleanup.classNode
  dsimp only
  rw [MatchRelB2MirClassRefine.decode_class_exact]
  unfold ParserSites.classAt
  split <;> rename_i observed <;> rw [observed] at same
  · contradiction
  · cases same
    rfl

theorem erase_canonical (im : ClassCleanup.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    erase (run ParserReleases.canonical im a policy s i) =
      some (project (ClassCleanup.classNode im a policy s i)) := by
  let esc := im.base.norm.classes.sh.esc
  let old := ClassAllocationPrefix.entries ClassCleanup.canonical esc policy s i
  obtain ⟨full,scanned,projects⟩ := scan_projects im.base a policy s i
  have source := ClassAllocationPrefix.entries_projects ClassCleanup.canonical esc policy s i
  have canonical := (ClassCleanup.decode_exact im.checked).2.1
  let scannedSource := ClassCleanup.entries im.program esc policy s i
  have projected : scannedSource = ⟨old.output,old.scan.events⟩ := by
    unfold scannedSource
    rw [canonical]
    exact source
  change scan ParserReleases.canonical im.base a policy s always i = some (old.inverted,full) at scanned
  change ClassLoopFrames.Projects im.base a policy [] 0 old.scan full at projects
  have ended := projects.ending
  unfold ClassLoopFrames.EndProject at ended
  unfold run
  rw [scanned]
  simp only [Bind.bind,Option.bind_some]
  cases terminal : old.scan.ending with
  | error fault =>
    rw [terminal] at ended
    rw [ended]
    have scannedError : scannedSource.output = .error fault := by
      rw [projected]
      change old.output = _
      simp [ClassAllocationPrefix.Bracket.output,ClassAllocationPrefix.Scan.output,terminal,Except.map]
    have rangesError : ClassCleanup.ranges im a policy s i = ⟨.error fault,old.scan.events⟩ := by
      unfold ClassCleanup.ranges
      dsimp only
      rw [show ClassCleanup.entries im.program esc policy s i = scannedSource from rfl,scannedError]
      simp [RecursiveCleanup.Run.prepend,projected]
    have value := decode_err im a policy s i fault (congrArg RecursiveCleanup.Run.output rangesError)
    change some (.error (ClassFramesCore.ofFault fault),full.trace.events) =
      some (ParserFrames.raw (ClassCleanup.classNode im a policy s i).output,
        (ClassCleanup.ranges im a policy s i).events)
    rw [value,rangesError,projects.events]
    rfl
  | ok stop =>
    rw [terminal] at ended
    obtain ⟨acc,computed,valid,closed,shape,capacity⟩ := ended
    rw [Nat.zero_add] at closed
    rw [closed]
    let rows := if old.inverted then RustCharsetAlphabet.complement policy.alphabet acc.rows
      else RustCharsetAlphabet.clipped policy.alphabet acc.rows
    obtain ⟨published,normal⟩ := ClassFramesRows.publish_rows im.base policy.alphabet old.inverted acc.rows shape
    have typed : ∀ entry ∈ old.scan.members, ClassScannerStorage.Typed policy entry :=
      ClassScannerStorage.entries_typed ClassCleanup.canonical esc policy s i
    have sameRows : rows = RustParserClass.finish policy old.inverted old.scan.members :=
      computed.published shape typed old.inverted
    let value : RustParserClass.ClassWalk := ⟨old.scan.members,stop⟩
    have scannedOk : scannedSource.output = .ok (old.inverted,value) := by
      rw [projected]
      change old.output = _
      simp [ClassAllocationPrefix.Bracket.output,ClassAllocationPrefix.Scan.output,terminal,Except.map,value]
    have legacy : EscapeRoute.entries esc policy s i = .ok (old.inverted,value) := by
      rw [← ClassCleanup.entries_output]
      unfold scannedSource at scannedOk
      rw [canonical] at scannedOk
      exact scannedOk
    have finished : CharsetMatch.finish im.base a policy old.inverted value = some (.ok rows) := by
      rw [CharsetMatch.finish_scanned im.base a policy s i _ _ legacy,sameRows]
    have rangesOk : ClassCleanup.ranges im a policy s i =
        ⟨.ok (rows,stop),old.scan.events ++
          [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator old.scan.members.length⟩]⟩ := by
      unfold ClassCleanup.ranges
      dsimp only
      rw [show ClassCleanup.entries im.program esc policy s i = scannedSource from rfl,scannedOk,canonical]
      dsimp only
      rw [finished]
      simp only [projected,RecursiveCleanup.Run.prepend]
      rfl
    have actual : finish ParserReleases.canonical im.base policy s i stop old.scan.members.length old.inverted acc =
        some (.ok (tree s.state.input i stop rows normal.2.1 normal.2.separated),
          ⟨[⟨.characterClass,i,26,[(75,9)]⟩],
            [⟨.transfer,23,⟨.classPublished,1⟩⟩,⟨.drop,75,ClassCleanup.accumulator old.scan.members.length⟩]⟩) :=
      finish_return _ _ _ _ _ _ _ _ _ published normal.2
    change erase (NestedFrames.before full.trace
      (finish ParserReleases.canonical im.base policy s i stop old.scan.members.length old.inverted acc)) = _
    rw [actual]
    have value := decode_ok im a policy s i stop rows normal.2 (congrArg RecursiveCleanup.Run.output rangesOk)
    change some (.ok _,full.trace.events ++ _) = some
      (ParserFrames.raw (ClassCleanup.classNode im a policy s i).output,
        (ClassCleanup.ranges im a policy s i).events)
    rw [value,rangesOk,projects.events]
    rfl

theorem erase_run (prog : Program) (decoded : ParserReleases.decode mir = some prog)
    (im : ClassCleanup.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    erase (run prog im a policy s i) = some (project (ClassCleanup.classNode im a policy s i)) := by
  rw [(ParserReleases.decode_exact decoded).1]
  exact erase_canonical im a policy s i

end RegexRel.SourceMatch.Trust.ClassFrames
