module

public import RegexRel.SourceMatch.Trust.LeafPairedRelease
public import RegexRel.SourceMatch.Trust.LeafAnalyzeInline
public import RegexRel.SourceMatch.Trust.NestedLedger

/-! Optional corroboration of the full ordinary parser receipt. The
supplementary image is indexed by its supplied bytes, while the ordinary
image is the actual FrameMatch artifact. A reproducer can establish a
common Rust source and compiler for the two images outside Lean. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafReachedParser

open LeafResidualCalls (bodyNumber releaseSites)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open ParserReleases (Routine Program Value Block)
open PublicMatchExecution (ImageText)
open RustParserRecursive (Parsed)

variable {files : PublicPin.Files} {mir inlineMir : String}

structure Certificate (c : FrameMatch.Certificate files) (inlineMir : String) where
  parser : LeafTryMoves.Certificate (ImageText c.base.base.charset) inlineMir
  analyzer : LeafAnalyzeInline.Certificate (ImageText c.base.base.charset) inlineMir

def certify (c : FrameMatch.Certificate files) (inlineMir : String) : Option (Certificate c inlineMir) := do
  let mir := ImageText c.base.base.charset
  return ⟨← LeafTryMoves.certify mir inlineMir, ← LeafAnalyzeInline.certify mir inlineMir⟩

def blockAt (program : Program) (r : Routine) (pc : Nat) : Option Block :=
  (program.find? (fun (k,_) => k == r)).bind fun (_,table) => ParserReleases.slot table pc

def forwarded (r : Routine) (pc : Nat) : Prop :=
  r = .atom ∧ (pc = 14 ∨ pc = 16 ∨ pc = 69)

theorem footprint_covered (r : Routine) (pc : Nat) (ops : List NestedLedger.Op)
    (selected : NestedLedger.footprint r pc = some ops) :
    (blockAt ParserReleases.canonical r pc).isSome = true ∨ forwarded r pc := by
  fun_cases NestedLedger.footprint r pc
  all_goals first
    | exact .inl (by decide +kernel)
    | exact .inr (by unfold forwarded; decide +kernel)
    | simp_all [NestedLedger.footprint.eq_def]

theorem residual_at {p : Program} (checked : ParserReleases.decode mir = some p)
    (r : Routine) (pc : Nat) (block : Block) (src next : Nat) (read : blockAt p r pc = some block)
    (residual : block.tail = .residual src next) : (bodyNumber r,pc,src,next) ∈ releaseSites := by
  rcases (ParserReleases.decode_exact checked).1 with rfl
  obtain ⟨⟨who,table⟩,found,slot⟩ := Option.bind_eq_some_iff.mp read
  have key := List.find?_some found
  change (who == r) = true at key
  rcases beq_iff_eq.mp key with rfl
  exact LeafPairedRelease.admitted_residual (List.mem_of_find?_eq_some found) slot residual

structure ReachedPC (c : FrameMatch.Certificate files) (evidence : Certificate c inlineMir)
    (routine : Routine) (pc : Nat) : Prop where
  registered : (blockAt c.exits routine pc).isSome = true ∨ forwarded routine pc
  residual : ∀ block src next, blockAt c.exits routine pc = some block →
    block.tail = .residual src next →
    (bodyNumber routine,pc,src,next) ∈ releaseSites ∧
    ∃ code, LeafResidualInline.codeAt evidence.parser.residual.blocks (bodyNumber routine) pc = some code ∧
      ∀ error, LeafResidualInline.serviceAt evidence.parser.residual (bodyNumber routine) pc error = some error
  continuations : ∀ block src next, blockAt c.exits routine pc = some block →
    block.tail = .residual src next →
    ∃ pair ∈ evidence.parser.pairs,
      LeafTryMoves.releaseKey pair.key = (bodyNumber routine,pc,src,next) ∧ pair.wired = true

theorem reachedPC (c : FrameMatch.Certificate files) (evidence : Certificate c inlineMir)
    (r : Routine) (pc : Nat)
    (registered : (blockAt c.exits r pc).isSome = true ∨ forwarded r pc) :
    ReachedPC c evidence r pc := by
  refine ⟨registered,?_,?_⟩
  · intro block src next read residual
    have selected := residual_at c.decoded r pc block src next read residual
    refine ⟨selected,?_⟩
    have listed := List.all_eq_true.mp LeafResidualInline.release_pairs _ selected
    rw [← evidence.parser.residual.blocks_exact] at listed
    cases found : LeafResidualInline.codeAt evidence.parser.residual.blocks (bodyNumber r) pc with
    | none => simp [found] at listed
    | some code =>
      exact ⟨code,rfl,fun error =>
        congrFun (LeafResidualInline.selected_service_exact evidence.parser.residual r pc src next selected) error⟩
  · intro block src next read residual
    exact evidence.parser.release _ (residual_at c.decoded r pc block src next read residual)

def chooseRoot (im : ParserFrames.Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) : Option (Nat × List (Nat × Value)) := do
  let cur := im.base.charset.norm.classes.sh.esc.cls.cursor
  let parser := cur.lexical.parser.base
  match child with
  | .error error =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    return (6,[(3,.cursor s),(5,.broken error)])
  | .ok tree =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let found ← CursorRoute.peek cur.program {s.state with pos := tree.next}
    match Parser.branchTarget parser.parser.trailing (if found.isSome then "1" else "0") with
    | some 8 =>
      let entry ← found
      let error ← LeafRootDiagnostics.trailing im.faults cur entry
      return (16,[(3,.cursor s),(4,.tree tree),(16,.error error)])
    | some 17 =>
      match ← LeafRootDiagnostics.anchors im.faults parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        return (20,[(3,.cursor s),(4,.tree tree)])
      | .error error =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        return (21,[(3,.cursor s),(4,.tree tree),(30,.broken error)])
    | _ => none

theorem chooseRoot_exact (program : Program) (im : ParserFrames.Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) :
    ((chooseRoot im s child).bind fun (pc,locals) => RecursiveFrames.atExit program pc locals) =
      LeafRootDiagnostics.finish program im s child := by
  unfold chooseRoot LeafRootDiagnostics.finish
  cases child with
  | error error => simp [Option.bind_assoc]
  | ok tree =>
    simp only [Bind.bind, Option.bind_assoc]
    congr 1
    funext _
    congr 1
    funext observed
    generalize Parser.branchTarget im.base.charset.norm.classes.sh.esc.cls.cursor.lexical.parser.base.parser.trailing
      (if observed.isSome then "1" else "0") = target
    rcases target with _| target
    · rfl
    rcases target with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|target) <;> try rfl
    · cases observed <;> simp [Option.bind_assoc]
    · simp only [Option.bind_assoc]
      congr 1
      funext outcome
      cases outcome with
      | ok done => cases done; simp [Option.bind_assoc]
      | error error => simp [Option.bind_assoc]

theorem chooseRoot_cases (im : ParserFrames.Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) (pc : Nat) (locals : List (Nat × Value))
    (chosen : chooseRoot im s child = some (pc,locals)) : pc ∈ [6,16,20,21] := by
  unfold chooseRoot at chosen
  cases child with
  | error error =>
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp chosen
    cases same
    simp
  | ok tree =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨seen,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail
    · obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp tail
      cases same
      simp
    · obtain ⟨a,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      cases a with
      | error error =>
        obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp tail
        cases same
        simp
      | ok done =>
        cases done
        obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp tail
        cases same
        simp
    · contradiction

theorem root_covered {pc : Nat} (listed : pc ∈ [6,16,20,21]) :
    (blockAt ParserReleases.canonical .inner pc).isSome = true := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl <;> decide

structure Outer (c : FrameMatch.Certificate files) (evidence : Certificate c inlineMir)
    (cfg : NativeConfig) (s : ClassRoute.Ready) (r : NestedFrames.Receipt) : Prop where
  reached : ∃ (child : Except FrontendError Parsed) (pc : Nat) (locals : List (Nat × Value))
      (root : ParserReleases.Returned),
    NestedOwnership.executed c cfg s = some (child,⟨r.frame.nested,r.events⟩) ∧
    chooseRoot (FrameMatch.image c) s child = some (pc,locals) ∧
    LeafPairedRelease.close evidence.parser.residual c.exits .inner pc locals = some root ∧
    ReachedPC c evidence .inner pc ∧ root.drops = r.frame.outer.drops ∧
    NestedOwnership.HintChange root.output r.frame.outer.output r.frame.hints

theorem outer (c : FrameMatch.Certificate files) (evidence : Certificate c inlineMir)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (r : NestedFrames.Receipt) (read : NestedMatch.entry c cfg text = some r) :
    Outer c evidence cfg (NestedOwnership.boot c text width) r := by
  have reached := NestedOwnership.reached c cfg text width r read
  dsimp only at reached
  obtain ⟨child,before,inner,output,_,drops,hint⟩ := reached
  rw [← chooseRoot_exact] at output
  obtain ⟨⟨pc,locals⟩,chosen,last⟩ := Option.bind_eq_some_iff.mp output
  change RecursiveFrames.atExit c.exits pc locals = some before at last
  have site := root_covered (chooseRoot_cases _ _ _ _ _ chosen)
  have registered : (blockAt c.exits .inner pc).isSome = true := by
    rw [(ParserReleases.decode_exact c.decoded).1]
    exact site
  unfold RecursiveFrames.atExit at last
  obtain ⟨root,interpreted,rootFields⟩ := Option.map_eq_some_iff.mp last
  cases rootFields
  rw [← LeafPairedRelease.close_exact evidence.parser.residual c.decoded] at interpreted
  exact ⟨⟨child,pc,locals,root,inner,chosen,interpreted,
    reachedPC c evidence .inner pc (.inl registered),drops,hint⟩⟩

structure Evidence (c : FrameMatch.Certificate files) (checked : Certificate c inlineMir)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (r : NestedFrames.Receipt) : Prop where
  ownership : NestedOwnership.Cleanup r
  nested : ∀ e ∈ r.frame.nested, ReachedPC c checked e.routine e.pc
  outer : Outer c checked cfg (NestedOwnership.boot c text width) r
  substitute : ∀ r pc locals flags,
    LeafPairedRelease.close checked.parser.residual c.exits r pc locals flags =
      ParserReleases.close c.exits ParserReleases.identityResidual r pc locals flags
  tryPaths : ∀ key ∈ LeafTryMoves.expected, ∃ pair ∈ checked.parser.pairs,
    pair.key = key ∧ pair.wired = true ∧
      ∀ (Value : Type) (value : Value), pair.step (.ok value) = some (pair.consumer.zero,.ok value)

theorem reached (c : FrameMatch.Certificate files) (checked : Certificate c inlineMir)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    ∃ r, NestedMatch.entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text ∧
      Evidence c checked cfg text width r := by
  obtain ⟨r,read,answer⟩ := NestedMatch.entered c cfg text width
  have clean := NestedOwnership.cleanup c cfg text width r read
  refine ⟨r,read,answer,⟨clean,?_,outer c checked cfg text width r read,
    LeafPairedRelease.close_exact checked.parser.residual c.decoded,?_⟩⟩
  · intro event mem
    obtain ⟨ops,foot,_,_⟩ := clean.aligned.exact.2 event mem
    have covered := footprint_covered _ _ ops foot
    rw [← (ParserReleases.decode_exact c.decoded).1] at covered
    exact reachedPC c checked event.routine event.pc covered
  · intro key member
    obtain ⟨pair,present,exactKey,wired⟩ := checked.parser.pair_at key member
    exact ⟨pair,present,exactKey,wired, fun _ value => pair.move_exact wired value⟩

theorem full_return (c : FrameMatch.Certificate files) (checked : Certificate c inlineMir)
    {rs : RustNfaArena.Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}
    (domain : Public.Domain rs time cfg pattern input) :
    NestedMatch.execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
      Public.Result files.nfa rs time cfg pattern input (NestedMatch.execute c rs time cfg pattern input) ∧
      ∃ (width : pattern.utf8ByteSize < 2^64) (r : NestedFrames.Receipt),
        NestedMatch.entry c cfg pattern = some r ∧ r.frame.outer.output = Parse.run cfg pattern ∧
          Evidence c checked cfg pattern width r := by
  have width : pattern.utf8ByteSize < 2^64 := by
    have bound := domain.parser.bytes
    unfold MatchRelB2MirSafety.sliceLimit at bound
    omega
  have result := NestedMatch.full_return c domain
  exact ⟨result.1,result.2,width,reached c checked cfg pattern width⟩

end RegexRel.SourceMatch.Trust.LeafReachedParser
