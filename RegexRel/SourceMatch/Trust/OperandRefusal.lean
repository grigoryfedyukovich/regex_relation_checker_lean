module

public import RegexRel.SourceMatch.Trust.CompilerRefusal
public import RegexRel.SourceMatch.Trust.NestedOperandStorage

/-! The binary front end shares one payload limit across the reached phases.
Normal parser errors are tied to the two decoded caller branches. A compiler
budget refusal stops the preflight with the live prefix of the current arena,
before publication of a graph or entry to any later phase. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OperandRefusal

open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open MatchRelA4Unsupported (FrontendError)
open NestedOperandStorage (Phase binaryBody)
open CompilerRefusal (Attempt Policy Reason)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)

set_option maxHeartbeats 2000000

/-- The selected binary caller's two discriminant edges and failure
continuations, including the sided unsupported-return path. -/
def errorSites : List (Nat × String) :=
  [(74085,r###"        switchInt(move _21) -> [0: bb14, 1: bb13, otherwise: bb12];"###),
   (74092,r###"    bb13: {"###),
   (74099,r###"    bb14: {"###),
   (74106,r###"        switchInt(move _25) -> [0: bb17, otherwise: bb16];"###),
   (74111,r###"        _29 = const "left";"###),
   (74118,r###"        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];"###),
   (74122,r###"        _28 = unsupported_report(copy _1, move _29, copy _23, copy _4, move _30, copy _5) -> [return: bb19, unwind unreachable];"###),
   (74127,r###"        goto -> bb61;"###),
   (74132,r###"        goto -> bb61;"###),
   (74136,r###"        _36 = discriminant(_35);"###),
   (74137,r###"        switchInt(move _36) -> [0: bb23, 1: bb22, otherwise: bb12];"###),
   (74147,r###"    bb23: {"###),
   (74155,r###"        switchInt(move _40) -> [0: bb26, otherwise: bb25];"###),
   (74160,r###"        _44 = const "right";"###),
   (74167,r###"        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];"###),
   (74171,r###"        _43 = unsupported_report(copy _1, move _44, copy _38, copy _4, move _45, copy _5) -> [return: bb28, unwind unreachable];"###),
   (74176,r###"        goto -> bb60;"###),
   (74181,r###"        goto -> bb60;"###),
   (74349,r###"    bb60: {"###),
   (74350,r###"        drop(_19) -> [return: bb61, unwind unreachable];"###),
   (74353,r###"    bb61: {"###),
   (74354,r###"        return;"###)]

def decodeErrors (mir : String) : Bool :=
  let rows := Artifact.rows mir
  let indexed := rows.toArray
  binaryBody.check rows && errorSites.all fun (line,text) => indexed[line-1]? == some text

theorem decoded_error_site {mir : String} (checked : decodeErrors mir = true)
    (line : Nat) (text : String) (site : (line,text) ∈ errorSites) :
    (Artifact.rows mir).toArray[line-1]? = some text := by
  simp only [decodeErrors, Bool.and_eq_true] at checked
  exact eq_of_beq (List.all_eq_true.mp checked.2 (line,text) site)

structure Certificate (files : PublicPin.Files) where
  caller : NestedOperandStorage.Certificate files
  errors : decodeErrors (PublicMatchExecution.ImageText caller.parser.base.base.base.charset) = true

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let caller ← NestedOperandStorage.certify files
  if h : decodeErrors (PublicMatchExecution.ImageText caller.parser.base.base.base.charset) = true
  then some ⟨caller,h⟩ else none

structure Built (tree : Parsed) where
  fragment : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)
  traced : ArenaPlan.collect (ArenaPlan.reserve tree) tree = some fragment

def Built.bytes (b : Built tree) : Nat := resident b.fragment.graph.states

inductive BuildStop (tree : Parsed) (p : Policy) where
  | noTape
  | denied (b : Built tree) (a : Attempt (ArenaPlan.reserve tree))
      (first : CompilerRefusal.first p b.fragment.storage = some a)

def build (tree : Parsed) (p : Policy) : Except (BuildStop tree p) (Built tree) :=
  match h : ArenaPlan.collect (ArenaPlan.reserve tree) tree with
  | none => .error .noTape
  | some f =>
    let b : Built tree := ⟨f,h⟩
    match first : CompilerRefusal.first p f.storage with
    | none => .ok b
    | some a => .error (.denied b a first)

theorem build_checked (b : Built tree) {mir : String} {program : Compiler.Program}
    (decoded : Compiler.decode mir = some program) :
    Compiler.fromExpr program (ArenaPlan.reserve tree) tree.expr = some b.fragment.graph := by
  rw [← CompilerRefusal.collect_exact tree decoded,b.traced]
  rfl

theorem build_admitted {tree : Parsed} {p : Policy} {b : Built tree}
    (done : build tree p = .ok b) :
    ∀ a ∈ CompilerRefusal.attempts b.fragment.storage, a.blocked p = none := by
  unfold build at done
  split at done
  · cases done
  · split at done
    · rename_i selected
      cases done
      exact CompilerRefusal.first_admitted.mp selected
    · cases done

/-- A logical allocation denial is exposed as a first refused operation,
rather than the missing tape used for unsupported plan domains. -/
theorem computed_tape {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : Parse.run cfg pattern = .ok tree)
    (width : (ArenaPlan.reserve tree).stateSlots ≤ (ArenaPlan.reserve tree).wordMax)
    (p : Policy) : build tree p ≠ .error .noTape := by
  obtain ⟨f,traced⟩ := CompilerRefusal.collect_computed parsed width
  unfold build
  split
  · rename_i noneTape
    rw [traced] at noneTape
    cases noneTape
  · split <;> intro done <;> cases done

inductive Slot where
  | argument | arenaPrefix | leftGraph | leftTree | rightTree
  deriving DecidableEq, Repr

abbrev Ledger := List (Slot × Nat)

/-- A release consumes the owning slot at the head of the ledger. A reordered release fails. Ending a schedule early leaves the remaining owners live. -/
def release : Ledger → List Slot → Option Ledger
  | ledger, [] => some ledger
  | [], _ :: _ => none
  | (slot,_) :: rest, owner :: owners =>
    if slot = owner then release rest owners else none

def parserCallerOwners (left : Option Nat) : Ledger :=
  match left with
  | none => []
  | some bytes => [(.leftTree,bytes)]

def buildCallerOwners (leftTree rightTree : Nat) (leftGraph : Option Nat) : Ledger :=
  let trees := [(.rightTree,rightTree),(.leftTree,leftTree)]
  match leftGraph with
  | none => trees
  | some bytes => (.leftGraph,bytes) :: trees

def partialOwners {p : Policy} {tree : Parsed} (stop : BuildStop tree p) : Ledger :=
  match stop with
  | .noTape => []
  | .denied _ a _ =>
    let pending := a.pending p
    if 0 < pending then [(.argument,pending),(.arenaPrefix,resident a.before.arena)]
    else [(.arenaPrefix,resident a.before.arena)]

theorem release_receipt (owners : Ledger) :
    release owners (owners.map Prod.fst) = some [] := by
  induction owners with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨slot,bytes⟩ := cell
    simpa [release] using ih

theorem wrong_right_build_release (label prefixBytes graph left right : Nat) :
    release
      ([(.argument,label),(.arenaPrefix,prefixBytes)] ++ buildCallerOwners left right (some graph))
      [.argument,.arenaPrefix,.rightTree,.leftGraph,.leftTree] = none := by rfl

inductive Fault where
  | parseRoom (bytes : Nat)
  | source (fault : FrontendError)
  | build (tree : Parsed) (p : Policy) (stop : BuildStop tree p)

structure Termination where
  phase : Phase
  fault : Fault
  owners : Ledger

def Termination.schedule (stop : Termination) : List Slot := stop.owners.map Prod.fst

theorem cleanup_complete (stop : Termination) :
    release stop.owners stop.schedule = some [] := release_receipt _

def parseOperand (room held : Nat) (phase : Phase) (left : Option Nat) (m : Meter Parsed) :
    Except Termination (Parsed × Nat) :=
  match NestedParserStorage.denial room ((m.hold held).cuts) with
  | some denied => .error ⟨phase,.parseRoom denied,parserCallerOwners left⟩
  | none => m.output.mapError fun f => ⟨phase,.source (Parse.diagnostic f),parserCallerOwners left⟩

structure Pair where
  left : Parsed
  right : Parsed
  first : Built left
  second : Built right

def run (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) : Except Termination Pair := do
  let leftWork := NestedParserStorage.measure c.caller.parser cfg left lw
  let (a,lbytes) ← parseOperand room 0 .leftParse none leftWork
  let rightWork := NestedParserStorage.measure c.caller.parser cfg right rw
  let (b,rbytes) ← parseOperand room lbytes .rightParse (some lbytes) rightWork
  let trees := lbytes + rbytes
  let lp : Policy := ⟨rl,room,trees⟩
  let first ← (build a lp).mapError fun e =>
    ⟨.leftBuild,.build a lp e,partialOwners e ++ buildCallerOwners lbytes rbytes none⟩
  let rp : Policy := ⟨rr,room,trees + first.bytes⟩
  let second ← (build b rp).mapError fun e =>
    ⟨.rightBuild,.build b rp e,partialOwners e ++ buildCallerOwners lbytes rbytes (some first.bytes)⟩
  return ⟨a,b,first,second⟩

theorem parser_error_exact (c : Certificate files) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) {e : ParserSites.Fault}
    (fault : (NestedParserStorage.measure c.caller.parser cfg pattern width).output = .error e) :
    CharsetMatch.parse (ParserClassAllocation.classImage c.caller.parser.base).base.base cfg pattern =
      some (.error (Parse.diagnostic e)) := by
  rw [NestedParserStorage.measure_checked c.caller.parser cfg pattern width]
  simp [Meter.result,fault,Except.map,Except.mapError]

theorem left_error_first (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) (e : ParserSites.Fault)
    (fit : NestedParserStorage.denial room
      (((NestedParserStorage.measure c.caller.parser cfg left lw).hold 0).cuts) = none)
    (bad : (NestedParserStorage.measure c.caller.parser cfg left lw).output = .error e) :
    run c cfg left right lw rw rl rr room = .error ⟨.leftParse,.source (Parse.diagnostic e),[]⟩ := by
  simp [run,parseOperand,fit,bad,parserCallerOwners,Except.mapError, Bind.bind, Except.bind]

theorem right_error_releases_left (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room lbytes : Nat) (a : Parsed) (e : ParserSites.Fault)
    (parsed : parseOperand room 0 .leftParse none
      (NestedParserStorage.measure c.caller.parser cfg left lw) = .ok (a,lbytes))
    (fit : NestedParserStorage.denial room
      (((NestedParserStorage.measure c.caller.parser cfg right rw).hold lbytes).cuts) = none)
    (bad : (NestedParserStorage.measure c.caller.parser cfg right rw).output = .error e) :
    run c cfg left right lw rw rl rr room =
      .error ⟨.rightParse,.source (Parse.diagnostic e),[(.leftTree,lbytes)]⟩ := by
  simp only [run,parsed,Bind.bind,Except.bind]
  simp [parseOperand,fit,bad,parserCallerOwners,Except.mapError]

theorem right_build_refusal (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room lbytes rbytes : Nat) (a b : Parsed) (first : Built a)
    (parseLeft : parseOperand room 0 .leftParse none
      (NestedParserStorage.measure c.caller.parser cfg left lw) = .ok (a,lbytes))
    (parseRight : parseOperand room lbytes .rightParse (some lbytes)
      (NestedParserStorage.measure c.caller.parser cfg right rw) = .ok (b,rbytes))
    (built : build a ⟨rl,room,lbytes+rbytes⟩ = .ok first)
    (stop : BuildStop b ⟨rr,room,lbytes+rbytes+first.bytes⟩)
    (refused : build b ⟨rr,room,lbytes+rbytes+first.bytes⟩ = .error stop) :
    run c cfg left right lw rw rl rr room =
      .error ⟨.rightBuild,.build b ⟨rr,room,lbytes+rbytes+first.bytes⟩ stop,
        partialOwners stop ++ [(.leftGraph,first.bytes),(.rightTree,rbytes),(.leftTree,lbytes)]⟩ := by
  simp only [run,Bind.bind,Except.bind,parseLeft,parseRight,built,Except.mapError,refused,buildCallerOwners]

theorem parse_operand_success (c : Certificate files) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (room held : Nat) (phase : Phase) (left : Option Nat)
    {tree : Parsed} {bytes : Nat}
    (passed : parseOperand room held phase left
      (NestedParserStorage.measure c.caller.parser cfg pattern width) = .ok (tree,bytes)) :
    Parse.run cfg pattern = .ok tree := by
  let work := NestedParserStorage.measure c.caller.parser cfg pattern width
  have out : work.result = .ok tree := by
    change parseOperand room held phase left work = _ at passed
    unfold parseOperand at passed
    split at passed
    · cases passed
    · cases h : work.output with
      | error => simp [h,Except.mapError] at passed
      | ok pair =>
        simp only [h,Except.mapError,Except.ok.injEq] at passed
        simp [Meter.result,h,Except.map,passed]
  simp only [work,NestedParserStorage.measure_result] at out
  rw [Parse.run,Parse.execute_exact,out]
  rfl

theorem run_original_texts (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) {p : Pair}
    (done : run c cfg left right lw rw rl rr room = .ok p) :
    Parse.run cfg left = .ok p.left ∧ Parse.run cfg right = .ok p.right := by
  simp only [run,Bind.bind,Except.bind,Except.mapError] at done
  split at done
  · cases done
  · rename_i firstInput parsedLeft
    obtain ⟨a,leftBytes⟩ := firstInput
    split at done
    · cases done
    · rename_i secondInput parsedRight
      obtain ⟨b,rightBytes⟩ := secondInput
      split at done
      · cases done
      · rename_i result succeeds
        split at done
        · cases done
        · rename_i last finished
          change Except.ok (Pair.mk a b result last) = Except.ok p at done
          cases done
          exact ⟨parse_operand_success c cfg left lw _ _ _ _ parsedLeft,
            parse_operand_success c cfg right rw _ _ _ _ parsedRight⟩

theorem both_graphs_checked (c : Certificate files) (p : Pair) :
    let program := ParserClassTimeline.compiler c.caller.parser
    Compiler.fromExpr program (ArenaPlan.reserve p.left) p.left.expr = some p.first.fragment.graph ∧
    Compiler.fromExpr program (ArenaPlan.reserve p.right) p.right.expr = some p.second.fragment.graph := by
  have checked := c.caller.parser.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  exact ⟨build_checked p.first checked,build_checked p.second checked⟩

/-- One successful execution identifies the original inputs and both chosen
graphs, with the compiler reserve computed from each returned tree. -/
theorem run_checked (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) {p : Pair}
    (done : run c cfg left right lw rw rl rr room = .ok p) :
    let parser := (ParserClassAllocation.classImage c.caller.parser.base).base.base
    let program := ParserClassTimeline.compiler c.caller.parser
    (CharsetMatch.parse parser cfg left = some (.ok p.left) ∧
      CharsetMatch.parse parser cfg right = some (.ok p.right)) ∧
      Compiler.fromExpr program (ArenaPlan.reserve p.left) p.left.expr = some p.first.fragment.graph ∧
      Compiler.fromExpr program (ArenaPlan.reserve p.right) p.right.expr = some p.second.fragment.graph := by
  obtain ⟨parsedLeft,parsedRight⟩ := run_original_texts c cfg left right lw rw rl rr room done
  dsimp only
  exact ⟨⟨(CharsetMatch.parse_exact _ cfg left lw).trans (congrArg some parsedLeft),
    (CharsetMatch.parse_exact _ cfg right rw).trans (congrArg some parsedRight)⟩,both_graphs_checked c p⟩

end RegexRel.SourceMatch.Trust.OperandRefusal
