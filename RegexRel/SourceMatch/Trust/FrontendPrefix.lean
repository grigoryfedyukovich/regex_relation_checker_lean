module

public import RegexRel.SourceMatch.Trust.CompilerPrefix
public import RegexRel.SourceMatch.Trust.OperandRefusal
public import RegexRel.SourceMatch.Trust.ArenaReachability

/-! Compose the two original-text parser calls with the guarded Thompson
continuations. The caller keeps both parsed owners through construction
and keeps the first graph live while building the second. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FrontendPrefix

open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open MatchRelC2Compile.Trace (Fragment)
open NestedOperandStorage (Phase)
open OperandRefusal (Slot Ledger parserCallerOwners buildCallerOwners)
open CompilerRefusal (Policy Attempt Reason)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)

set_option maxHeartbeats 3000000

abbrev Certificate := OperandRefusal.Certificate
abbrev certify := OperandRefusal.certify

inductive Fault where
  | parser (fault : OperandRefusal.Fault)
  | builder (tree : Parsed) (policy : Policy)
      (fault : CompilerPrefix.Failure (ArenaPlan.reserve tree))

structure Stop where
  phase : Phase
  fault : Fault
  owners : Ledger

def Stop.schedule (s : Stop) : List Slot := s.owners.map Prod.fst

def Stop.parser (s : OperandRefusal.Termination) : Stop := ⟨s.phase,.parser s.fault,s.owners⟩

def prefixOwners (policy : Policy) (failure : CompilerPrefix.Failure rs) : Ledger :=
  match failure with
  | .invalidDomain => []
  | .refused a _ =>
    let prefixBytes := resident a.before.arena
    let pendingBytes := a.pending policy
    if 0 < pendingBytes then [(.argument,pendingBytes),(.arenaPrefix,prefixBytes)]
    else [(.arenaPrefix,prefixBytes)]

def compilerStop (phase : Phase) (a : Parsed) (p : Policy)
    (later : Ledger) (failure : CompilerPrefix.Failure (ArenaPlan.reserve a)) : Stop :=
  ⟨phase,.builder a p failure,prefixOwners p failure ++ later⟩

structure Pair where
  left : Parsed
  right : Parsed
  first : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve left)
  second : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve right)

def Pair.leftGraph (p : Pair) : Nfa := p.first.graph
def Pair.rightGraph (p : Pair) : Nfa := p.second.graph

def Pair.replay (p : Pair) : Option (Nfa × Nfa) := do
  let a ← ArenaPlan.materialize .left p.first
  let b ← ArenaPlan.materialize .right p.second
  pure (a,b)

theorem pair_replay (p : Pair) : p.replay = some (p.leftGraph,p.rightGraph) := by
  simp [Pair.replay,Pair.leftGraph,Pair.rightGraph,ArenaPlan.materialize_exact]

def Grammar (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) : Meter Parsed :=
  NestedParserStorage.measure c.caller.parser cfg text width

def parseOperand (room held : Nat) (phase : Phase) (left : Option Nat)
    (work : Meter Parsed) : Except Stop (Parsed × Nat) :=
  (OperandRefusal.parseOperand room held phase left work).mapError Stop.parser

def run (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) : Except Stop Pair := do
  let (a,lbytes) ← parseOperand room 0 .leftParse none (Grammar c cfg left lw)
  let (b,rbytes) ← parseOperand room lbytes .rightParse (some lbytes) (Grammar c cfg right rw)
  let trees := lbytes + rbytes
  let lp : Policy := ⟨rl,room,trees⟩
  let first ← (CompilerPrefix.run a lp).mapError
    (compilerStop .leftBuild a lp (buildCallerOwners lbytes rbytes none))
  let leftBytes := resident first.storage.arena
  let rp : Policy := ⟨rr,room,trees + leftBytes⟩
  let second ← (CompilerPrefix.run b rp).mapError
    (compilerStop .rightBuild b rp (buildCallerOwners lbytes rbytes (some leftBytes)))
  return ⟨a,b,first,second⟩

theorem release_iff (owners : Ledger) (drops : List Slot) :
    OperandRefusal.release owners drops = some [] ↔ drops = owners.map Prod.fst := by
  induction owners generalizing drops with
  | nil => cases drops <;> simp [OperandRefusal.release]
  | cons cell rest ih =>
    obtain ⟨slot,bytes⟩ := cell
    cases drops with
    | nil => simp [OperandRefusal.release]
    | cons head tail =>
      by_cases h : slot = head
      · subst head; simp [OperandRefusal.release,ih]
      · simp [OperandRefusal.release,h,Ne.symm h]

theorem cleanup (s : Stop) (drops : List Slot) :
    OperandRefusal.release s.owners drops = some [] ↔ drops = s.schedule := release_iff _ _

theorem omitted_drop (s : Stop) (drops : List Slot) (cut : drops.length < s.owners.length) :
    OperandRefusal.release s.owners drops ≠ some [] := by
  intro closed
  have eq := congrArg List.length ((cleanup s drops).mp closed)
  simp [Stop.schedule] at eq
  omega

theorem source_operand_ok (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) (phase : Phase) (left : Option Nat)
    {tree : Parsed} {bytes : Nat}
    (ok : parseOperand room held phase left (Grammar c cfg text width) = .ok (tree,bytes)) :
    SourceMatch.Parse.run cfg text = .ok tree := by
  apply OperandRefusal.parse_operand_success c cfg text width room held phase left (bytes := bytes)
  unfold parseOperand Grammar at ok
  cases h : OperandRefusal.parseOperand room held phase left
    (NestedParserStorage.measure c.caller.parser cfg text width) with
  | ok v => simpa [h,Except.mapError] using ok
  | error fault => simp [h,Except.mapError] at ok

private theorem source_parse_fault (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) {e : ParserSites.Fault}
    (fault : (Grammar c cfg text width).output = .error e) :
    SourceMatch.Parse.run cfg text = .error (SourceMatch.Parse.diagnostic e) := by
  have exactResult := OperandRefusal.parser_error_exact c cfg text width fault
  rw [CharsetMatch.parse_exact _ cfg text width] at exactResult
  exact Option.some.inj exactResult

theorem left_error_first (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) (e : ParserSites.Fault)
    (fit : NestedParserStorage.denial room (((Grammar c cfg left lw).hold 0).cuts) = none)
    (bad : (Grammar c cfg left lw).output = .error e) :
    let error := SourceMatch.Parse.diagnostic e
    SourceRelation.parsePair cfg left right = .error (SourceRelation.frontendFailure .left error) ∧
      run c cfg left right lw rw rl rr room = .error ⟨.leftParse,.parser (.source error),[]⟩ := by
  constructor
  · exact SourceRelation.left_failure_precedes cfg left right _ (source_parse_fault c cfg left lw bad)
  · simp [run,parseOperand,OperandRefusal.parseOperand,fit,bad,Stop.parser,
      parserCallerOwners,Except.mapError,Bind.bind,Except.bind]

theorem right_error_second (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room lbytes : Nat) (a : Parsed) (e : ParserSites.Fault)
    (first : parseOperand room 0 .leftParse none (Grammar c cfg left lw) = .ok (a,lbytes))
    (fit : NestedParserStorage.denial room (((Grammar c cfg right rw).hold lbytes).cuts) = none)
    (bad : (Grammar c cfg right rw).output = .error e) :
    let error := SourceMatch.Parse.diagnostic e
    SourceRelation.parsePair cfg left right = .error (SourceRelation.frontendFailure .right error) ∧
      run c cfg left right lw rw rl rr room =
        .error ⟨.rightParse,.parser (.source error),[(.leftTree,lbytes)]⟩ := by
  constructor
  · exact SourceRelation.right_failure_follows cfg left right a _
      (source_operand_ok c cfg left lw _ _ _ _ first) (source_parse_fault c cfg right rw bad)
  · simp only [run,first,Bind.bind,Except.bind]
    simp [parseOperand,OperandRefusal.parseOperand,fit,bad,Stop.parser,
      parserCallerOwners,Except.mapError]

def compiler (c : Certificate files) : Compiler.Program :=
  ParserClassTimeline.compiler c.caller.parser

theorem compiler_checked (c : Certificate files) :
    Compiler.decode (PublicMatchExecution.ImageText c.caller.parser.base.base.base.charset) =
      some (compiler c) :=
  c.caller.parser.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded

/-- The two finished fragments own their arenas at the worker call.
The graph and its closed state indices come from the identical trace used
to supply the byte-admission checks. -/
structure PairEvidence (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (p : Pair) : Prop where
  original : SourceRelation.parsePair cfg left right = .ok (p.left,p.right)
  checkedLeft : Compiler.fromExpr (compiler c) (ArenaPlan.reserve p.left) p.left.expr = some p.leftGraph
  checkedRight : Compiler.fromExpr (compiler c) (ArenaPlan.reserve p.right) p.right.expr = some p.rightGraph
  leftClosed : RustNfaArena.NfaWF (ArenaPlan.reserve p.left) p.leftGraph
  rightClosed : RustNfaArena.NfaWF (ArenaPlan.reserve p.right) p.rightGraph
  replay : p.replay = some (p.leftGraph,p.rightGraph)

private theorem successful_call {call : Except ε α} {changeError : ε → δ} {value : α}
    (done : call.mapError changeError = .ok value) : call = .ok value := by
  cases call
  · cases done
  · simpa only [Except.mapError,Except.ok.injEq] using done

theorem run_checked (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) {p : Pair}
    (done : run c cfg left right lw rw rl rr room = .ok p) : PairEvidence c cfg left right p := by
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
      · rename_i first resultLeft
        split at done
        · cases done
        · rename_i second resultRight
          change Except.ok (Pair.mk a b first second) = Except.ok p at done
          cases done
          have builtLeft : CompilerPrefix.run a ⟨rl,room,leftBytes+rightBytes⟩ = .ok first :=
            successful_call resultLeft
          have builtRight : CompilerPrefix.run b
              ⟨rr,room,leftBytes+rightBytes+resident first.storage.arena⟩ = .ok second :=
            successful_call resultRight
          have checked := compiler_checked c
          exact ⟨(SourceRelation.parse_pair_ok cfg left right a b).mpr
            ⟨source_operand_ok c cfg left lw _ _ _ _ parsedLeft,
             source_operand_ok c cfg right rw _ _ _ _ parsedRight⟩,
            CompilerPrefix.graph_exact checked builtLeft,CompilerPrefix.graph_exact checked builtRight,
            CompilerPrefix.graph_closed checked builtLeft,CompilerPrefix.graph_closed checked builtRight,
            pair_replay _⟩

theorem right_build_stop (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room lbytes rbytes : Nat) (a b : Parsed)
    (first : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a))
    (parseLeft : parseOperand room 0 .leftParse none (Grammar c cfg left lw) = .ok (a,lbytes))
    (parseRight : parseOperand room lbytes .rightParse (some lbytes)
      (Grammar c cfg right rw) = .ok (b,rbytes))
    (built : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .ok first)
    (fault : CompilerPrefix.Failure (ArenaPlan.reserve b))
    (refused : CompilerPrefix.run b ⟨rr,room,lbytes+rbytes+resident first.storage.arena⟩ = .error fault) :
    let p : Policy := ⟨rr,room,lbytes+rbytes+resident first.storage.arena⟩
    SourceRelation.parsePair cfg left right = .ok (a,b) ∧
      run c cfg left right lw rw rl rr room =
        .error ⟨.rightBuild,.builder b p fault,
          prefixOwners p fault ++ [(.leftGraph,resident first.storage.arena),
            (.rightTree,rbytes),(.leftTree,lbytes)]⟩ := by
  constructor
  · exact (SourceRelation.parse_pair_ok cfg left right a b).mpr
      ⟨source_operand_ok c cfg left lw _ _ _ _ parseLeft,
       source_operand_ok c cfg right rw _ _ _ _ parseRight⟩
  · simp only [run,Bind.bind,Except.bind,parseLeft,parseRight,built,Except.mapError,refused,
      compilerStop,buildCallerOwners]

def PairEvidence.leftSide {c : Certificate files} {cfg : NativeConfig} {left right : String}
    {p : Pair} (e : PairEvidence c cfg left right p) : RustSearchMachine.Side p.leftGraph :=
  ⟨ArenaPlan.reserve p.left,(ArenaPlan.reserve p.left).stateSlots,e.leftClosed,e.leftClosed.stateSlots⟩

def PairEvidence.rightSide {c : Certificate files} {cfg : NativeConfig} {left right : String}
    {p : Pair} (e : PairEvidence c cfg left right p) : RustSearchMachine.Side p.rightGraph :=
  ⟨ArenaPlan.reserve p.right,(ArenaPlan.reserve p.right).stateSlots,e.rightClosed,e.rightClosed.stateSlots⟩

def PairEvidence.prepared {c : Certificate files} {cfg : NativeConfig} {left right : String}
    {p : Pair} (e : PairEvidence c cfg left right p) (kind : RustSearchMachine.ProductQuery) :
    RegexAbsenceCertificate.Prepared :=
  ⟨.product kind p.leftGraph p.rightGraph,(e.leftSide,e.rightSide)⟩

private theorem source_compiled {mir : String} {program : Compiler.Program} {r : Resources}
    {t : Parsed} {g : Nfa} (decoded : Compiler.decode mir = some program)
    (built : Compiler.fromExpr program r t.expr = some g) (valid : RustNfaArena.NfaWF r g) :
    SourceRelation.compileSource r t = some ⟨g,⟨r,r.stateSlots,valid,valid.stateSlots⟩⟩ := by
  have checked := (RustNfaArena.checkNfa_iff r g).mpr valid
  rw [SourceRelation.compileSource,Build.run,Build.fromExpr_eq,← Compiler.from_expr_exact decoded,built]
  simp [checked]

theorem PairEvidence.prepared_exact {c : Certificate files} {cfg : NativeConfig} {left right : String}
    {p : Pair} (e : PairEvidence c cfg left right p) (kind : RustSearchMachine.ProductQuery) :
    SourceRelation.buildPair kind (ArenaPlan.reserve p.left) (ArenaPlan.reserve p.right) (p.left,p.right) =
      some (e.prepared kind) := by
  have leftBuilt := source_compiled (compiler_checked c) e.checkedLeft e.leftClosed
  have rightBuilt := source_compiled (compiler_checked c) e.checkedRight e.rightClosed
  simp [SourceRelation.buildPair,leftBuilt,rightBuilt,PairEvidence.prepared,
    PairEvidence.leftSide,PairEvidence.rightSide]

private theorem original_graph_language {mir : String} {program : Compiler.Program} {r : Resources}
    {t : Parsed} {g : Nfa} {cfg : NativeConfig} {text : String}
    (decoded : Compiler.decode mir = some program)
    (built : Compiler.fromExpr program r t.expr = some g) (valid : RustNfaArena.NfaWF r g)
    (parsed : SourceMatch.Parse.run cfg text = .ok t) :
    (RustSearchMachine.eNfa g ⟨r,r.stateSlots,valid,valid.stateSlots⟩).accepts =
      RegexSourceLanguage.PatternLanguage cfg.policy text.toList := by
  rw [Compiler.from_expr_exact decoded] at built
  change RustPublicAutomata.language (MatchArena.coherent built).sides = _
  exact (MatchArena.coherent built).sameLanguage.trans
    (MatchRelG3RawNfa.native_parse_sound cfg text t ((SourceMatch.Parse.run_ok _ _ _).mp parsed)).2

theorem PairEvidence.languages {c : Certificate files} {cfg : NativeConfig} {left right : String}
    {p : Pair} (e : PairEvidence c cfg left right p) :
    (RustSearchMachine.eNfa p.leftGraph e.leftSide).accepts =
      RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
    (RustSearchMachine.eNfa p.rightGraph e.rightSide).accepts =
      RegexSourceLanguage.PatternLanguage cfg.policy right.toList := by
  obtain ⟨a,b⟩ := (SourceRelation.parse_pair_ok cfg left right p.left p.right).mp e.original
  exact ⟨original_graph_language (compiler_checked c) e.checkedLeft e.leftClosed a,
    original_graph_language (compiler_checked c) e.checkedRight e.rightClosed b⟩

end RegexRel.SourceMatch.Trust.FrontendPrefix
