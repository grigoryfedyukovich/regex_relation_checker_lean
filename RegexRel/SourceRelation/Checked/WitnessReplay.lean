module

public import RegexRel.RustCostedResources
public import RegexRel.RelationModel.Witness
public import RegexRel.SourceRelation.PinnedValidation
public import RegexRel.SourceRelation.Checked.Workers
public import RegexRel.SourceMatch.Trust.Refinement
public import RegexRel.SourceMatch.Trust.Closure
public import RegexRel.MatchRelG3DiagnosticRefine

/-! Forward witness replay on the original ordered graphs. Both validator
bodies are retained to check declarations, borrow origins, call wiring,
drop sites and report writes. The interpreter decodes both witness tests,
the graph operands, classifier argument order, branches after replay and
the tag replacement continuations. Nfa::matches, its three methods and
the epsilon closure use the same admitted image. A rejected witness has
an internal-error trace. Failure to read a required callee is separate.
Timing writes record the call sites only. Formatting, vector and String
operations, clock reads, storage and successful cleanup use contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.WitnessReplay

open SourceMatch
open SourceMatch.Artifact (rows)
open RustNfaArena (Nfa)
open RustNfaBackend (BackendReport)
open RustSearchMachine (Query ProductQuery Profile Side)
open RustSearchFound (RelationTag)
open RegexAbsenceCertificate (Prepared)
open Product (Switch Operand)

def binaryBody : Inventory.Body :=
  ⟨"validate_binary_witness",
   "fn validate_binary_witness(_1: &mut report::Report, _2: Query, _3: &Nfa, _4: &Nfa) -> Result<(), AnalyzeError> {", 16474, r####"fn validate_binary_witness(_1: &mut report::Report, _2: Query, _3: &Nfa, _4: &Nfa) -> Result<(), AnalyzeError> {
    debug report => _1;
    debug query => _2;
    debug left => _3;
    debug right => _4;
    let mut _0: std::result::Result<(), analysis::AnalyzeError>;
    let _5: &mut report::Witness;
    let mut _6: std::option::Option<&mut report::Witness>;
    let mut _7: &mut std::option::Option<report::Witness>;
    let mut _8: isize;
    let _11: &str;
    let _12: &std::string::String;
    let _14: &str;
    let _15: &std::string::String;
    let mut _17: analysis::AnalyzeError;
    let mut _18: std::string::String;
    let mut _19: std::string::String;
    let mut _20: std::fmt::Arguments<'_>;
    let mut _22: &std::string::String;
    let mut _23: &bool;
    let mut _24: &bool;
    let mut _26: core::fmt::rt::Argument<'_>;
    let mut _27: core::fmt::rt::Argument<'_>;
    let mut _28: core::fmt::rt::Argument<'_>;
    let mut _29: &[u8; 41];
    let _30: &[core::fmt::rt::Argument<'_>; 3];
    let mut _32: isize;
    let mut _33: std::string::String;
    let mut _34: u128;
    let mut _35: &std::time::Duration;
    let _36: std::time::Duration;
    let mut _37: &std::time::Instant;
    let _38: ();
    let mut _39: &mut report::Timings;
    let mut _40: &std::string::String;
    let mut _41: &bool;
    let mut _42: &bool;
    scope 1 {
        debug witness => _5;
        let _9: std::time::Instant;
        scope 2 {
            debug started => _9;
            let _10: bool;
            scope 3 {
                debug left_matches => _10;
                let _13: bool;
                scope 4 {
                    debug right_matches => _13;
                    let _16: std::option::Option<&str>;
                    scope 5 {
                        debug relation => _16;
                        let _21: (&std::string::String, &bool, &bool);
                        let _31: &str;
                        scope 6 {
                            debug args => _21;
                            let _25: [core::fmt::rt::Argument<'_>; 3];
                            scope 7 {
                                debug args => _25;
                            }
                        }
                        scope 8 {
                            debug relation => _31;
                        }
                    }
                }
            }
        }
    }

    bb0: {
        _7 = &mut ((*_1).5: std::option::Option<report::Witness>);
        _6 = std::option::Option::<Witness>::as_mut(move _7) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _8 = discriminant(_6);
        switchInt(move _8) -> [1: bb2, 0: bb3, otherwise: bb24];
    }

    bb2: {
        _5 = move ((_6 as Some).0: &mut report::Witness);
        _9 = Instant::now() -> [return: bb4, unwind unreachable];
    }

    bb3: {
        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb23;
    }

    bb4: {
        _12 = &((*_5).0: std::string::String);
        _11 = <std::string::String as Deref>::deref(copy _12) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _10 = Nfa::matches(copy _3, copy _11) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _15 = &((*_5).0: std::string::String);
        _14 = <std::string::String as Deref>::deref(copy _15) -> [return: bb7, unwind unreachable];
    }

    bb7: {
        _13 = Nfa::matches(copy _4, copy _14) -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _16 = analysis::classify_relation(copy _2, copy _10, copy _13) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _32 = discriminant(_16);
        switchInt(move _32) -> [1: bb17, 0: bb10, otherwise: bb24];
    }

    bb10: {
        _22 = &((*_5).0: std::string::String);
        _23 = &_10;
        _24 = &_13;
        _21 = (move _22, move _23, move _24);
        _40 = no_retag copy (_21.0: &std::string::String);
        _26 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _40) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _41 = no_retag copy (_21.1: &bool);
        _27 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _41) -> [return: bb12, unwind unreachable];
    }

    bb12: {
        _42 = no_retag copy (_21.2: &bool);
        _28 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _42) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _25 = [move _26, move _27, move _28];
        _29 = const b"\x08witness \xc0\x12 replayed as left=\xc0\x08, right=\xc0\x00";
        _30 = &_25;
        _20 = Arguments::<'_>::new::<41, 3>(move _29, copy _30) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _19 = format(move _20) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _18 = must_use::<std::string::String>(move _19) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _17 = AnalyzeError::Internal(move _18);
        _0 = Result::<(), AnalyzeError>::Err(move _17);
        goto -> bb23;
    }

    bb17: {
        _31 = copy ((_16 as Some).0: &str);
        _33 = <str as ToOwned>::to_owned(copy _31) -> [return: bb18, unwind unreachable];
    }

    bb18: {
        drop(((*_5).1: std::string::String)) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        ((*_5).1: std::string::String) = move _33;
        _37 = &_9;
        _36 = Instant::elapsed(move _37) -> [return: bb20, unwind unreachable];
    }

    bb20: {
        _35 = &_36;
        _34 = Duration::as_millis(move _35) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        ((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _34;
        _39 = &mut (((*_1).7: report::Statistics).7: report::Timings);
        _38 = Timings::refresh_total(move _39) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb23;
    }

    bb23: {
        return;
    }

    bb24: {
        unreachable;
    }
}
"####⟩

def unaryBody : Inventory.Body :=
  ⟨"validate_empty_witness",
   "fn validate_empty_witness(_1: &mut report::Report, _2: &Nfa) -> Result<(), AnalyzeError> {", 16676, r####"fn validate_empty_witness(_1: &mut report::Report, _2: &Nfa) -> Result<(), AnalyzeError> {
    debug report => _1;
    debug nfa => _2;
    let mut _0: std::result::Result<(), analysis::AnalyzeError>;
    let _3: &mut report::Witness;
    let mut _4: std::option::Option<&mut report::Witness>;
    let mut _5: &mut std::option::Option<report::Witness>;
    let mut _6: isize;
    let mut _8: bool;
    let _9: &str;
    let _10: &std::string::String;
    let mut _11: analysis::AnalyzeError;
    let mut _12: std::string::String;
    let mut _13: std::string::String;
    let mut _14: std::fmt::Arguments<'_>;
    let mut _16: &std::string::String;
    let mut _18: core::fmt::rt::Argument<'_>;
    let mut _19: &[u8; 43];
    let _20: &[core::fmt::rt::Argument<'_>; 1];
    let mut _21: std::string::String;
    let mut _22: &str;
    let mut _23: u128;
    let mut _24: &std::time::Duration;
    let _25: std::time::Duration;
    let mut _26: &std::time::Instant;
    let _27: ();
    let mut _28: &mut report::Timings;
    let mut _29: &std::string::String;
    scope 1 {
        debug witness => _3;
        let _7: std::time::Instant;
        scope 2 {
            debug started => _7;
            let _15: (&std::string::String,);
            scope 3 {
                debug args => _15;
                let _17: [core::fmt::rt::Argument<'_>; 1];
                scope 4 {
                    debug args => _17;
                }
            }
        }
    }

    bb0: {
        _5 = &mut ((*_1).5: std::option::Option<report::Witness>);
        _4 = std::option::Option::<Witness>::as_mut(move _5) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _6 = discriminant(_4);
        switchInt(move _6) -> [1: bb2, 0: bb3, otherwise: bb19];
    }

    bb2: {
        _3 = move ((_4 as Some).0: &mut report::Witness);
        _7 = Instant::now() -> [return: bb4, unwind unreachable];
    }

    bb3: {
        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb18;
    }

    bb4: {
        _10 = &((*_3).0: std::string::String);
        _9 = <std::string::String as Deref>::deref(copy _10) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _8 = Nfa::matches(copy _2, copy _9) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        switchInt(move _8) -> [0: bb8, otherwise: bb7];
    }

    bb7: {
        _22 = const report::relation::IN_LANGUAGE;
        _21 = <str as ToOwned>::to_owned(move _22) -> [return: bb13, unwind unreachable];
    }

    bb8: {
        _16 = &((*_3).0: std::string::String);
        _15 = (move _16,);
        _29 = no_retag copy (_15.0: &std::string::String);
        _18 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _29) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _17 = [move _18];
        _19 = const b"\x08witness \xc0\x1f did not replay in the language\x00";
        _20 = &_17;
        _14 = Arguments::<'_>::new::<43, 1>(move _19, copy _20) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _13 = format(move _14) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _12 = must_use::<std::string::String>(move _13) -> [return: bb12, unwind unreachable];
    }

    bb12: {
        _11 = AnalyzeError::Internal(move _12);
        _0 = Result::<(), AnalyzeError>::Err(move _11);
        goto -> bb18;
    }

    bb13: {
        drop(((*_3).1: std::string::String)) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        ((*_3).1: std::string::String) = move _21;
        _26 = &_7;
        _25 = Instant::elapsed(move _26) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _24 = &_25;
        _23 = Duration::as_millis(move _24) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        ((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _23;
        _28 = &mut (((*_1).7: report::Statistics).7: report::Timings);
        _27 = Timings::refresh_total(move _28) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb18;
    }

    bb18: {
        return;
    }

    bb19: {
        unreachable;
    }
}
"####⟩

/-- The selected switches carry their actual fallback labels. An operand
indexes either the two NFA arguments or the two results of the replay calls. -/
structure Sites where
  unaryWitness : Switch
  unaryAccept : Switch
  unaryWrite : Nat
  pairWitness : Switch
  firstGraph : Operand
  secondGraph : Operand
  firstBit : Operand
  secondBit : Operand
  pairAccept : Switch
  pairWrite : Nat
  deriving DecidableEq

def expected : Sites :=
  ⟨⟨[(1,2),(0,3)],19⟩, ⟨[(0,8)],7⟩, 14,
    ⟨[(1,2),(0,3)],24⟩, .left,.right,.left,.right,⟨[(1,17),(0,10)],24⟩,19⟩

def operand (left right raw : String) : Option Operand :=
  if raw == left then some .left else if raw == right then some .right else none

def graph (text opening suffix : String) : Option Operand := do
  let tail ← Product.strip text opening
  let [reg, ""] := tail.splitOn suffix | none
  operand "3" "4" reg

def arguments (text : String) : Option (Operand × Operand) := do
  let tail ← Product.strip text "        _16 = analysis::classify_relation(copy _2, copy _"
  let [a, tail] := tail.splitOn ", copy _" | none
  let [b, ""] := tail.splitOn ") -> [return: bb9, unwind unreachable];\n" | none
  return (← operand "10" "13" a, ← operand "10" "13" b)

def landing (text opening : String) : Option Nat := do
  let tail ← Product.strip text opening
  Product.numberBefore tail ", unwind unreachable];\n"

/-- Extraction is deliberately separate from the release gate. A switched
pair of graph arguments can still run as a candidate in negative tests. -/
def readSites (one two : List String) : Option Sites := do
  let u ← Product.decodeSwitch (← Reconstruct.selectBlock one 1)
    "        _6 = discriminant(_4);\n        switchInt(move _6)"
  let a ← Product.decodeSwitch (← Reconstruct.selectBlock one 6) "        switchInt(move _8)"
  let f ← landing (← Reconstruct.selectBlock one 13)
    "        drop(((*_3).1: std::string::String)) -> [return: bb"
  let b ← Product.decodeSwitch (← Reconstruct.selectBlock two 1)
    "        _8 = discriminant(_6);\n        switchInt(move _8)"
  let l ← graph (← Reconstruct.selectBlock two 5)
    "        _10 = Nfa::matches(copy _" ", copy _11) -> [return: bb6, unwind unreachable];\n"
  let r ← graph (← Reconstruct.selectBlock two 7)
    "        _13 = Nfa::matches(copy _" ", copy _14) -> [return: bb8, unwind unreachable];\n"
  let (x,y) ← arguments (← Reconstruct.selectBlock two 8)
  let v ← Product.decodeSwitch (← Reconstruct.selectBlock two 9)
    "        _32 = discriminant(_16);\n        switchInt(move _32)"
  let k ← landing (← Reconstruct.selectBlock two 18)
    "        drop(((*_5).1: std::string::String)) -> [return: bb"
  return ⟨u,a,f,b,l,r,x,y,v,k⟩

def candidate (image : List String) : Option Sites := do
  let one ← unaryBody.select image
  let two ← binaryBody.select image
  readSites (rows one) (rows two)

def bound (image : List String) : Bool :=
  let defs := image.filter (·.startsWith "fn ")
  unaryBody.check image defs && binaryBody.check image defs

def admitSites (image : List String) : Option Sites := do
  let p ← candidate image
  if p = expected ∧ bound image = true then some p else none

theorem admit_sites_iff {image : List String} {p : Sites} :
    admitSites image = some p ↔ candidate image = some p ∧ p = expected ∧ bound image = true := by
  unfold admitSites
  cases h : candidate image with
  | none => simp
  | some c =>
    simp only [Bind.bind,Option.bind]
    split
    · rename_i ok
      exact ⟨fun equal => by cases equal; exact ⟨rfl,ok⟩,
        fun ⟨equal,_⟩ => by rw [equal]⟩
    · rename_i bad
      constructor
      · intro impossible; cases impossible
      · rintro ⟨equal,ok⟩
        cases equal
        exact False.elim (bad ok)

structure Program (mir : String) where
  sites : Sites
  validated : admitSites (rows mir) = some sites
  product : Product.Program
  classified : Product.decode mir = some product
  services : Trust.NfaServices.Certificate mir
  closure : Trust.Closure.Program
  closed : Trust.Closure.decode mir = some closure
  member : Trust.MatchesCertificate (rows mir)

def decode (mir : String) : Option (Program mir) := do
  match hs : admitSites (rows mir) with
  | none => none
  | some sites =>
    match hp : Product.decode mir with
    | none => none
    | some product =>
      match hc : Trust.Closure.decode mir with
      | none => none
      | some closure =>
        let services ← Trust.NfaServices.decode mir
        let member ← Trust.readMatches mir
        return ⟨sites,hs,product,hp,services,closure,hc,member⟩

variable {mir : String}

theorem validator_bodies (p : Program mir) :
    unaryBody.select (rows mir) = some unaryBody.text ∧
    binaryBody.select (rows mir) = some binaryBody.text ∧
    readSites (rows unaryBody.text) (rows binaryBody.text) = some p.sites ∧ p.sites = expected := by
  obtain ⟨c,eq,bindings⟩ := admit_sites_iff.mp p.validated
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp bindings
  have h := (Inventory.Body.check_sound one).1
  have k := (Inventory.Body.check_sound two).1
  refine ⟨h,k,?_,eq⟩
  simpa [candidate,h,k] using c

def methods (p : Program mir) : MatchRelA4Matches.Methods :=
  ⟨Trust.Closure.start p.services p.closure,
   Trust.Closure.step p.services p.closure,Trust.NfaServices.accept p.services⟩

theorem methods_agree (p : Program mir) (g : Nfa) (slots : Nat) :
    MatchRelC3Timed.CallsAgree (methods p) g slots :=
  ⟨Trust.Closure.start_exact p.services p.closed g slots,
    fun ids ch _ => Trust.Closure.step_exact p.services p.closed g slots ids ch,
    fun ids canonical => Trust.NfaServices.accept_exact p.services g ids canonical⟩

def replay (p : Program mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) : Option Bool :=
  Trust.replayFromMatches p.member (methods p) side.capacity g text

theorem replay_exact (p : Program mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) :
    replay p g side text =
      (Validator.run MatchRelA4Linked.methods g side.capacity text).map (·.exit.bit) := by
  rw [replay,Trust.replayFromMatches,Trust.certified_matches_control,
    Validator.run_validate side.wellFormed side.reserved _ (methods_agree p g side.capacity),
    Validator.run_validate side.wellFormed side.reserved _ (MatchRelC3Timed.linked_calls_agree _ _)]

theorem replay_observed (p : Program mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) :
    ∃ o : MatchRelA4.Observation, replay p g side text = some o.exit.bit ∧
      Validator.Observed text o ∧
      (o.exit.bit = true ↔ RustSearchWitness.decode text ∈
        (RustNfaArena.interpret g side.wellFormed).toMathlib.accepts) := by
  obtain ⟨o, ⟨ran,_,meaning,obs⟩,_⟩ := Trust.checked_canonical_validator_refines_mir
    p.member side.wellFormed side.reserved (methods p) (methods_agree p g side.capacity) text
  refine ⟨o,?_,obs,meaning⟩
  rw [replay,Trust.replayFromMatches,Trust.certified_matches_control,ran]
  rfl

inductive Origin where
  | single | left | right
  deriving DecidableEq, Repr

/-- The old relation is only dropped on a successful replacement.
Projection to an internal error in the existing interface carries the
unmodified witness value. The richer trace preserves the debug payload. -/
structure Trace where
  path : List Nat
  calls : List (Origin × Bool)
  dropped : Bool
  refreshed : Bool
  diagnostic : Option String
  result : Except String BackendReport

def bypass (report : BackendReport) (last : Nat) : Trace :=
  ⟨[0,1,3,last],[],false,false,none,.ok report⟩

def recordWrite (report : BackendReport) (tag : RelationTag)
    (path : List Nat) (calls : List (Origin × Bool)) : Trace :=
  ⟨path,calls,true,true,none,.ok {report with relation := some tag}⟩

def internal (text diagnostic : String) (path : List Nat) (calls : List (Origin × Bool)) : Trace :=
  ⟨path,calls,false,false,some diagnostic,.error text⟩

def unaryExit (report : BackendReport) (text : String) (bit : Bool) (ok : Bool) : Trace :=
  if ok then recordWrite report .accepted [0,1,2,4,5,6,7,13,14,15,16,17,18] [(.single,bit)]
  else internal text ("witness " ++ MatchRelG3Diagnostic.debugString text ++
    " did not replay in the language") [0,1,2,4,5,6,8,9,10,11,12,18] [(.single,bit)]

def origin : Operand → Origin
  | .left => .left
  | .right => .right

def pairExit (report : BackendReport) (text : String) (first second : Operand)
    (a b : Bool) (relation : Option RelationTag) : Trace :=
  let calls := [(origin first,a),(origin second,b)]
  match relation with
  | none => internal text ("witness " ++ MatchRelG3Diagnostic.debugString text ++
      " replayed as left=" ++ toString a ++ ", right=" ++ toString b)
      [0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,23] calls
  | some tag => recordWrite report tag [0,1,2,4,5,6,7,8,9,17,18,19,20,21,22,23] calls

def unary (sites : Sites) (membership : String → Option Bool) (report : BackendReport) :
    Option Trace := do
  let entry := sites.unaryWitness.destination (Product.boolTag report.witness.isSome)
  if entry = 3 then return bypass report 18
  guard (entry = 2)
  let text ← report.witness
  let bit ← membership text
  match sites.unaryAccept.destination (Product.boolTag bit) with
  | 7 =>
    guard (sites.unaryWrite = 14)
    return unaryExit report text bit true
  | 8 => return unaryExit report text bit false
  | _ => none

def binary (sites : Sites) (classifier : Product.Classifier) (kind : ProductQuery)
    (membership : Operand → String → Option Bool) (report : BackendReport) : Option Trace := do
  let entry := sites.pairWitness.destination (Product.boolTag report.witness.isSome)
  if entry = 3 then return bypass report 23
  guard (entry = 2)
  let text ← report.witness
  let a ← membership sites.firstGraph text
  let b ← membership sites.secondGraph text
  let tag ← Product.classify classifier kind (sites.firstBit.select a b) (sites.secondBit.select a b)
  match sites.pairAccept.destination (Product.boolTag tag.isSome) with
  | 17 =>
    guard (sites.pairWrite = 19)
    let actual ← tag
    return pairExit report text sites.firstGraph sites.secondGraph a b (some actual)
  | 10 => return pairExit report text sites.firstGraph sites.secondGraph a b none
  | _ => none

def simulate (p : Program mir) (sites : Sites) :
    (q : Query) → Profile q → BackendReport → Option Trace
  | .single g, side, report => unary sites (replay p g side) report
  | .product kind l r, (a,b), report =>
    binary sites p.product.classifier kind
      (fun arg => match arg with | .left => replay p l a | .right => replay p r b) report

def execute (p : Program mir) (built : Prepared) (report : BackendReport) : Option Trace :=
  simulate p p.sites built.query built.profile report

def validatePrepared (p : Program mir) (built : Prepared) (report : BackendReport) :
    Option (Except String BackendReport) :=
  (execute p built report).map Trace.result

theorem absent (p : Program mir) (built : Prepared) (report : BackendReport)
    (missing : report.witness = none) :
    execute p built report = some (bypass report (match built.query with
      | .single _ => 18 | .product .. => 23)) := by
  rw [execute,(validator_bodies p).2.2.2]
  cases built with
  | mk q profile =>
    cases q with
    | single => simp only [simulate,unary,missing]; rfl
    | product => cases profile; simp only [simulate,binary,missing]; rfl

theorem unary_path (report : BackendReport) (text : String)
    (present : report.witness = some text) (membership : String → Option Bool) :
    unary expected membership report =
      (membership text).map (fun bit => unaryExit report text bit bit) := by
  rw [unary,present]
  change (membership text).bind (fun bit =>
      match expected.unaryAccept.destination (Product.boolTag bit) with
      | 7 => some (unaryExit report text bit true)
      | 8 => some (unaryExit report text bit false)
      | _ => none) = _
  cases h : membership text with
  | none => rfl
  | some bit => cases bit <;> rfl

theorem binary_path (kind : ProductQuery) (report : BackendReport) (text : String)
    (present : report.witness = some text) (membership : Operand → String → Option Bool) :
    binary expected Product.canonical.classifier kind membership report = (do
      let a ← membership .left text
      let b ← membership .right text
      return pairExit report text .left .right a b (RustNfaBackend.binaryTag kind a b)) := by
  rw [binary,present]
  change (do
    let a ← membership .left text
    let b ← membership .right text
    let tag ← Product.classify Product.canonical.classifier kind a b
    match expected.pairAccept.destination (Product.boolTag tag.isSome) with
    | 17 =>
      let actual ← tag
      return pairExit report text .left .right a b (some actual)
    | 10 => return pairExit report text .left .right a b none
    | _ => none) = _
  cases h : membership .left text with
  | none => rfl
  | some a =>
    cases k : membership .right text with
    | none => rfl
    | some b =>
      simp only [Bind.bind,Option.bind,Product.classify_exact]
      cases RustNfaBackend.binaryTag kind a b <;> rfl

theorem unary_observation (p : Program mir) (g : Nfa) (s : RustSearchMachine.Side g)
    (report : BackendReport) (text : String) (present : report.witness = some text) :
    ∃ bit, replay p g s text = some bit ∧
      RustNfaBackend.replayTag (.single g) s (RustSearchWitness.decode text) =
        (if bit then some .accepted else none) ∧
      execute p ⟨.single g,s⟩ report = some (unaryExit report text bit bit) := by
  obtain ⟨obs,ran,tag⟩ := Validation.pinned_empty_validator_replay g s text
  have played : replay p g s text = some obs.exit.bit := by rw [replay_exact,ran]; rfl
  refine ⟨obs.exit.bit,played,tag,?_⟩
  rw [execute,(validator_bodies p).2.2.2,simulate,unary_path report text present,played]
  rfl

theorem binary_observation (p : Program mir) (kind : ProductQuery) (l r : Nfa)
    (first : RustSearchMachine.Side l) (second : RustSearchMachine.Side r)
    (report : BackendReport) (text : String) (present : report.witness = some text) :
    ∃ a b, replay p l first text = some a ∧ replay p r second text = some b ∧
      RustNfaBackend.replayTag (.product kind l r) (first,second) (RustSearchWitness.decode text) =
        RustNfaBackend.binaryTag kind a b ∧
      execute p ⟨.product kind l r,(first,second)⟩ report =
        some (pairExit report text .left .right a b (RustNfaBackend.binaryTag kind a b)) := by
  obtain ⟨x,y,ranLeft,ranRight,tag⟩ :=
    Validation.pinned_binary_validator_replay kind l r first second text
  have hx : replay p l first text = some x.exit.bit := by rw [replay_exact,ranLeft]; rfl
  have hy : replay p r second text = some y.exit.bit := by rw [replay_exact,ranRight]; rfl
  refine ⟨x.exit.bit,y.exit.bit,hx,hy,tag,?_⟩
  rw [execute,(validator_bodies p).2.2.2,simulate,Product.decoded_canonical p.classified,
    binary_path kind report text present]
  simp [hx,hy]

theorem validate_prepared_exact (p : Program mir) (built : Prepared) (report : BackendReport) :
    validatePrepared p built report = some (Validation.validate built.profile report) := by
  cases h : report.witness with
  | none => rw [validatePrepared,absent p built report h,Validation.validate,h]; rfl
  | some text =>
    cases built with
    | mk q s =>
      cases q with
      | single g =>
        obtain ⟨bit,_,tag,run⟩ := unary_observation p g s report text h
        simp only [validatePrepared,run,Option.map_some,Validation.validate,h,tag]
        cases bit <;> simp [unaryExit,recordWrite,internal,h]
      | product kind l r =>
        obtain ⟨a,b⟩ := s
        obtain ⟨x,y,_,_,tag,run⟩ := binary_observation p kind l r a b report text h
        simp only [validatePrepared,run,Option.map_some,Validation.validate,h,tag]
        cases RustNfaBackend.binaryTag kind x y <;> simp [pairExit,recordWrite,internal,h]

theorem pinned_exact {files : NfaPin.Files} {lookup : MatchRelA1MirDecode.Lookup}
    (p : Program mir) (pin : NfaPin.load files = some lookup) (built : Prepared)
    (report : BackendReport) :
    validatePrepared p built report = PinnedValidation.validatePrepared files built report := by
  rw [validate_prepared_exact,PinnedValidation.validate_prepared_exact pin]

/-- Trace observables for all supplied witnesses, including invalid ones and
stale incoming tags. A successful execution of the interpreter can itself
report a failed validation. -/
theorem replay_effects (p : Program mir) {built : Prepared} {report : BackendReport}
    {text : String} {t : Trace} (present : report.witness = some text)
    (ran : execute p built report = some t) :
    let tag := RustNfaBackend.replayTag built.query built.profile (RustSearchWitness.decode text)
    t.dropped = tag.isSome ∧ t.refreshed = tag.isSome ∧ t.diagnostic.isSome = !tag.isSome ∧
    (t.result.toOption.bind BackendReport.relation) = tag ∧
    (t.result = .error text ↔ tag.isSome = false) := by
  cases built with
  | mk q s =>
    cases q with
    | single g =>
      obtain ⟨bit,_,tag,obs⟩ := unary_observation p g s report text present
      rw [obs] at ran
      cases ran
      simp only [tag]
      cases bit <;> simp [unaryExit,internal,recordWrite,Except.toOption]
    | product kind l r =>
      obtain ⟨a,b⟩ := s
      obtain ⟨x,y,_,_,tag,obs⟩ := binary_observation p kind l r a b report text present
      rw [obs] at ran
      cases ran
      simp only [tag]
      cases RustNfaBackend.binaryTag kind x y <;>
        simp [pairExit,internal,recordWrite,Except.toOption]

/-- Both outcomes and the direction of every successful replacement are
determined by the original ordered AST languages, without assuming the
candidate was produced by a correct search. -/
theorem original_replay_iff (p : Program mir)
    {resources : RustNfaArena.Resources} {request : RegexScalarCodec.QueryInput}
    {built : Prepared} (prepared : RegexAbsenceCertificate.prepare resources request = some built)
    {report : BackendReport} {text : String} {t : Trace} (present : report.witness = some text)
    (ran : execute p built report = some t) :
    let word := RustSearchWitness.decode text
    t.dropped = t.refreshed ∧
    (t.refreshed = true ↔ word ∈ RegexAbsenceCertificate.counterexampleLanguage request) ∧
    (t.diagnostic.isSome = true ↔ word ∉ RegexAbsenceCertificate.counterexampleLanguage request) ∧
    (t.result = .error text ↔ word ∉ RegexAbsenceCertificate.counterexampleLanguage request) ∧
    (∀ tag, t.result.toOption.bind BackendReport.relation = some tag ↔
      RegexWitnessCertificate.TagMeaning request word tag) := by
  obtain ⟨d,r,diag,output,err⟩ := replay_effects p present ran
  have mem := RelationModel.replay_acceptance_iff resources request built prepared
    (RustSearchWitness.decode text)
  dsimp only
  rw [d,r,diag,output,err,← mem]
  exact ⟨rfl,Iff.rfl,by simp,by simp,
    RelationModel.validate_word_iff resources request built prepared _⟩

/-! The collect call in analysis::reconstruct consumes the reversed char
vector in forward order. Model the library's observable String result by
successive scalar pushes, checking remaining byte space before each push.
The guard is a proof-side logical capacity. It is absent from the Rust
iterator, whose memory availability and layout are external. -/

open RustSearchWitness (encode)
open RustSearchDriver (Report DriverTrace)
open RustSearchExpand (ObservationSupply)

def appendChecked (limit : Nat) : String → List Scalar → Option String
  | acc, [] => if acc.utf8ByteSize ≤ limit then some acc else none
  | acc, x :: xs =>
    let ch := RustDebugChar.toChar x
    if acc.utf8ByteSize ≤ limit ∧ ch.utf8Size ≤ limit - acc.utf8ByteSize then
      appendChecked limit (acc.push ch) xs
    else none

theorem append_checked_exact (limit : Nat) (acc : String) (word : List Scalar) :
    appendChecked limit acc word =
      if acc.utf8ByteSize + (encode word).utf8ByteSize ≤ limit then
        some (acc ++ encode word)
      else none := by
  induction word generalizing acc with
  | nil => simp [appendChecked,encode]
  | cons x rest ih =>
    have expose : encode (x :: rest) =
        String.singleton (RustDebugChar.toChar x) ++ encode rest := by
      change String.ofList ([RustDebugChar.toChar x] ++ rest.map RustDebugChar.toChar) = _
      rw [String.ofList_append]
      rfl
    rw [appendChecked,expose,String.utf8ByteSize_append,String.utf8ByteSize_singleton]
    dsimp only
    split
    · rw [ih,String.utf8ByteSize_push,String.push_eq_append,String.append_assoc,Nat.add_assoc]
    · rename_i failed
      rw [ite_eq_right (by omega)]

def materialize (limit : Nat) (word : List Scalar) := appendChecked limit "" word

theorem materialize_iff (limit : Nat) (word : List Scalar) (text : String) :
    materialize limit word = some text ↔
      text.utf8ByteSize ≤ limit ∧ RustSearchWitness.decode text = word := by
  have back : encode (RustSearchWitness.decode text) = text := by
    simp [encode,RustSearchWitness.decode,List.map_map,Function.comp_def]
  simp only [materialize,append_checked_exact,String.utf8ByteSize_empty,Nat.zero_add,
    String.empty_append]
  constructor
  · split
    · rename_i fits
      rintro eq
      cases eq
      exact ⟨fits,(RustSearchWitness.encode_decode_witness word).1⟩
    · intro h; cases h
  · rintro ⟨fits,rfl⟩
    rw [back,ite_eq_left fits]

theorem materialize_refuses (limit : Nat) (word : List Scalar) :
    materialize limit word = none ↔ limit < (encode word).utf8ByteSize := by
  simp [materialize,append_checked_exact]

/-- Recover the actual predecessor chain and a strict cap bound on the
returned word. The accepted head itself occupies one distinct slot. -/
theorem found_chain {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {report : Report q}
    (trace : DriverTrace profile cap deadline clock before next report)
    (word : List Scalar) (found : report.reason = .found word) :
    ∃ head, head < cap ∧ head < report.after.store.nodes.length ∧
      RustSearchWitness.Chain report.after.store head word ∧
      Reconstruct.walkWith Reconstruct.canonical false report.after.store
        report.after.store.nodes.length head [] = some word ∧ word.length ≤ head := by
  induction trace with
  | @found before active next candidate node visit fetched reconstructed bad =>
    cases RustSearchDriver.Stop.found.inj found
    have inside : next < active.store.nodes.length := (List.getElem?_eq_some_iff.mp fetched).1
    obtain ⟨w,read,chain,bound⟩ :=
      Reconstruct.reconstruct_admitted active.store visit.ready.parents next inside
    have same := read
    rw [← Reconstruct.guards_redundant Reconstruct.canonical active.store visit.ready.parents] at same
    change Reconstruct.reconstruct Reconstruct.canonical active.store next = some w at same
    rw [Reconstruct.reconstruct_exact,Search.source_reconstruct_exact,reconstructed] at same
    cases same
    exact ⟨next,inside.trans_le visit.ready.store.nodesFit,inside,chain,read,bound⟩
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

def allowance (cap : Nat) := 4 * (cap - 1)

theorem found_materializes {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {report : Report q}
    (trace : DriverTrace profile cap deadline clock before next report)
    (word : List Scalar) (found : report.reason = .found word) :
    word.length < cap ∧ (encode word).utf8ByteSize ≤ allowance cap ∧
    materialize (allowance cap) word = some (encode word) := by
  obtain ⟨head,lt,_,_,_,short⟩ := found_chain trace word found
  have fits : (encode word).utf8ByteSize ≤ allowance cap :=
    (RustCostedResources.witness_byte_bound word).trans (Nat.mul_le_mul_left 4 (by omega))
  exact ⟨short.trans_lt lt,fits,
    (materialize_iff _ _ _).mpr ⟨fits,(RustSearchWitness.encode_decode_witness word).1⟩⟩

def reconstructionProgram (image : Image) : Query → Reconstruct.Program
  | .single _ => image.unary.reconstruction
  | .product .. => image.product.reconstruction

/-- Independent replay from a node index. This reads the predecessor
records in the final store and never consumes the report's proposed word. -/
def rebuild (image : Image) {q : Query} (worker : Report q) (head limit : Nat) :
    Option String := do
  let program := reconstructionProgram image q
  let store := worker.after.store
  let word ← Reconstruct.walkWith program false store store.nodes.length head []
  materialize limit word

theorem found_rebuild_exact {image : Image} {q : Query} {profile : Profile q}
    {cap deadline : Nat} {clock : ObservationSupply} {worker : Report q}
    (admitted : Checked.decode mir = some image) (positive : 0 < cap)
    (ran : Checked.execute image profile cap deadline clock = some worker)
    (word : List Scalar) (found : worker.reason = .found word) :
    ∃ head, head < cap ∧ head < worker.after.store.nodes.length ∧
      RustSearchWitness.Chain worker.after.store head word ∧
      rebuild image worker head (allowance cap) = some (encode word) ∧
      ∀ limit text, rebuild image worker head limit = some text ↔
        text.utf8ByteSize ≤ limit ∧ RustSearchWitness.decode text = word := by
  obtain ⟨output,_,executed,_,_,_,_,trace⟩ :=
    Worker.terminates (worker_refines admitted q) profile cap deadline
      (cap * RustSearchResources.fanout q) clock positive (Nat.le_refl _)
  cases executed.symm.trans ran
  obtain ⟨head,small,inside,chain,walk,_⟩ := found_chain trace word found
  refine ⟨head,small,inside,chain,?_⟩
  have prog : reconstructionProgram image q = Reconstruct.canonical := by
    rw [(Checked.decode_iff.mp admitted).2.2]
    cases q <;> rfl
  simp only [rebuild,prog,walk]
  exact ⟨(found_materializes trace word found).2.2,fun limit => materialize_iff limit word⟩

def draft {q : Query} (limit : Nat) (worker : Report q) : Option BackendReport :=
  let nodes := worker.after.store.nodes.length
  let steps := worker.after.generated
  match worker.reason with
  | .found word => do
    let text ← materialize limit word
    return ⟨.decided,some (RustNfaBackend.foundVerdict q),some text,none,nodes,steps⟩
  | .exhausted => some ⟨.decided,some (!RustNfaBackend.foundVerdict q),none,none,nodes,steps⟩
  | .timeoutHead _ | .timeoutExpansion .. => some ⟨.timeout,none,none,none,nodes,steps⟩
  | .stateLimit .. => some ⟨.stateLimit,none,none,none,nodes,steps⟩

theorem draft_exact {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {report : Report q}
    (trace : DriverTrace profile cap deadline clock before next report) :
    draft (allowance cap) report = some (beforeValidation report) := by
  unfold draft beforeValidation
  cases h : report.reason with
  | found word => simp [(found_materializes trace word h).2.2]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => rfl

def validateRun (p : Program mir) (built : Prepared) (cap : Nat) (worker : Report built.query) :
    Option (Except String BackendReport) := do
  let report ← draft (allowance cap) worker
  validatePrepared p built report

theorem validate_run_exact (p : Program mir) (built : Prepared) {image : Image}
    {cap deadline : Nat} {clock : ObservationSupply} {worker : Report built.query}
    (admitted : Checked.decode mir = some image) (positive : 0 < cap)
    (ran : Checked.execute image built.profile cap deadline clock = some worker) :
    validateRun p built cap worker = validatePrepared p built (beforeValidation worker) := by
  obtain ⟨output,_,executed,_,_,_,_,trace⟩ :=
    Worker.terminates (worker_refines admitted built.query) built.profile cap deadline
      (cap * RustSearchResources.fanout built.query) clock positive (Nat.le_refl _)
  cases executed.symm.trans ran
  rw [validateRun,draft_exact trace]
  rfl

theorem validate_run_projects (p : Program mir) (built : Prepared) {image : Image}
    {cap deadline : Nat} {clock : ObservationSupply} {worker : Report built.query}
    (admitted : Checked.decode mir = some image) (positive : 0 < cap)
    (ran : Checked.execute image built.profile cap deadline clock = some worker) :
    validateRun p built cap worker = some (.ok (RustNfaBackend.project built.profile worker)) := by
  rw [validate_run_exact p built admitted positive ran,validate_prepared_exact]
  exact congrArg some (validation_projects built.profile worker (fun word found =>
    (Worker.found_minimum (worker_refines admitted built.query) built.profile cap deadline clock
      positive worker ran word found).1))

end RegexRel.SourceRelation.Checked.WitnessReplay
