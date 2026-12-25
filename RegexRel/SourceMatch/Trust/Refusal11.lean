module

public import RegexRel.SourceMatch.Trust.NestMir10
public import RegexRel.SourceMatch.Refusal

/-! Interpret the discriminant, payload and normal returns of the two
construction-refusal helpers. Admission runs all error tags through both
switches. The graph can choose different targets in the two functions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Refusal11

open PublicPin (Block Body Bound)
open NestMir10 (switch strip go invoke Arms readCode selected_code)
open Guarded (Refusal Reason BuildReport)

structure Payload where
  code : String
  timeout : Bool
  message : String
  deriving DecidableEq

def tag : Reason → Nat
  | .size .stateLimit => 0
  | .timeout => 1
  | .size .depthLimit => 2

def expected : Reason → Payload
  | .size .stateLimit => ⟨"RR_BUILD_STATE_LIMIT", false, "automata construction reached the NFA state limit"⟩
  | .timeout => ⟨"RR_BUILD_TIMEOUT", true, "automata construction reached the configured timeout"⟩
  | .size .depthLimit => ⟨"RR_BUILD_DEPTH_LIMIT", false, "automata construction reached the AST nesting limit"⟩

inductive Op where
  | choose (arms : Arms)
  | impossible
  | assign (code : String) (timeout : Bool) (next : Nat)
  | message (next : Nat)
  | base (next : Nat)
  | label (next : Nat)
  | owned (next : Nat)
  | update (next : Nat)
  | finish
  deriving DecidableEq

inductive Message where
  | choose (arms : Arms)
  | impossible
  | constant (value : String) (next : Nat)
  | ret
  deriving DecidableEq

def decodeMessage (b : Block) : Option Message := do
  match b.statements with
  | ["_2 = discriminant(_1);"] => return .choose (← switch b.terminator "_2")
  | [] =>
    match b.terminator with
    | "return;" => return .ret
    | "unreachable;" => return .impossible
    | _ => none
  | [a] => return .constant (← strip a "_0 = const \"" "\";") (← go b.terminator)
  | _ => none

def decodeReport (b : Block) : Option Op := do
  let t := b.terminator
  match b.statements with
  | ["_11 = discriminant(_3);"] => return .choose (← switch t "_11")
  | [] =>
    if t == "unreachable;" then return .impossible
    return .label (← invoke t "_27 = <str as ToOwned>::to_owned(copy _2)")
  | ["_8 = copy (_10.0: &str);", "_9 = copy (_10.1: analysis::BackendStatus);",
     "_16 = std::option::Option::<std::string::String>::None;",
     "_17 = std::option::Option::<std::string::String>::None;",
     "_15 = BackendResult { status: copy _9, witness: move _16, relation: move _17, visited_states: const 0_usize, generated_transitions: const 0_usize, analysis_ms: const 0_u128, witness_extraction_ms: const 0_u128 };",
     "_19 = Verdict::Unknown;", "_20 = std::option::Option::<Witness>::None;"] =>
    return .message (← invoke t "_21 = NfaBuildError::message(copy _3)")
  | ["_22 = copy (_4.0: usize);", "_23 = copy (_4.1: std::option::Option<usize>);",
     "_24 = copy (_6.0: std::time::Duration);", "_25 = copy (_6.1: std::time::Duration);"] =>
    return .base (← invoke t "_18 = base_report(copy _1, move _19, move _20, copy _8, copy _21, move _22, move _23, copy _15, copy _5, move _24, move _25, copy _7)")
  | ["_26 = std::option::Option::<std::string::String>::Some(move _27);"] =>
    return .owned (← invoke t "drop(((_18.6: report::Diagnostic).2: std::option::Option<std::string::String>))")
  | ["((_18.6: report::Diagnostic).2: std::option::Option<std::string::String>) = move _26;",
     "_28 = std::option::Option::<OrientationSelection>::None;"] =>
    return .update (← invoke t "drop(((_18.2: report::BackendInfo).3: std::option::Option<report::OrientationSelection>))")
  | ["((_18.2: report::BackendInfo).3: std::option::Option<report::OrientationSelection>) = move _28;",
     "_0 = move _18;"] => if t == "return;" then some .finish else none
  | [write, pair] =>
    let [reg, status] := write.splitOn " = BackendStatus::" | none
    guard (["_12", "_13", "_14"].contains reg)
    let timeout ← match status with
      | "Timeout;" => some true
      | "StateLimit;" => some false
      | _ => none
    let code ← strip pair "_10 = (const \"" ("\", move " ++ reg ++ ");")
    return .assign code timeout (← go t)
  | _ => none

def reportSig := "fn build_refusal_report(_1: Query, _2: &str, _3: NfaBuildError, _4: (usize, std::option::Option<usize>), _5: &Config, _6: (Duration, Duration), _7: &dyn RelationBackend) -> report::Report {"
def messageSig := "fn nfa::<impl at src/nfa.rs:306:1: 306:19>::message(_1: NfaBuildError) -> &str {"

structure Code where
  report : List Op
  message : List Message

def Code.payload (c : Code) (why : Reason) : Option Payload := do
  let .choose arms ← c.report[0]? | none
  let .assign code timeout i ← c.report[arms.dest (tag why)]? | none
  let .message j ← c.report[i]? | none
  let .choose cases ← c.message[0]? | none
  let .constant text target ← c.message[cases.dest (tag why)]? | none
  let .ret ← c.message[target]? | none
  let .base k ← c.report[j]? | none
  let .label l ← c.report[k]? | none
  let .owned m ← c.report[l]? | none
  let .update n ← c.report[m]? | none
  let .finish ← c.report[n]? | none
  return ⟨code,timeout,text⟩

def Code.valid (c : Code) : Bool :=
  [Reason.size .stateLimit, .timeout, .size .depthLimit].all fun why =>
    decide (c.payload why = some (expected why))

def Code.execute (c : Code) (r : Refusal) : Option (BuildReport × String) := do
  let p ← c.payload r.reason
  let status := if p.timeout then RustNfaBackend.Status.timeout else .stateLimit
  return (⟨r.label,⟨r.sizes.left,r.sizes.right⟩,p.code,⟨status,none,none,none,0,0⟩⟩,p.message)

def read (bodies : List Body) : Option Code := do
  return ⟨← readCode bodies decodeReport 76501 reportSig, ← readCode bodies decodeMessage 78099 messageSig⟩

def admit (bodies : List Body) := (read bodies).any Code.valid

structure Image (rows : List String) where
  code : Code
  decoded : read Fix04.PublicPin.pinBodies = some code
  tested : code.valid = true
  bound : GuardMir.check rows [76501,78099] = true

def load (rows : List String) : Option (Image rows) :=
  match h : read Fix04.PublicPin.pinBodies with
  | none => none
  | some c =>
    if ok : c.valid = true then
      if bound : GuardMir.check rows [76501,78099] = true then some ⟨c,h,ok,bound⟩ else none
    else none

variable {rows : List String}

theorem Image.instructions (im : Image rows) :
    (∃ b, NestMir10.pinned 76501 = some b ∧ Bound b rows ∧ b.signature = reportSig ∧
      b.blocks.mapM decodeReport = some im.code.report) ∧
    (∃ b, NestMir10.pinned 78099 = some b ∧ Bound b rows ∧ b.signature = messageSig ∧
      b.blocks.mapM decodeMessage = some im.code.message) := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp im.decoded
  obtain ⟨b,hb,done⟩ := Option.bind_eq_some_iff.mp rest
  have eq : (⟨a,b⟩ : Code) = im.code := Option.some.inj done
  rw [← eq]
  exact ⟨selected_code im.bound (by decide) ha, selected_code im.bound (by decide) hb⟩

theorem Image.correct (im : Image rows) (r : Refusal) :
    im.code.execute r = some (Guarded.reportOf r, (expected r.reason).message) := by
  have member : r.reason ∈ [Reason.size .stateLimit, .timeout, .size .depthLimit] := by
    cases r.reason with
    | timeout => simp
    | size s => cases s <;> simp
  have h : im.code.payload r.reason = some (expected r.reason) :=
    of_decide_eq_true (List.all_eq_true.mp im.tested _ member)
  rw [Code.execute,h]
  rcases r with ⟨label, (s|_), sizes⟩
  · cases s <;> rfl
  · rfl

end RegexRel.SourceMatch.Trust.Refusal11
