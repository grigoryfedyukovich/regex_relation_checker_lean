import RegexRel.OneReader.MatchRouteCode
import RegexRel.OneReader.ReportHelpers
import RegexRel.SourceMatch.Budget

/-! The funded Match route computes the worker configuration through the
captured budget, Config clone, and Alphabet clone bodies. The Duration call
supplies the observed whole-millisecond count. -/
namespace RegexRel.OneReader.RemainingBudget

open ReportHelpers (CheckedBody observe)
open LinkedBodies (Capture)
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

local notation "u64Limit" => (18446744073709551616 : Nat)
local notation "u64Max" => (18446744073709551615 : Nat)
local notation "u128Limit" => (340282366920938463463374607431768211456 : Nat)

private def loc (n : Nat) (path : List Step := []) : Loc := ⟨n,path⟩
private def arg (n : Nat) (path : List Step := []) : Arg := .at (loc n path)
private def ref_ (dest src : Nat) (path : List Step := []) : Loc × Rhs :=
  (loc dest, .ref (loc src path))
private def read_ (dest : Nat) (value : Arg) : Loc × Rhs := (loc dest, .use value)
private def make (dest : Nat) (tag : String) (xs : List Arg := []) : Loc × Rhs :=
  (loc dest, .make tag xs)
private def cfgPath (f : Nat) : List Step := [.deref, .field f]

private def alphabetCloneName := "<Alphabet as Clone>::clone"
private def configCloneName := "<Config as Clone>::clone"
private def millisName := "Duration::as_millis"
private def convertName := "<u64 as TryFrom<u128>>::try_from"
private def unwrapName := "Result::<u64, TryFromIntError>::unwrap_or"
private def maxName := "core::num::<impl u64>::MAX"

def alphabetClone : CheckedBody where
  capture := ⟨32513, 32517,
    "fn config::<impl at src/config.rs:7:10: 7:15>::clone(_1: &Alphabet) -> Alphabet {",
    [(["_0 = copy (*_1);"], "return;")]⟩
  code := [⟨[read_ 0 (arg 1 [.deref])], .ret⟩]

def configClone : CheckedBody where
  capture := ⟨33210, 33226,
    "fn config::<impl at src/config.rs:38:10: 38:15>::clone(_1: &Config) -> Config {",
    [(["_3 = &((*_1).0: config::Alphabet);"],
       "_2 = <Alphabet as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"),
     (["_5 = &((*_1).1: usize);", "_4 = copy (*_5);", "_7 = &((*_1).2: u64);", "_6 = copy (*_7);",
       "_9 = &((*_1).3: usize);", "_8 = copy (*_9);", "_11 = &((*_1).4: bool);", "_10 = copy (*_11);",
       "_13 = &((*_1).5: i32);", "_12 = copy (*_13);",
       "_0 = Config { alphabet: move _2, max_product_states: move _4, timeout_ms: move _6, max_repeat: move _8, dot_matches_newline: move _10, ci_exit_code: move _12 };"],
       "return;")]⟩
  code := [⟨[ref_ 3 1 (cfgPath 0)], .call (loc 2) alphabetCloneName [arg 3] 1⟩,
    ⟨[ref_ 5 1 (cfgPath 1), read_ 4 (arg 5 [.deref]), ref_ 7 1 (cfgPath 2),
      read_ 6 (arg 7 [.deref]), ref_ 9 1 (cfgPath 3), read_ 8 (arg 9 [.deref]),
      ref_ 11 1 (cfgPath 4), read_ 10 (arg 11 [.deref]), ref_ 13 1 (cfgPath 5),
      read_ 12 (arg 13 [.deref]), make 0 "Config" ([2,4,6,8,10,12].map (fun n => arg n))], .ret⟩]

def capture : Capture := ⟨76436, 76456,
  "fn remaining_budget(_1: &Config, _2: Duration) -> std::option::Option<Config> {",
  [(["_6 = &_2;"], "_5 = Duration::as_millis(move _6) -> [return: bb1, unwind unreachable];"),
   ([], "_4 = <u64 as TryFrom<u128>>::try_from(move _5) -> [return: bb2, unwind unreachable];"),
   ([], "_3 = Result::<u64, TryFromIntError>::unwrap_or(move _4, const core::num::<impl u64>::MAX) -> [return: bb3, unwind unreachable];"),
   (["_8 = copy ((*_1).2: u64);", "_7 = Ge(copy _3, move _8);"],
    "switchInt(move _7) -> [0: bb5, otherwise: bb4];"),
   (["_0 = std::option::Option::<Config>::None;"], "goto -> bb8;"),
   ([], "_9 = <Config as Clone>::clone(copy _1) -> [return: bb6, unwind unreachable];"),
   (["_10 = SubWithOverflow(copy (_9.2: u64), copy _3);"],
    "assert(!move (_10.1: bool), \"attempt to compute `{} - {}`, which would overflow\", copy (_9.2: u64), copy _3) -> [success: bb7, unwind unreachable];"),
   (["(_9.2: u64) = move (_10.0: u64);", "_11 = move _9;", "_0 = std::option::Option::<Config>::Some(move _11);"],
    "goto -> bb8;"),
   ([], "return;")]⟩

def localType : Nat → Option String
  | 0 => some "std::option::Option<config::Config>"
  | 1 => some "&Config"
  | 2 => some "Duration"
  | 3 | 8 => some "u64"
  | 4 => some "std::result::Result<u64, std::num::TryFromIntError>"
  | 5 => some "u128"
  | 6 => some "&std::time::Duration"
  | 7 => some "bool"
  | 9 | 11 => some "config::Config"
  | 10 => some "(u64, bool)"
  | _ => none

def layout : Array String := #["    debug config => _1;", "    debug build_elapsed => _2;",
  "    let mut _0: std::option::Option<config::Config>;", "    let _3: u64;",
  "    let mut _4: std::result::Result<u64, std::num::TryFromIntError>;", "    let mut _5: u128;",
  "    let mut _6: &std::time::Duration;", "    let mut _7: bool;", "    let mut _8: u64;",
  "    let mut _10: (u64, bool);", "    let mut _11: config::Config;", "    scope 1 {",
  "        debug used => _3;", "        let mut _9: config::Config;", "        scope 2 {",
  "            debug remaining => _9;", "        }", "    }", ""]

def code : List Code :=
  [⟨[ref_ 6 2], .call (loc 5) millisName [arg 6] 1⟩,
   ⟨[], .call (loc 4) convertName [arg 5] 2⟩,
   ⟨[], .call (loc 3) unwrapName [arg 4, .named maxName] 3⟩,
   ⟨[read_ 8 (arg 1 (cfgPath 2)), (loc 7, .op "Ge" [arg 3,arg 8])],
      .switch (arg 7) [(0,5)] (some 4)⟩,
   ⟨[make 0 "None"], .goto 8⟩,
   ⟨[], .call (loc 9) configCloneName [arg 1] 6⟩,
   ⟨[(loc 10, .wordOp "SubWithOverflow" 64 (arg 9 [.field 2]) (arg 3))],
      .check false (arg 10 [.field 1]) 7⟩,
   ⟨[(loc 9 [.field 2], .use (arg 10 [.field 0])), read_ 11 (arg 9),
      make 0 "Some" [arg 11]], .goto 8⟩,
   ⟨[], .ret⟩]

#guard decide (compile alphabetClone.capture.text = some alphabetClone.code)
#guard decide (compile configClone.capture.text = some configClone.code)
#guard decide (compileTyped localType capture.text = some code)

def admitted (image : Array String) : Bool :=
  capture.check image && (image.extract capture.first (capture.entry - 1) == layout) &&
    decide (compileTyped localType capture.text = some code) &&
    configClone.check image && alphabetClone.check image

private theorem admitted_parts {image : Array String} (ok : admitted image = true) :
    compileTyped localType capture.text = some code ∧
      configClone.check image = true ∧ alphabetClone.check image = true := by
  simp only [admitted, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  exact ok.2.2

private def emptyWorld : World where
  tagNumber _ := 0
  const _ := none
  call _ _ _ := none

private def cloneFrame (s : Store) (value : Val) : Store :=
  (s.set 14 value).set 1 (.ref 14 [])

private def cloneWorld (image : Array String) : World where
  tagNumber _ := 0
  const _ := none
  call name args s := do
    guard (name == alphabetCloneName)
    let [a] := args | none
    let (none,v) ← receiver s a | none
    let answer ← alphabetClone.invoke image emptyWorld (cloneFrame s v)
    return (answer,s)

theorem alphabet_exact {image : Array String} (ok : alphabetClone.check image = true)
    (s : Store) (v : Val) :
    alphabetClone.invoke image emptyWorld (cloneFrame s v) = some v := by
  rw [alphabetClone.invoke_eq ok]
  rfl

theorem clone_exact {image : Array String} (cfg : configClone.check image = true)
    (alphabet : alphabetClone.check image = true) (s : Store) (a b c d e f : Val) :
    configClone.invoke image (cloneWorld image)
        (cloneFrame s (.node "Config" [a,b,c,d,e,f])) = some (.node "Config" [a,b,c,d,e,f]) := by
  rw [configClone.invoke_eq cfg]
  have copied := alphabet_exact alphabet
  simp only [cloneFrame] at copied
  simp [observe, run, configClone, cloneFrame, ref_, read_, make, cfgPath, loc, arg,
    cloneWorld, copied, alphabetCloneName, assignAll, Rhs.eval, Arg.eval,
    End.next, receiver, load, store, locate, walk, sub, put, Store.set]

def configValue (cfg : NativeConfig) : Val :=
  .node "Config" [.node (match cfg.alphabet with | .ascii => "Ascii" | .unicode => "Unicode") [],
    .nat cfg.cap.toNat, .nat cfg.deadline.toNat, .nat cfg.repeatLimit.toNat, .bool cfg.dot, .int cfg.ciExit.toInt]

private def tryU64 (ms : Nat) : Val :=
  if ms < u64Limit then .node "Ok" [.nat ms] else .node "Err" [.node "TryFromIntError" []]

private def unwrapU64 (limit : Nat) : Val → Option Val
  | .node "Ok" [.nat n] => some (.nat n)
  | .node "Err" [.node "TryFromIntError" []] => some (.nat limit)
  | _ => none

private theorem unwrap_exact (ms : Nat) :
    unwrapU64 u64Max (tryU64 ms) = some (.nat (min ms u64Max)) := by
  by_cases fit : ms < u64Limit
  · simp [tryU64, fit, unwrapU64, Nat.min_eq_left (show ms ≤ u64Max by omega)]
  · simp [tryU64, fit, unwrapU64, Nat.min_eq_right (show u64Max ≤ ms by omega)]

private def world (image : Array String) : World where
  tagNumber _ := 0
  const name := if name == maxName then some (.nat u64Max) else none
  call name args s :=
    if name == millisName then do
      let [a] := args | none
      let (none, .nat ms) ← receiver s a | none
      guard (ms < u128Limit)
      return (.nat ms,s)
    else if name == convertName then
      match args with
      | [.nat ms] => some (tryU64 ms,s)
      | _ => none
    else if name == unwrapName then
      match args with
      | [result,.nat bound] => (unwrapU64 bound result).map (·,s)
      | _ => none
    else if name == configCloneName then do
      let [a] := args | none
      let (none,v) ← receiver s a | none
      let result ← configClone.invoke image (cloneWorld image) (cloneFrame s v)
      return (result,s)
    else none

private def entered (s : Store) (cfg elapsed : Val) : Store :=
  ((s.set 14 cfg).set 1 (.ref 14 [])).set 2 elapsed

def invoke (image : Array String) (s : Store) (cfg elapsed : Val) : Option Val :=
  if admitted image then
    (compileTyped localType capture.text).bind fun lowered =>
      observe (world image) lowered (entered s cfg elapsed)
  else none

private theorem safe_sub (a b : Nat) (below : a < u64Limit) (less : b < a) :
    wordBinary "SubWithOverflow" 64 a b = some (.node "" [.nat (a-b), .bool false]) := by
  have bFit : b < u64Limit := by omega
  have diffFit : a - b < u64Limit := by omega
  have swap : a + u64Limit - b = a - b + u64Limit := by omega
  have noOverflow : ¬ a < b := by omega
  simp [wordBinary, below, bFit, swap, Nat.add_mod_right, Nat.mod_eq_of_lt diffFit, noOverflow]

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by simp [Store.set]
private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, other]

private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) {result : Option (Nat × Store)}
    (moved : advance w c s = result) :
    run w g (fuel + 1) pc s = result.bind (fun (next,t) => run w g fuel next t) := by
  rw [← moved]
  simp [run, found, live, advance, Option.bind_assoc]

local macro "budgetStep" : tactic => `(tactic|
  (rewrite [runStep]
   case found => rfl
   case live => decide
   case moved =>
     simp [advance, code, world, entered, loc, arg, ref_, read_, make, cfgPath, configValue,
       millisName, maxName, convertName, unwrapName, configCloneName, unwrap_exact, assignAll,
       Rhs.eval, Arg.eval, binaryValue, binary, End.next, truth, load, store, locate, walk, sub, put, receiver,
       storeReadSame, storeReadOther, safe_sub, *] <;> rfl
   simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some]))

private def replaced (cfg : NativeConfig) (n : Nat) : NativeConfig :=
  {cfg with deadline := UInt64.ofNat n}

private theorem arithmetic_execution {image : Array String} (ok : admitted image = true)
    (s : Store) (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit) :
    invoke image s (configValue cfg) (.nat ms) =
      some (MatchRoute.packRemaining (if cfg.deadline.toNat ≤ min ms u64Max then none
        else some (configValue (replaced cfg (cfg.deadline.toNat - min ms u64Max))))) := by
  obtain ⟨lowered, cloneOk, alphabetOk⟩ := admitted_parts ok
  have cloned := clone_exact cloneOk alphabetOk
  have length : code.length = 9 := rfl
  have fit : cfg.deadline.toNat < u64Limit := cfg.deadline.toNat_lt_size
  simp only [invoke, ok, ite_true, lowered, Option.bind_some, observe, length]
  iterate 3 budgetStep
  by_cases expired : cfg.deadline.toNat ≤ min ms u64Max
  · simp only [expired, ite_true]
    iterate 2 budgetStep
    simp [run, code, assignAll, storeReadSame, MatchRoute.packRemaining]
  · have less : min ms u64Max < cfg.deadline.toNat := Nat.lt_of_not_ge expired
    have writeFit : cfg.deadline.toNat - min ms u64Max < u64Limit := by omega
    simp only [expired, ite_false]
    iterate 4 budgetStep
    simp [run, code, assignAll, storeReadSame, MatchRoute.packRemaining, replaced, configValue,
      UInt64.toNat_ofNat_of_lt' writeFit]

/-- An honest return carrying Rust `None` is still an executable return. -/
theorem exact {image : Array String} (ok : admitted image = true) (s : Store)
    (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit) :
    invoke image s (configValue cfg) (.nat ms) =
      some (MatchRoute.packRemaining ((Guarded.remaining cfg ms).map configValue)) := by
  rw [arithmetic_execution ok s cfg ms valid]
  unfold Guarded.remaining
  have used : (Guarded.usedMillis ms).toNat = min ms u64Max := Guarded.usedMillis_exact ms
  simp only [UInt64.le_iff_toNat_le, used]
  by_cases expired : cfg.deadline.toNat ≤ min ms u64Max
  · simp [expired]
  · simp only [expired, ite_false, Option.map_some]
    have le : Guarded.usedMillis ms ≤ cfg.deadline := UInt64.le_iff_toNat_le.mpr (by omega)
    have sub := UInt64.toNat_sub_of_le _ _ le
    have fit : cfg.deadline.toNat - min ms u64Max < u64Limit := by
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) cfg.deadline.toNat_lt_size
    simp [replaced, configValue, sub, used, UInt64.toNat_ofNat_of_lt' fit]

private def unpack : Val → Option (Option Val)
  | .node "None" [] => some none
  | .node "Some" [child] => some (some child)
  | _ => none

private theorem unpack_pack (v : Option Val) : unpack (MatchRoute.packRemaining v) = some v := by
  cases v <;> rfl

def callback (image : Array String) (cfg elapsed : Val) : Option (Option Val) :=
  (invoke image (fun _ => .released) cfg elapsed).bind unpack

def install (image : Array String) (calls : MatchRoute.Calls) : MatchRoute.Calls :=
  {calls with remaining := fun cfg elapsed => (callback image cfg elapsed).join}

theorem callback_exact {image : Array String} (ok : admitted image = true)
    (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit) :
    callback image (configValue cfg) (.nat ms) = some ((Guarded.remaining cfg ms).map configValue) := by
  rw [callback, exact ok _ cfg ms valid]
  simp only [Option.bind_some, unpack_pack]

/-- Execution of the funded-entry callback with the actual argument shapes. -/
theorem routeCall_exact {image : Array String} (ok : admitted image = true)
    (calls : MatchRoute.Calls) (s : Store) (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit) :
    let caller := s.set 70 (configValue cfg)
    (MatchRoute.world (install image calls)).call "remaining_budget" [.ref 70 [], .nat ms] caller =
      some (MatchRoute.packRemaining ((Guarded.remaining cfg ms).map configValue), caller) := by
  simp [MatchRoute.world, install, storeReadSame, callback_exact ok cfg ms valid]

end RegexRel.OneReader.RemainingBudget
