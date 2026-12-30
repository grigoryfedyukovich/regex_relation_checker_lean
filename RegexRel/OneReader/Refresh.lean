import RegexRel.OneReader.MirRun
import RegexRel.MatchJSON

/-! The complete six-block `Timings::refresh_total` (body 149, line 65743 in
the relocated `pin.image` and line 68257 in the raw `pin.mir`). -/
namespace RegexRel.OneReader.Refresh

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

local notation "u128Limit" => (340282366920938463463374607431768211456 : Nat)

theorem limit_eq : (2 ^ 128 : Nat) = u128Limit := by decide

def text : List (List String × String) :=
  [(["_6 = copy ((*_1).0: u128);", "_7 = copy ((*_1).1: u128);", "_8 = AddWithOverflow(copy _6, copy _7);"],
    "assert(!move (_8.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _6, move _7) -> [success: bb1, unwind unreachable];"),
   (["_5 = move (_8.0: u128);", "_9 = copy ((*_1).2: u128);", "_10 = AddWithOverflow(copy _5, copy _9);"],
    "assert(!move (_10.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _5, move _9) -> [success: bb2, unwind unreachable];"),
   (["_4 = move (_10.0: u128);", "_11 = copy ((*_1).3: u128);", "_12 = AddWithOverflow(copy _4, copy _11);"],
    "assert(!move (_12.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _4, move _11) -> [success: bb3, unwind unreachable];"),
   (["_3 = move (_12.0: u128);", "_13 = copy ((*_1).4: u128);", "_14 = AddWithOverflow(copy _3, copy _13);"],
    "assert(!move (_14.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _3, move _13) -> [success: bb4, unwind unreachable];"),
   (["_2 = move (_14.0: u128);", "_15 = copy ((*_1).5: u128);", "_16 = AddWithOverflow(copy _2, copy _15);"],
    "assert(!move (_16.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _2, move _15) -> [success: bb5, unwind unreachable];"),
   (["((*_1).6: u128) = move (_16.0: u128);"], "return;")]

/-- The local declarations of the pinned function. -/
def localType : Nat → Option String
  | 0 => some "()"
  | 1 => some "&mut Timings"
  | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 | 13 | 15 => some "u128"
  | 8 | 10 | 12 | 14 | 16 => some "(u128, bool)"
  | _ => none

private def phase (index : Nat) : Loc := ⟨1, [.deref, .field index]⟩
private def readLocal (n : Nat) : Arg := .at ⟨n, []⟩

private def checkedAdd (left right dest : Nat) : Loc × Rhs :=
  (⟨dest, []⟩, .wordOp "AddWithOverflow" 128 (readLocal left) (readLocal right))

private def copyPhase (index dest : Nat) : Loc × Rhs :=
  (⟨dest, []⟩, .use (.at (phase index)))

private def copyPartial (source dest : Nat) : Loc × Rhs :=
  (⟨dest, []⟩, .use (.at ⟨source, [.field 0]⟩))

private def check (source next : Nat) : End := .check false (.at ⟨source, [.field 1]⟩) next

def code : List Code :=
  [⟨[copyPhase 0 6, copyPhase 1 7, checkedAdd 6 7 8], check 8 1⟩,
   ⟨[copyPartial 8 5, copyPhase 2 9, checkedAdd 5 9 10], check 10 2⟩,
   ⟨[copyPartial 10 4, copyPhase 3 11, checkedAdd 4 11 12], check 12 3⟩,
   ⟨[copyPartial 12 3, copyPhase 4 13, checkedAdd 3 13 14], check 14 4⟩,
   ⟨[copyPartial 14 2, copyPhase 5 15, checkedAdd 2 15 16], check 16 5⟩,
   ⟨[(phase 6, .use (.at ⟨16, [.field 0]⟩))], .ret⟩]

/-- Admit a body only when typed lowering yields the checked six blocks. -/
def admitted (candidate : List (List String × String)) : Bool :=
  decide (compileTyped localType candidate = some code)

#guard admitted text

theorem compiled_of_admitted {candidate : List (List String × String)}
    (ok : admitted candidate = true) : compileTyped localType candidate = some code :=
  of_decide_eq_true ok

/-- The phase order is parse, build, backend, extract, validate and rendering. -/
def total (parse build backend extract validate rendering : Nat) : Nat :=
  MatchJSON.sum ⟨parse, build, backend, extract, validate⟩ rendering

def timings (parse build backend extract validate rendering : Nat) (priorTotal : Val) : Val :=
  .node "Timings" [.nat parse, .nat build, .nat backend, .nat extract,
    .nat validate, .nat rendering, priorTotal]

/-- A live receiver in a separate store root, above the callee's locals. -/
def entered (s : Store) (receiver : Val) : Store :=
  ((s.set 17 receiver).set 1 (.ref 17 [])).set 0 (.node "()" [])

def runBody (w : World) (s : Store) : Option Store :=
  run w code 6 0 s

def runTyped (candidate : List (List String × String)) (w : World) (s : Store) : Option Store :=
  if admitted candidate then (compileTyped localType candidate).bind (fun g => run w g 6 0 s)
  else none

theorem runTyped_eq {candidate : List (List String × String)} (ok : admitted candidate = true)
    (w : World) (s : Store) : runTyped candidate w s = runBody w s := by
  simp [runTyped, runBody, ok, compiled_of_admitted ok]

private theorem wordAdd (x y : Nat) (first : x < u128Limit) (second : y < u128Limit) :
    wordBinary "AddWithOverflow" 128 x y =
      some (.node "" [.nat ((x + y) % u128Limit), .bool (decide (u128Limit ≤ x + y))]) := by
  simp [wordBinary, first, second]

private theorem wordAddSafe (x y : Nat) (fit : x + y < u128Limit) :
    wordBinary "AddWithOverflow" 128 x y = some (.node "" [.nat (x + y), .bool false]) := by
  rw [wordAdd x y (by omega) (by omega), Nat.mod_eq_of_lt fit]
  simp [show ¬u128Limit ≤ x + y by omega]

private theorem wordAddOverflow (x y : Nat) (first : x < u128Limit) (second : y < u128Limit)
    (overflow : u128Limit ≤ x + y) :
    wordBinary "AddWithOverflow" 128 x y =
      some (.node "" [.nat ((x + y) % u128Limit), .bool true]) := by
  simp [wordAdd x y first second, overflow]

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) :
    s.set n v m = s m := by
  simp [Store.set, other]

private theorem runCheck (w : World) (g : List Code) (fuel pc : Nat) (s : Store)
    (body : List (Loc × Rhs)) (want : Bool) (arg : Arg) (next : Nat)
    (found : g[pc]? = some ⟨body, .check want arg next⟩) :
    run w g (fuel + 1) pc s =
      (advance w ⟨body, .check want arg next⟩ s).bind fun (pc, t) => run w g fuel pc t := by
  simp [run, found, advance, Option.bind_assoc]

local macro "refreshStep" : tactic => `(tactic|
  (rw [runCheck]
   case found => rfl
   simp [advance, code, copyPhase, copyPartial, phase, readLocal, checkedAdd, check,
      entered, timings, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put,
      storeReadSame, storeReadOther, End.next, truth, wordAddSafe, wordAddOverflow, *]))

local macro "unfoldRefresh" : tactic => `(tactic|
  (simp only [runBody]
   repeat refreshStep
   all_goals simp [code, phase, total, MatchJSON.sum, run, assignAll, Rhs.eval, Arg.eval,
     load, store, locate, walk, sub, put, storeReadSame, storeReadOther]))

/-- The complete body returns unit, writes the sum, and leaves its six phases intact. -/
theorem exact (w : World) (s : Store) (a b c d e f : Nat) (prior : Val)
    (fit : total a b c d e f < u128Limit) :
    (runBody w (entered s (timings a b c d e f prior))).map (fun t => (t 0, t 17)) =
      some (.node "()" [], timings a b c d e f (.nat (total a b c d e f))) := by
  dsimp only [total, MatchJSON.sum] at fit
  have ab : a + b < u128Limit := by omega
  have abc : a + b + c < u128Limit := by omega
  have abcd : a + b + c + d < u128Limit := by omega
  have abcde : a + b + c + d + e < u128Limit := by omega
  unfoldRefresh

/-- On valid input words whose total overflows, the first failed overflow
assertion prevents a return. -/
theorem overflow (w : World) (s : Store) (a b c d e f : Nat) (prior : Val)
    (ha : a < u128Limit) (hb : b < u128Limit) (hc : c < u128Limit)
    (hd : d < u128Limit) (he : e < u128Limit) (hf : f < u128Limit)
    (out : u128Limit ≤ total a b c d e f) :
    runBody w (entered s (timings a b c d e f prior)) = none := by
  dsimp only [total, MatchJSON.sum] at out
  by_cases ab : a + b < u128Limit
  · by_cases abc : a + b + c < u128Limit
    · by_cases abcd : a + b + c + d < u128Limit
      · by_cases abcde : a + b + c + d + e < u128Limit
        · unfoldRefresh
        · have fail : u128Limit ≤ a + b + c + d + e := by omega
          unfoldRefresh
      · have fail : u128Limit ≤ a + b + c + d := by omega
        unfoldRefresh
    · have fail : u128Limit ≤ a + b + c := by omega
      unfoldRefresh
  · have fail : u128Limit ≤ a + b := by omega
    unfoldRefresh

private def noCalls : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩
private def empty : Store := fun _ => .node "Unused" []

#guard ((runTyped text noCalls (entered empty (timings (2 ^ 64) 1 1 1 1 1 (.nat 0)))).map (· 17)) ==
    some (timings (2 ^ 64) 1 1 1 1 1 (.nat (2 ^ 64 + 5)))

#guard (runTyped text noCalls (entered empty (timings (u128Limit - 1) 0 0 0 0 1 (.nat 0)))).isNone

#guard !admitted (text.modify 4 fun (ss, t) =>
  (ss.map (·.replace "AddWithOverflow(copy _2, copy _15)" "AddWithOverflow(copy _2, copy _13)"), t))

#guard !admitted (text.modify 5 fun (ss, t) => (ss.map (·.replace ").6: u128" ").5: u128"), t))

end RegexRel.OneReader.Refresh
