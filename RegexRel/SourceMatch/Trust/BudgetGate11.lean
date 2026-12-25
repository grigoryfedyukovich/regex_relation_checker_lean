module

public import RegexRel.SourceMatch.Trust.BudgetSpec11

/-! Admission and refinement over one compiler image. The same decoded
caller is both bound to the supplied rows and executed in the theorem. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetGate11

open BudgetCode11 (Code Route read)
open PublicPin (Body)
open BudgetRun11 (Args Services Ticks execute model)
open MatchRelA4Unsupported (ErrorKind)
open MatchRelG3RawNfa (NativeConfig)
open PublicPin (Bound)

def select (bodies : List Body) (r : Route) : Option Body :=
  bodies.find? (·.first == r.start)

def decode (bodies : List Body) (r : Route) : Option Code :=
  (select bodies r).bind (read r)

def admit (bodies : List Body) : Bool :=
  decode bodies .empty == some ((.empty : Route).proved) &&
  decode bodies .binary == some ((.binary : Route).proved) &&
  decode bodies .fullMatch == some ((.fullMatch : Route).proved)

theorem admit_decode {bodies : List Body} (h : admit bodies = true) (r : Route) :
    decode bodies r = some r.proved := by
  simp only [admit, Bool.and_eq_true, beq_iff_eq] at h
  cases r
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem reject_decoded_change (bodies : List Body) (r : Route)
    (changed : decode bodies r ≠ some r.proved) : admit bodies = false := by
  cases h : admit bodies
  · rfl
  · exact False.elim (changed (admit_decode h r))

def promotionName : Route → String
  | .empty => "analyze_empty_with_backend"
  | .binary => "analyze_binary_with_backend"
  | .fullMatch => "analyze_match_with_backend"

/-- The compiler emits these promotions separately from their callers.
The accepted promotion executes an enum assignment, a reference to that
assigned place and a normal return. -/
def readPromotion (rows : List String) (route : Route) (index first : Nat) : Option ErrorKind := do
  let [header, out, kind, "", bb, statement, reference, ret, close, final] :=
    (rows.drop (first - 1)).take 10 | none
  guard (header == "const " ++ promotionName route ++ "::promoted[" ++
    toString index ++ "]: &FrontendErrorKind = {")
  guard (out == "    let mut _0: &parser::FrontendErrorKind;" &&
    kind == "    let mut _1: parser::FrontendErrorKind;" &&
    bb == "    bb0: {" && reference == "        _0 = &_1;" &&
    ret == "        return;" && close == "    }" && final == "}")
  match statement with
  | "        _1 = FrontendErrorKind::Unsupported;" => some .unsupported
  | "        _1 = FrontendErrorKind::Syntax;" => some .syntax
  | _ => none

def promotionRows : Route → Nat → Option Nat
  | .empty, 0 => some 11410
  | .binary, 0 => some 11135
  | .binary, 1 => some 11146
  | .fullMatch, 0 => some 15145
  | _, _ => none

def promotion (rows : List String) (route : Route) (index : Nat) : Option ErrorKind :=
  (promotionRows route index).bind (readPromotion rows route index)

def promotions (rows : List String) : Bool :=
  decide (promotion rows .empty 0 = some .unsupported) &&
  decide (promotion rows .binary 0 = some .unsupported) &&
  decide (promotion rows .binary 1 = some .unsupported) &&
  decide (promotion rows .fullMatch 0 = some .unsupported)

theorem promotions_exact {rows : List String} (h : promotions rows = true) (r : Route) (i : Nat) :
    promotion rows r i = BudgetRun11.promoted r i := by
  simp only [promotions, Bool.and_eq_true, decide_eq_true_eq] at h
  cases r with
  | empty =>
    cases i with
    | zero => exact h.1.1.1
    | succ => rfl
  | binary =>
    cases i with
    | zero => exact h.1.1.2
    | succ i =>
      cases i with
      | zero => exact h.1.2
      | succ => rfl
  | fullMatch =>
    cases i with
    | zero => exact h.2
    | succ => rfl

structure Caller (rows : List String) (r : Route) where
  body : Body
  graph : Code
  selected : select Fix04.PublicPin.pinBodies r = some body
  bound : Bound body rows
  parsed : read r body = some graph
  checked : graph = r.proved

def loadCaller (rows : List String) (r : Route) : Option (Caller rows r) := do
  match hs : select Fix04.PublicPin.pinBodies r with
  | none => none
  | some b =>
    if hb : b.check rows = true then
      match hd : read r b with
      | none => none
      | some g =>
        if ok : g = r.proved then some ⟨b,g,hs,PublicPin.Body.check_iff.mp hb,hd,ok⟩
        else none
    else none

structure Image (rows : List String) where
  caller : ∀ r : Route, Caller rows r
  clocks : BudgetMir10.Image rows
  promoted : promotions rows = true

def load (rows : List String) : Option (Image rows) := do
  let left ← loadCaller rows .empty
  let both ← loadCaller rows .binary
  let matched ← loadCaller rows .fullMatch
  let clocks ← BudgetMir10.load rows
  if ok : promotions rows = true then
    return ⟨(fun | .empty => left | .binary => both | .fullMatch => matched), clocks, ok⟩
  else none

def Image.run {rows : List String} (i : Image rows) (svc : Services G) (cfg : NativeConfig)
    (receiver : Nat) (ticks : Ticks) (args : Args) : Option (BudgetRun11.Result G) :=
  execute svc i.clocks.graph (i.caller args.route).graph cfg receiver ticks args

theorem Image.correct {rows : List String} (i : Image rows) (svc : Services G) (cfg : NativeConfig)
    (receiver : Nat) (ticks : Ticks) (args : Args) :
    i.run svc cfg receiver ticks args = some (model svc cfg receiver ticks args) := by
  unfold Image.run
  rw [(i.caller args.route).checked]
  exact BudgetRun11.execute_correct svc i.clocks.graph cfg receiver ticks args (i.clocks.correct cfg)

theorem Image.instructions {rows : List String} (i : Image rows) (r : Route) :
    let c := i.caller r
    c.body.codeAt rows = c.body.program ∧ read r c.body = some c.graph ∧
      ∀ j, promotion rows r j = BudgetRun11.promoted r j :=
  ⟨(i.caller r).bound.code, (i.caller r).parsed, promotions_exact i.promoted r⟩

end RegexRel.SourceMatch.Trust.BudgetGate11
