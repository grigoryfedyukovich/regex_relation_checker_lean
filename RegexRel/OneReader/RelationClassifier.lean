import RegexRel.OneReader.ReportHelpers
import RegexRel.RustSearchMachine

/-! Shared exact classifier on the pinned product relation searches. The
constants are gated against their standalone compiler capture rows; the
query discriminants are the source enum order and the actual switch arms.
No witness-classification callback is assumed. -/
namespace RegexRel.OneReader.RelationClassifier
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open RustSearchMachine (ProductQuery)

def capture : Capture := ⟨14508,14519,
  "fn analysis::classify_relation(_1: Query, _2: bool, _3: bool) -> std::option::Option<&str> {",
  [(["_4 = discriminant(_1);"], "switchInt(move _4) -> [1: bb5, 2: bb4, 3: bb3, otherwise: bb1];"),
   (["_0 = std::option::Option::<&str>::None;"], "goto -> bb14;"),
   ([], "switchInt(copy _2) -> [0: bb12, otherwise: bb1];"),
   ([], "switchInt(copy _2) -> [0: bb2, otherwise: bb10];"),
   ([], "switchInt(copy _2) -> [0: bb1, otherwise: bb8];"),
   ([], "switchInt(copy _2) -> [0: bb1, otherwise: bb6];"),
   ([], "switchInt(copy _3) -> [0: bb1, otherwise: bb7];"),
   (["_5 = const report::relation::IN_BOTH;", "_0 = std::option::Option::<&str>::Some(move _5);"], "goto -> bb14;"),
   ([], "switchInt(copy _3) -> [0: bb9, otherwise: bb1];"),
   (["_6 = const report::relation::LEFT_ONLY;", "_0 = std::option::Option::<&str>::Some(move _6);"], "goto -> bb14;"),
   ([], "switchInt(copy _3) -> [0: bb11, otherwise: bb2];"),
   (["_7 = const report::relation::LEFT_ONLY;", "_0 = std::option::Option::<&str>::Some(move _7);"], "goto -> bb14;"),
   ([], "switchInt(copy _3) -> [0: bb1, otherwise: bb13];"),
   (["_8 = const report::relation::RIGHT_ONLY;", "_0 = std::option::Option::<&str>::Some(move _8);"], "goto -> bb14;"),
   ([], "return;")]⟩

private def localAt (n : Nat) : Arg := .at ⟨n,[]⟩
private def tagMatch (reg : Nat) (arms : List (Nat × Nat)) (otherwise : Nat) : Code :=
  ⟨[],.switch (localAt reg) arms (some otherwise)⟩
private def present (reg : Nat) (label : String) : Code :=
  ⟨[(⟨reg,[]⟩,.use (.named ("report::relation::" ++ label))),
     (⟨0,[]⟩,.make "Some" [localAt reg])],.goto 14⟩

def body : CheckedBody := ⟨capture,
  [⟨[(⟨4,[]⟩,.disc ⟨1,[]⟩)],.switch (localAt 4) [(1,5),(2,4),(3,3)] (some 1)⟩,
   ⟨[(⟨0,[]⟩,.make "None" [])],.goto 14⟩,
   tagMatch 2 [(0,12)] 1, tagMatch 2 [(0,2)] 10,
   tagMatch 2 [(0,1)] 8, tagMatch 2 [(0,1)] 6,
   tagMatch 3 [(0,1)] 7, present 5 "IN_BOTH",
   tagMatch 3 [(0,9)] 1, present 6 "LEFT_ONLY",
   tagMatch 3 [(0,11)] 2, present 7 "LEFT_ONLY",
   tagMatch 3 [(0,1)] 13, present 8 "RIGHT_ONLY", ⟨[],.ret⟩]⟩

#guard decide (compile capture.text = some body.code)

def constantGate (img : Array String) : Bool :=
  img[64018]? == some "const IN_BOTH: &str = const \"in_both\";" &&
  img[64020]? == some "const LEFT_ONLY: &str = const \"left_only\";" &&
  img[64022]? == some "const RIGHT_ONLY: &str = const \"right_only\";"

def check (img : Array String) : Bool := body.check img && constantGate img

def queryTag : ProductQuery → String
  | .overlap => "Overlap"
  | .inclusion => "Includes"
  | .equivalence => "Equivalent"

def world : World :=
  ⟨ (fun | "Overlap" => 1 | "Includes" => 2 | "Equivalent" => 3 | _ => 0),
    (fun | "report::relation::IN_BOTH" => some (.str "in_both")
         | "report::relation::LEFT_ONLY" => some (.str "left_only")
         | "report::relation::RIGHT_ONLY" => some (.str "right_only") | _ => none),
    fun _ _ _ => none ⟩

def frame (q : ProductQuery) (a b : Bool) : Store
  | 1 => .node (queryTag q) []
  | 2 => .bool a
  | 3 => .bool b
  | _ => .released

def label : ProductQuery → Bool → Bool → Option String
  | .overlap, true, true => some "in_both"
  | .inclusion, true, false => some "left_only"
  | .equivalence, true, false => some "left_only"
  | .equivalence, false, true => some "right_only"
  | _, _, _ => none

def optValue : Option String → Val
  | some s => .node "Some" [.str s]
  | none => .node "None" []

def invoke (img : Array String) (q : ProductQuery) (a b : Bool) : Option Val :=
  if check img then body.invoke img world (frame q a b) else none

theorem exact {img : Array String} (gate : check img = true) (q : ProductQuery) (a b : Bool) :
    invoke img q a b = some (optValue (label q a b)) := by
  have ok : body.check img = true := (Bool.and_eq_true_iff.mp gate).1
  rw [invoke, if_pos gate, body.invoke_eq ok]
  cases q <;> cases a <;> cases b <;> rfl

theorem label_bad (q : ProductQuery) (a b : Bool) :
    (label q a b).isSome = q.bad a b := by cases q <;> cases a <;> cases b <;> rfl

theorem refused {img : Array String} (gate : check img = false) (q : ProductQuery) (a b : Bool) :
    invoke img q a b = none := by simp [invoke,gate]

end RegexRel.OneReader.RelationClassifier
