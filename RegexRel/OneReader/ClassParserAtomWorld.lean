import RegexRel.OneReader.ClassParserSupport
import RegexRel.OneReader.ClassParserLowered
import RegexRel.OneReader.Leaves

/-! A frame-local class-atom interpreter. The return of each nested
first-party procedure is extracted from its own checked body, never
substituted for the result of this body. `AtomDeps` records the child
entry points so that local composition proofs can be reused for the
concrete checked dependency table. -/
namespace RegexRel.OneReader.ClassParser
open ClassParserCode
open RustParserStream
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ownerSlot : Nat := 180
def configSlot : Nat := 181
def dropSlot : Nat := 190
def parserRef : Val := .ref ownerSlot []
def configRef : Val := .ref configSlot []

def ownerValue (input : String) (pos : Nat) : Val :=
  (Cursor.parser input pos configRef).encoded

def dropLogStart : Val := .node "DropLog" []

def retire (s : Store) (r v : Val) : Option (Val × Store) := do
  let .node k _ := v | none
  -- No guard/allocator destruction is treated as an ordinary class drop.
  guard (k == "Expr" || k == "Literal" || k == "CharSet" || k == "ClassAtom")
  let .node "DropLog" ds := s dropSlot | none
  return (.node "()" [],s.set dropSlot (.node "DropLog" (ds ++ [.node "Drop" [r,v]])))

def tags : String → Nat
  | "None" | "Continue" | "Ok" => 0
  | "Some" | "Break" | "Err" | "Literal" => 1
  | "CharSet" => 2
  | _ => 99

def invokeBump (img : Array String) (owner : Val) : Option (Val × Val) :=
  (LinkedBodies.runBump img (blank.set 6 owner)).map fun (v,t) => (v,t 6)

def invokePeek (img : Array String) (owner : Val) : Option Val :=
  (LinkedBodies.runPeek img (blank.set 6 owner)).map Prod.fst

theorem bump_exact {img : Array String} (checked : LinkedBodies.check img = true)
    (input : String) (pos : Nat) (cfg : Val)
    (lengthFits : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    invokeBump img (Cursor.parser input pos cfg).encoded =
      some (Cursor.result (bump input pos).1,(Cursor.parser input (bump input pos).2 cfg).encoded) := by
  rw [invokeBump,Cursor.bump_linked checked input pos cfg _ (by simp [Store.set]) lengthFits fits]
  simp [Store.set]

theorem peek_exact {img : Array String} (checked : LinkedBodies.check img = true)
    (input : String) (pos : Nat) (cfg : Val)
    (lengthFits : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    invokePeek img (Cursor.parser input pos cfg).encoded = some (Cursor.result (peek input pos)) := by
  rw [invokePeek,Cursor.peek_linked checked input pos cfg _ (by simp [Store.set]) lengthFits fits]
  rfl

def invokeSpan (img : Array String) (lo hi : Nat) : Option Val :=
  Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world ((blank.set 1 (.nat lo)).set 2 (.nat hi))

def invokeExpr (img : Array String) (kind sp : Val) : Option Val :=
  Leaves.runChecked Leaves.Id.exprNew.capture img Leaves.world ((blank.set 1 kind).set 2 sp)

theorem span_exact {img : Array String} (checked : Leaves.Id.spanNew.capture.check img = true)
    (lo hi : Nat) : invokeSpan img lo hi = some (span lo hi) := by
  rw [invokeSpan,Leaves.runChecked_eq _ _ _ _ checked,Leaves.spanNew_exact]
  rfl

theorem expr_exact {img : Array String} (checked : Leaves.Id.exprNew.capture.check img = true)
    (kind sp : Val) : invokeExpr img kind sp = some (.node "Expr" [kind,sp]) := by
  rw [invokeExpr,Leaves.runChecked_eq _ _ _ _ checked,Leaves.exprNew_exact]

structure AtomDeps where
  eof : String → Nat → Option Val
  literal : Val → Char → Val → Option Val
  escape : Val → Option (Val × Val)
  classLiteral : Char → Val → Option Val

def tryBranch : Val → Option Val
  | .node "Ok" [v] => some (.node "Continue" [v])
  | v@(.node "Err" [_]) => some (.node "Break" [v])
  | _ => none

def residual : Val → Option Val
  | v@(.node "Err" [_]) => some v
  | _ => none

def transfer (s : Store) (r : Val) (invoke : Val → Option (Val × Val)) : Option (Val × Store) := do
  let (v,next) ← invoke (← readRef s r)
  return (v,← putRef s r next)

def atomWorld (img : Array String) (d : AtomDeps) : World := ⟨tags,fun _ => none,fun name args s =>
  match name,args with
  | "Parser::<'_>::bump",[r] => transfer s r (invokeBump img)
  | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>",
      [.node "Some" [v],_] => some (ok v,s)
  | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>",
      [.node "None" [],.node "{closure@src/parser.rs:504:50: 504:52}" [r,.str input]] => do
    let .nat start ← readRef s r | none
    return (err (← d.eof input start),s)
  | "<Result<(usize, char), FrontendError> as Try>::branch",[v]
  | "<Result<Expr, FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
  | "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",[v] =>
    (residual v).map (·,s)
  | "char::methods::<impl char>::len_utf8",[.char c] => some (.nat c.utf8Size,s)
  | "Span::new",[.nat lo,.nat hi] => (invokeSpan img lo hi).map (·,s)
  | "ClassAtom::literal",[.char c,sp] => (d.classLiteral c sp).map (·,s)
  | "Parser::<'_>::parse_escape",[r,.bool true] => transfer s r d.escape
  | "Parser::<'_>::literal_expr",[r,.char c,sp] => do
    return (← d.literal (← readRef s r) c sp,s)
  | "@drop",[r,v] => retire s r v
  | _,_ => none⟩

@[simp] theorem atomTags (img : Array String) (d : AtomDeps) (tag : String) :
    (atomWorld img d).tagNumber tag = tags tag := rfl

@[simp] theorem atomBumpCall (img : Array String) (d : AtomDeps) (s : Store) (r : Val) :
    (atomWorld img d).call "Parser::<'_>::bump" [r] s = transfer s r (invokeBump img) := rfl

@[simp] theorem atomSomeCall (img : Array String) (d : AtomDeps) (s : Store) (v closure : Val) :
    (atomWorld img d).call "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>"
      [.node "Some" [v],closure] s = some (ok v,s) := rfl

@[simp] theorem atomNoneCall (img : Array String) (d : AtomDeps) (s : Store) (r : Val) (input : String) :
    (atomWorld img d).call "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>"
      [.node "None" [],.node "{closure@src/parser.rs:504:50: 504:52}" [r,.str input]] s =
      (do
        let .nat start ← readRef s r | none
        return (err (←d.eof input start),s)) := rfl

@[simp] theorem atomBranchEntry (img : Array String) (d : AtomDeps) (s : Store) (v : Val) :
    (atomWorld img d).call "<Result<(usize, char), FrontendError> as Try>::branch" [v] s =
      (tryBranch v).map (·,s) := rfl

@[simp] theorem atomBranchExpr (img : Array String) (d : AtomDeps) (s : Store) (v : Val) :
    (atomWorld img d).call "<Result<Expr, FrontendError> as Try>::branch" [v] s =
      (tryBranch v).map (·,s) := rfl

@[simp] theorem atomResidual (img : Array String) (d : AtomDeps) (s : Store) (v : Val) :
    (atomWorld img d).call "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [v] s =
      (residual v).map (·,s) := rfl

@[simp] theorem atomLen (img : Array String) (d : AtomDeps) (s : Store) (c : Char) :
    (atomWorld img d).call "char::methods::<impl char>::len_utf8" [.char c] s = some (.nat c.utf8Size,s) := rfl

@[simp] theorem atomSpanCall (img : Array String) (d : AtomDeps) (s : Store) (lo hi : Nat) :
    (atomWorld img d).call "Span::new" [.nat lo,.nat hi] s = (invokeSpan img lo hi).map (·,s) := rfl

@[simp] theorem atomClassLiteralCall (img : Array String) (d : AtomDeps) (s : Store) (c : Char) (sp : Val) :
    (atomWorld img d).call "ClassAtom::literal" [.char c,sp] s = (d.classLiteral c sp).map (·,s) := rfl

@[simp] theorem atomEscapeCall (img : Array String) (d : AtomDeps) (s : Store) (r : Val) :
    (atomWorld img d).call "Parser::<'_>::parse_escape" [r,.bool true] s = transfer s r d.escape := rfl

@[simp] theorem atomLiteralCall (img : Array String) (d : AtomDeps) (s : Store) (r : Val) (c : Char) (sp : Val) :
    (atomWorld img d).call "Parser::<'_>::literal_expr" [r,.char c,sp] s =
      (do return (←d.literal (←readRef s r) c sp,s)) := rfl

@[simp] theorem atomDropCall (img : Array String) (d : AtomDeps) (s : Store) (r v : Val) :
    (atomWorld img d).call "@drop" [r,v] s = retire s r v := rfl

def atomFrame (owner cfg : Val) (start : Nat) (seen : Bool) : Store :=
  ((((blank.set ownerSlot owner).set configSlot cfg).set dropSlot dropLogStart).set 1 parserRef).set 2 (.nat start) |>.set 3 (.bool seen)

def runAtomAudit (img : Array String) (d : AtomDeps) (owner cfg : Val) (start : Nat) (seen : Bool) :
    Option (Val × Val × Val) :=
  if !atomCheck img then none else
    (run (atomWorld img d) atomCode 34 0 (atomFrame owner cfg start seen)).map
      (fun t => (t 0,t ownerSlot,t dropSlot))

def runAtom (img : Array String) (d : AtomDeps) (owner cfg : Val) (start : Nat) (seen : Bool) :
    Option (Val × Val) :=
  (runAtomAudit img d owner cfg start seen).map fun (v,o,_) => (v,o)

def atomValue (set literal sp : Val) : Val := .node "ClassAtom" [set,literal,sp]

end RegexRel.OneReader.ClassParser
