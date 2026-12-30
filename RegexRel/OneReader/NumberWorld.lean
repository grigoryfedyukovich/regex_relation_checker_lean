import RegexRel.OneReader.NumberServices

namespace RegexRel.OneReader.Decimal
open RustParserStream RustParserNumber
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

-- Private frame: the actual parse_number temporaries occupy 0..31.
-- Slot 40 is the incoming parser owner. Rebase the existing child interpreter
-- to its checked private frame and copy the unique returned owner back.
def ownerFrame (s : Store) : Store := blank.set 6 (s 40)

def peekService (img : Array String) (s : Store) : Option (Val × Store) :=
  (LinkedBodies.runPeek img (ownerFrame s)).map fun (v,_) => (v,s)

def offsetService (img : Array String) (s : Store) : Option (Val × Store) :=
  (Cursor.runOffset img (ownerFrame s)).map fun (v,_) => (v,s)

def bumpService (img : Array String) (s : Store) : Option (Val × Store) :=
  (LinkedBodies.runBump img (ownerFrame s)).map fun (v,t) => (v,s.set 40 (t 6))

def addService (img : Array String) (s : Store) (closure : Val) (v : Val) : Option Val := do
  let .node "{closure@src/parser.rs:281:27: 281:34}" [d] := closure | none
  let .nat d ← readRef s d | none
  let .nat v := v | none
  runAdd img v d

def overflowService (img : Array String) (s : Store) (closure : Val) : Option Val := do
  let .node "{closure@src/parser.rs:282:29: 282:31}" [lo,off,c] := closure | none
  let .nat lo ← readRef s lo | none
  let .nat off ← readRef s off | none
  let .char c ← readRef s c | none
  runOverflow img lo off c

def andThenService (img : Array String) (s : Store) (v c : Val) : Option (Val × Store) :=
  match v with
  | .node "None" [] => some (.node "None" [],s)
  | .node "Some" [v] => (addService img s c v).map (·,s)
  | _ => none

def tags (n : String) : Nat :=
  if n = "None" || n = "Continue" || n = "Ok" then 0
  else if n = "Some" || n = "Break" || n = "Err" then 1 else 2

def world (img : Array String) : World where
  tagNumber := tags
  const _ := none
  call n args s :=
    match n,args with
    | "Parser::<'_>::current_offset", [.ref 40 []] => offsetService img s
    | "Parser::<'_>::peek", [.ref 40 []] => peekService img s
    | "Parser::<'_>::bump", [.ref 40 []] => bumpService img s
    | "char::methods::<impl char>::to_digit", [.char c,.nat 10] => some (optionVal (RustParserNumber.digit c),s)
    | "core::num::<impl usize>::checked_mul", [.nat a,.nat b] => some (optionVal (checkedMul a b),s)
    | "std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>",
      [v,c] => andThenService img s v c
    | "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>",
      [.node "Some" [v],_] => some (okVal v,s)
    | "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>",
      [.node "None" [],c] => (overflowService img s c).map (fun e => (errVal e,s))
    | "<Result<usize, FrontendError> as Try>::branch", [.node "Ok" [v]] => some (.node "Continue" [v],s)
    | "<Result<usize, FrontendError> as Try>::branch", [.node "Err" [v]] => some (.node "Break" [errVal v],s)
    | "<Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
      [.node "Err" [e]] => some (errVal e,s)
    | "core::bool::<impl bool>::then_some::<usize>", [.bool b,.nat a] =>
      some (optionVal (if b then some a else none),s)
    | _,_ => none

theorem available {img : Array String} (ok : check img = true) :
    Cursor.check img = true ∧ LinkedBodies.check img = true ∧ numberCheck img = true ∧
    addCheck img = true ∧ overflowCheck img = true ∧ errorsCheck img = true := by
  simp only [check,Bool.and_eq_true] at ok
  have cur := ok.1.1.1.1
  have peek := cur
  simp only [Cursor.check,Bool.and_eq_true,decide_eq_true_eq] at peek
  exact ⟨cur,peek.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem offsetService_exact {img : Array String} (ok : check img = true)
    (str : String) (pos : Nat) (cfg : Val) (s : Store)
    (held : s 40 = (Cursor.parser str pos cfg).encoded)
    (len : (charIndices str).length < bound) (fits : pos < bound) :
    offsetService img s = some (.nat (currentOffset str pos),s) := by
  have eq := Cursor.linked (available ok).1 str pos cfg (ownerFrame s)
    (by simpa [ownerFrame,Store.set] using held) len fits
  simp [offsetService,eq]

theorem peekService_exact {img : Array String} (ok : check img = true)
    (str : String) (pos : Nat) (cfg : Val) (s : Store)
    (held : s 40 = (Cursor.parser str pos cfg).encoded)
    (len : (charIndices str).length < bound) (fits : pos < bound) :
    peekService img s = some (Cursor.result (peek str pos),s) := by
  have eq := Cursor.peek_linked (available ok).2.1 str pos cfg (ownerFrame s)
    (by simpa [ownerFrame,Store.set] using held) len fits
  simp [peekService,eq]

theorem bumpService_exact {img : Array String} (ok : check img = true)
    (str : String) (pos : Nat) (cfg : Val) (s : Store)
    (held : s 40 = (Cursor.parser str pos cfg).encoded)
    (len : (charIndices str).length < bound) (fits : pos < bound) :
    bumpService img s = some (Cursor.result (bump str pos).1,
      s.set 40 (Cursor.parser str (bump str pos).2 cfg).encoded) := by
  have eq := Cursor.bump_linked (available ok).2.1 str pos cfg (ownerFrame s)
    (by simpa [ownerFrame,Store.set] using held) len fits
  simp [bumpService,eq,Store.set]

end RegexRel.OneReader.Decimal

namespace RegexRel.OneReader.Decimal
open RustParserStream RustParserNumber
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem checkedStep_eq (a d : Nat) :
    (checkedMul a 10).bind (fun n => checkedAdd n d) = checkedStep maximum a d := by
  have cap : 0 < bound := by decide
  simp only [checkedStep,maximum,Nat.le_sub_one_iff_lt cap,checkedMul,checkedAdd]
  split <;> rfl

theorem andThen_exact {img : Array String} (ok : check img = true) (s : Store) (a d : Nat)
    (held : s 11 = .nat d) (fit : d < bound) :
    andThenService img s (optionVal (checkedMul a 10))
      (.node "{closure@src/parser.rs:281:27: 281:34}" [.ref 11 []]) =
    some (optionVal (checkedStep maximum a d),s) := by
  rw [← checkedStep_eq]
  cases h : checkedMul a 10 with
  | none => rfl
  | some v =>
    have ad := add_linked (available ok).2.2.2.1 v d fit
    simp [andThenService,h,optionVal,addService,readRef,sub,held,ad]

theorem closure_exact {img : Array String} (ok : check img = true) (s : Store)
    (lo off : Nat) (ch : Char) (heldLo : s 2 = .nat lo)
    (heldOff : s 9 = .nat off) (heldCh : s 10 = .char ch)
    (fit : off+ch.utf8Size < bound) :
    overflowService img s (.node "{closure@src/parser.rs:282:29: 282:31}" [.ref 2 [], .ref 9 [], .ref 10 []]) =
      some (overflowValue lo (off+ch.utf8Size)) := by
  have cl := overflow_linked (available ok).2.2.2.2.1 (available ok).2.2.2.2.2 lo off ch fit
  simpa [overflowService,readRef,sub,heldLo,heldOff,heldCh] using cl

theorem digitFits {ch : Char} {d : Nat} (h : RustParserNumber.digit ch = some d) :
    d < bound := by
  unfold RustParserNumber.digit at h
  split at h
  · have same := Option.some.inj h
    have fit : ch.toNat < 2^32 := ch.val.toNat_lt
    unfold bound
    omega
  · contradiction

end RegexRel.OneReader.Decimal
