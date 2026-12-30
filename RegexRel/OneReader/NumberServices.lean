import RegexRel.OneReader.NumberCode

namespace RegexRel.OneReader.Decimal
open RustParserStream RustParserNumber
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option pp.deepTerms false
set_option linter.unusedSimpArgs false

def bound : Nat := 2 ^ 64
def maximum : Nat := bound - 1
def optionVal : Option Nat → Val
  | none => .node "None" []
  | some n => .node "Some" [.nat n]
def okVal (a : Val) : Val := .node "Ok" [a]
def errVal (a : Val) : Val := .node "Err" [a]
def syntaxValue (message : String) (lo hi : Nat) (tip : Val := .node "None" []) : Val :=
  .node "FrontendError" [.node "Syntax" [], .str message, .nat lo, .nat hi,tip]
def message : String := "repetition bound overflows the representable range"
def hint : String := "use a smaller bound no greater than the platform usize maximum"
def overflowValue (lo hi : Nat) : Val := syntaxValue message lo hi (.node "Some" [.str hint])

def blank : Store := fun _ => .released
def readRef (s : Store) : Val → Option Val
  | .ref r path => sub (s r) path
  | _ => none

def checkedAdd (a b : Nat) : Option Nat := if a+b < bound then some (a+b) else none
def checkedMul (a b : Nat) : Option Nat := if a*b < bound then some (a*b) else none

def leafWorld (img : Array String) : World where
  tagNumber _ := 0
  const _ := none
  call name args s :=
    match name, args with
    | "core::num::<impl usize>::checked_add", [.nat a, .nat b] => some (optionVal (checkedAdd a b), s)
    | "char::methods::<impl char>::len_utf8", [.char c] => some (.nat c.utf8Size,s)
    | "Span::new", [.nat lo, .nat hi] =>
        (Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
          ((blank.set 1 (.nat lo)).set 2 (.nat hi))).map (·,s)
    | "FrontendError::syntax::<&str>", [.str m, sp] =>
        (FrontendErrors.syntaxError img m sp).map (·,s)
    | "FrontendError::with_hint::<&str>", [e,.str h] =>
        (FrontendErrors.withHint img e h).map fun (v,_) => (v,s)
    | _,_ => none

def addFrame (a d : Nat) : Store :=
  ((blank.set 1 (.node "{closure@src/parser.rs:281:27: 281:34}" [.ref 6 []])).set 2 (.nat a)).set 6 (.nat d)

def overflowFrame (lo off : Nat) (ch : Char) : Store :=
  ((((blank.set 1 (.node "{closure@src/parser.rs:282:29: 282:31}" [.ref 13 [],.ref 14 [],.ref 15 []])).set 13 (.nat lo)).set 14 (.nat off)).set 15 (.char ch))

def runAdd (img : Array String) (a d : Nat) : Option Val := do
  guard (addCheck img)
  let g ← addRead
  let t ← run (leafWorld img) g 2 0 (addFrame a d)
  return t 0

def runOverflow (img : Array String) (lo off : Nat) (ch : Char) : Option Val := do
  guard (overflowCheck img && errorsCheck img)
  let g ← overflowRead
  let t ← run (leafWorld img) g 6 0 (overflowFrame lo off ch)
  return t 0

theorem add_linked {img : Array String} (ok : addCheck img = true)
    (a d : Nat) (fit : d < bound) :
    runAdd img a d = some (optionVal (checkedAdd a d)) := by
  unfold runAdd
  rw [ok,addLowered ok]
  simp [guard, run, addCode, addFrame, blank, leafWorld, assignAll, End.next,
    Rhs.eval, Arg.eval, Cast.eval, load, store, locate, walk, sub, put, Store.set]
  -- The unsigned cast preserves this bounded digit.
  have positive : (0:Int) ≤ (d:Int) := Int.natCast_nonneg _
  have fits : (d:Int) < 18446744073709551616 := Int.ofNat_lt.mpr fit
  rw [Int.emod_eq_of_lt positive fits]
  rfl

theorem overflow_linked {img : Array String} (ok : overflowCheck img = true)
    (err : errorsCheck img = true)
    (lo off : Nat) (ch : Char) (fit : off + ch.utf8Size < bound) :
    runOverflow img lo off ch = some (overflowValue lo (off+ch.utf8Size)) := by
  have ofit : off < bound := by omega
  have wfit : ch.utf8Size < bound := by omega
  have err' := err
  simp only [errorsCheck,Bool.and_eq_true] at err'
  obtain ⟨⟨⟨newOk,synOk⟩,hintOk⟩,spanOk⟩ := err'
  have span := Leaves.spanNew_exact blank lo (off+ch.utf8Size)
  have sp : Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
      ((blank.set 1 (.nat lo)).set 2 (.nat (off+ch.utf8Size))) =
      some (.node "Span" [.nat lo,.nat (off+ch.utf8Size)]) := by
    rw [Leaves.runChecked_eq _ _ _ _ spanOk, span]
  have sy := FrontendErrors.syntax_exact newOk synOk message lo (off+ch.utf8Size)
  have hi := FrontendErrors.hint_exact hintOk (.node "Syntax" []) message lo (off+ch.utf8Size)
    FrontendErrors.absent hint
  have arithmetic : wordBinary "AddWithOverflow" 64 off ch.utf8Size =
      some (.node "" [.nat (off+ch.utf8Size), .bool false]) := by
    have ofit' : off < 2^64 := ofit
    have wfit' : ch.utf8Size < 2^64 := wfit
    have fit' : off+ch.utf8Size < 2^64 := fit
    have ofit' : off < 18446744073709551616 := ofit
    have wfit' : ch.utf8Size < 18446744073709551616 := wfit
    have fit' : off+ch.utf8Size < 18446744073709551616 := fit
    simp [wordBinary, ofit', wfit', fit', Nat.mod_eq_of_lt fit', not_le.mpr fit']
  unfold runOverflow
  rw [ok,err,overflowLowered ok]
  simp only [Bool.and_self, guard, ↓reduceIte, Option.bind_some]
  change (run (leafWorld img) overflowCode 6 0 (overflowFrame lo off ch)).bind (fun t => some (t 0)) = _
  rw [run]
  simp [overflowCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    overflowFrame,blank,leafWorld,End.next,Store.set]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,arithmetic,truth]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,leafWorld,sp]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,leafWorld,show FrontendErrors.syntaxError img "repetition bound overflows the representable range"
      (.node "Span" [.nat lo,.nat (off+ch.utf8Size)]) = _ from sy]
  rw [run]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,leafWorld,show FrontendErrors.withHint img _ "use a smaller bound no greater than the platform usize maximum" = _ from hi]
  rfl

end RegexRel.OneReader.Decimal
