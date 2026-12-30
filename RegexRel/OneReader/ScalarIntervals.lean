import RegexRel.OneReader.LinkedBodies
import RegexRel.OneReader.CharSets
import RegexRel.RustCharsetPrimitives

/-! Pinned alphabet selection and its two static array bodies. In the
logical store an array-to-slice coercion keeps the same referent path.
The constant's temporary locals stay within its own frame. -/
namespace RegexRel.OneReader.ScalarIntervals

open LinkedBodies (Capture)
open RustCharsetPrimitives (alphabetIntervals)

def scalarCapture : Capture := ⟨33110, 33115,
  "fn config::<impl at src/config.rs:15:1: 15:14>::scalar_intervals(_1: Alphabet) -> &[Interval] {",
  [(["_2 = discriminant(_1);"],
    "switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"),
   ([],
    "unreachable;"),
   (["_0 = const config::Alphabet::scalar_intervals::UNICODE;"],
    "goto -> bb4;"),
   (["_0 = const config::Alphabet::scalar_intervals::ASCII;"],
    "goto -> bb4;"),
   ([],
    "return;")]⟩

def asciiCapture : Capture := ⟨33139, 33147,
  "const ASCII: &[Interval] = {",
  [(["StorageLive(_1);", "StorageLive(_2);", "_5 = const config::Alphabet::scalar_intervals::ASCII::promoted[0];", "_2 = &(*_5);", "_1 = &(*_2);", "_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));", "StorageDead(_2);", "StorageDead(_1);"],
    "return;")]⟩

def asciiPromotion : Capture := ⟨33160, 33165,
  "const ASCII::promoted[0]: &[Interval; 1] = {",
  [(["_2 = Interval { start: const 0_u32, end: const 127_u32 };", "_1 = [move _2];", "_0 = &_1;"],
    "return;")]⟩

def unicodeCapture : Capture := ⟨33173, 33182,
  "const UNICODE: &[Interval] = {",
  [(["StorageLive(_1);", "StorageLive(_2);", "_6 = const config::Alphabet::scalar_intervals::UNICODE::promoted[0];", "_2 = &(*_6);", "_1 = &(*_2);", "_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));", "StorageDead(_2);", "StorageDead(_1);"],
    "return;")]⟩

def unicodePromotion : Capture := ⟨33195, 33201,
  "const UNICODE::promoted[0]: &[Interval; 2] = {",
  [(["_2 = Interval { start: const 0_u32, end: const 55295_u32 };", "_3 = Interval { start: const 57344_u32, end: const 1114111_u32 };", "_1 = [move _2, move _3];", "_0 = &_1;"],
    "return;")]⟩

def tag : Alphabet → Val
  | .ascii => .node "Ascii" []
  | .unicode => .node "Unicode" []

def root : Alphabet → Nat
  | .ascii => 60
  | .unicode => 61

def staticValue (mode : Alphabet) : Val := .node "[]" ((alphabetIntervals mode).map CharSets.interval)

private def promoted : Alphabet → Capture
  | .ascii => asciiPromotion
  | .unicode => unicodePromotion
private def wrapper : Alphabet → Capture
  | .ascii => asciiCapture
  | .unicode => unicodeCapture

private def name : Alphabet → String
  | .ascii => "config::Alphabet::scalar_intervals::ASCII"
  | .unicode => "config::Alphabet::scalar_intervals::UNICODE"

private def arg (n : Nat) : Arg := .at ⟨n, []⟩
private def intervalRhs (lo hi : Nat) : Rhs := .make "Interval" [.nat lo,.nat hi]

private def promotionCode : Alphabet → List Code
  | .ascii => [⟨[(⟨2, []⟩, intervalRhs 0 127),
      (⟨1, []⟩, .make "[]" [arg 2]), (⟨0, []⟩, .ref ⟨1, []⟩)], .ret⟩]
  | .unicode => [⟨[(⟨2, []⟩, intervalRhs 0 55295), (⟨3, []⟩, intervalRhs 57344 1114111),
      (⟨1, []⟩, .make "[]" [arg 2,arg 3]), (⟨0, []⟩, .ref ⟨1, []⟩)], .ret⟩]

private def temp : Alphabet → Nat | .ascii => 5 | .unicode => 6

private def wrapperCode (mode : Alphabet) : List Code :=
  [⟨[(⟨temp mode, []⟩, .use (.named (name mode ++ "::promoted[0]"))),
    (⟨2, []⟩, .ref ⟨temp mode, [.deref]⟩), (⟨1, []⟩, .ref ⟨2, [.deref]⟩),
    (⟨0, []⟩, .ref ⟨1, [.deref]⟩)], .ret⟩]

private def scalarCode : List Code :=
  [⟨[(⟨2, []⟩, .disc ⟨1, []⟩)], .switch (arg 2) [(0,3),(1,2)] (some 1)⟩,
   ⟨[], .stop⟩,
   ⟨[(⟨0, []⟩, .use (.named (name .unicode)))], .goto 4⟩,
   ⟨[(⟨0, []⟩, .use (.named (name .ascii)))], .goto 4⟩,
   ⟨[], .ret⟩]

/-- Lower the verified static slice wrapper to shared-store paths. The raw
capture gate covers the four lifetime markers and the sole unsizing cast.
The wrapper frame retires as a unit after exporting its resulting path. -/
private def wrapperText (mode : Alphabet) : List (List String × String) :=
  (wrapper mode).text.map fun (stmts,term) =>
    (stmts.filterMap fun stmt =>
      if stmt.startsWith "StorageLive(" || stmt.startsWith "StorageDead(" then none
      else if stmt == "_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));" then
        some "_0 = &(*_1);"
      else some stmt, term)

private def staticCheck (image : Array String) (mode : Alphabet) : Bool :=
  (promoted mode).check image && (wrapper mode).check image &&
    decide (compile (promoted mode).text = some (promotionCode mode)) &&
    decide (compile (wrapperText mode) = some (wrapperCode mode))

def check (image : Array String) : Bool :=
  scalarCapture.check image && decide (compile scalarCapture.text = some scalarCode) &&
    staticCheck image .ascii && staticCheck image .unicode

private def idle : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩

private def wrapperWorld (mode : Alphabet) : World :=
  { idle with const := fun sym =>
      if sym = name mode ++ "::promoted[0]" then some (.ref (root mode) []) else none }

private def scalarWorld (mode : Alphabet) : World :=
  { idle with
    tagNumber := fun t => if t = "Unicode" then 1 else 0
    const := fun sym => if sym = name mode then some (.ref (root mode) []) else none }

def invoke (image : Array String) (s : Store) (mode : Alphabet) : Option (Val × Store) := do
  if !check image then none else
    let body ← compile (promoted mode).text
    let p ← run idle body 1 0 s
    let .ref addr path := p 0 | none
    let data ← sub (p addr) path
    let live := s.set (root mode) data
    let cast ← compile (wrapperText mode)
    let slice ← run (wrapperWorld mode) cast 1 0 live
    let .ref chosen [] := slice 0 | none
    if chosen ≠ root mode then none else
      let select ← compile scalarCapture.text
      let final ← run (scalarWorld mode) select 3 0 (live.set 1 (tag mode))
      return (final 0, live)

/-- Selection returns the chosen immutable static reference and makes the
value computed by the promoted MIR body live at its original logical path. -/
theorem exact (image : Array String) (s : Store) (mode : Alphabet)
    (admitted : check image = true) :
    invoke image s mode = some (.ref (root mode) [], s.set (root mode) (staticValue mode)) := by
  have gates := (Bool.and_eq_true_iff.mp admitted)
  have main := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gates.1).1).2
  have ascii := (Bool.and_eq_true_iff.mp gates.1).2
  have get (mode : Alphabet) : staticCheck image mode = true := by
    cases mode
    · exact ascii
    · exact gates.2
  have bound := Bool.and_eq_true_iff.mp (get mode)
  have promotedOk := of_decide_eq_true (Bool.and_eq_true_iff.mp bound.1).2
  have castOk := of_decide_eq_true bound.2
  unfold invoke
  rw [admitted, promotedOk, castOk, of_decide_eq_true main]
  cases mode <;> rfl

end RegexRel.OneReader.ScalarIntervals
