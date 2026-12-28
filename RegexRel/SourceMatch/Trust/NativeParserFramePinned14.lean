module

public import RegexRel.SourceMatch.Trust.NativeParserFrame14
public import RegexRel.SourceMatch.Fix04.Emission

/-! Check the recursive parser slot counts against the declarations of the
same relocated library image that supplies the call instructions. Slot
counts measure numbered MIR locals in the bounded model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserFramePinned14

open NativeParserFrame14
open Fix04.Emission (Certificate)

structure Body where
  header : Nat
  entry : Nat
  last : Nat
  signature : String
  width : Nat

def alt : Body :=
  ⟨54102,54188,54395,
   "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {",
   altSlots⟩

def concat : Body :=
  ⟨54411,54473,54641,
   "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_concat(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {",
   concatSlots⟩

def repeatBody : Body :=
  ⟨54657,54805,55124,
   "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_repeat(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {",
   repeatSlots⟩

def atom : Body :=
  ⟨56131,56278,56626,
   "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_atom(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {",
   atomSlots⟩

def classBody : Body :=
  ⟨57282,57449,57833,
   "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class(_1: &mut Parser<'_>, _2: usize) -> Result<Expr, FrontendError> {",
   classSlots⟩

def bodies : List Body := [alt,concat,repeatBody,atom,classBody]

/-- Decode a local declaration inside the MIR preamble. Signature
parameters are fixed by the separately checked header. -/
def localDecl (row : String) : Option (Option Nat) := do
  let row := row.trimAscii.toString
  if row.isEmpty || row == "}" || row.startsWith "scope " || row.startsWith "debug " then
    return none
  let before :: _type :: _ := row.splitOn ": " | none
  let pieces := before.splitOn " "
  let name ← match pieces with
    | ["let", name] | ["let","mut",name] => some name
    | _ => none
  if name.startsWith "_" then
    return some (← (String.ofList (name.toList.drop 1)).toNat?)
  else none

def Body.preamble (b : Body) (rows : List String) : List String :=
  (rows.drop b.header).take (b.entry - (b.header+1))

def Body.declarations (b : Body) (rows : List String) : Option (List Nat) :=
  ((b.preamble rows).mapM localDecl).map (·.filterMap id)

def Body.checked (b : Body) (rows : List String) : Bool :=
  rows[b.header-1]? == some b.signature &&
  rows[b.entry-1]? == some "    bb0: {" &&
  rows[b.last-1]? == some "}" &&
  (b.declarations rows).any fun locals =>
    locals.all (· < b.width) && locals.contains (b.width-1)

/-- Every declaration in the admitted body lies in the modeled frame and
the final slot is actually declared. -/
theorem Body.declared {b : Body} {rows : List String} (checked : b.checked rows = true) :
    ∃ locals, b.declarations rows = some locals ∧ b.width-1 ∈ locals ∧
      ∀ slot ∈ locals, slot < b.width := by
  simp only [Body.checked,Bool.and_eq_true] at checked
  cases h : b.declarations rows with
  | none => simp [h] at checked
  | some locals =>
    have valid : locals.all (fun slot => decide (slot < b.width)) = true ∧
        locals.contains (b.width-1) = true := by
      simpa only [h,Option.any_some,Bool.and_eq_true] using checked.2
    refine ⟨locals,rfl,by simpa using valid.2,?_⟩
    exact fun slot mem => of_decide_eq_true (List.all_eq_true.mp valid.1 slot mem)

private theorem parsed_slots {rows : List String} {parsed : List (Option Nat)}
    (read : rows.mapM localDecl = some parsed) (slot : Nat) :
    slot ∈ parsed.filterMap id ↔ ∃ row ∈ rows, localDecl row = some (some slot) := by
  induction rows generalizing parsed with
  | nil =>
    simp at read
    subst parsed
    simp
  | cons row rows ih =>
    cases head : localDecl row with
    | none => simp [List.mapM_cons,head] at read
    | some found =>
      cases tail : rows.mapM localDecl with
      | none => simp [List.mapM_cons,head,tail] at read
      | some rest =>
        simp [List.mapM_cons,head,tail] at read
        subst parsed
        have restSound := ih tail
        simp at restSound
        cases found <;> simp [head,restSound,eq_comm]

theorem Body.declared_at {b : Body} {rows : List String} (admitted : b.checked rows = true) :
    (∃ row ∈ b.preamble rows, localDecl row = some (some (b.width-1))) ∧
    ∀ row ∈ b.preamble rows, ∀ slot, localDecl row = some (some slot) → slot < b.width := by
  obtain ⟨locals,decoded,last,bounded⟩ := b.declared admitted
  unfold Body.declarations at decoded
  cases read : (b.preamble rows).mapM localDecl with
  | none => simp [read] at decoded
  | some parsed =>
    simp [read] at decoded
    subst locals
    exact ⟨(parsed_slots read _).mp last,
      fun row mem slot eq => bounded slot ((parsed_slots read _).mpr ⟨row,mem,eq⟩)⟩

def edges : List (Nat × String) :=
  [(54199,"        _8 = Parser::<'_>::parse_concat(copy _1) -> [return: bb3, unwind unreachable];"),
   (54274,"        _20 = Parser::<'_>::parse_concat(copy _1) -> [return: bb18, unwind unreachable];"),
   (54519,"        _13 = Parser::<'_>::parse_repeat(copy _1) -> [return: bb10, unwind unreachable];"),
   (54805,"    bb0: {"),
   (54806,"        _88 = const false;"),
   (54807,"        _4 = Parser::<'_>::parse_atom(copy _1) -> [return: bb1, unwind unreachable];"),
   (54810,"    bb1: {"),
   (54811,"        _3 = <Result<Expr, FrontendError> as Try>::branch(move _4) -> [return: bb2, unwind unreachable];"),
   (56361,"    bb16: {"),
   (56362,"        _0 = Parser::<'_>::parse_class(copy _1, copy _2) -> [return: bb71, unwind unreachable];"),
   (56427,"    bb30: {"),
   (56428,"        _30 = Parser::<'_>::parse_alt(copy _1) -> [return: bb31, unwind unreachable];"),
   (56623,"    bb71: {"),
   (56624,"        return;")]

def checked (rows : List String) : Bool :=
  (bodies.all fun b => b.checked rows) && edges.all fun e => rows[e.1-1]? == some e.2

structure Image (raw : ByteArray) (manifest : String) where
  capture : Certificate .library raw manifest
  bound : checked (capture.image.splitOn "\n") = true

/-- Extend an already checked library capture with the recursive frame certificate. -/
def bindCapture (capture : Certificate .library raw manifest) : Option (Image raw manifest) :=
  if ok : checked (capture.image.splitOn "\n") = true then some ⟨capture,ok⟩ else none

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) :=
  (Fix04.Emission.load .library raw manifest).bind bindCapture

theorem Image.body (im : Image raw manifest) {b : Body} (mem : b ∈ bodies) :
    b.checked (im.capture.image.splitOn "\n") = true := by
  have ok := im.bound
  simp only [checked,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1 b mem

theorem Image.edge (im : Image raw manifest) {e : Nat × String} (mem : e ∈ edges) :
    (im.capture.image.splitOn "\n")[e.1-1]? = some e.2 := by
  have ok := im.bound
  simp only [checked,Bool.and_eq_true] at ok
  exact eq_of_beq (List.all_eq_true.mp ok.2 e mem)

theorem rejects_edge {rows : List String} {e : Nat × String} (mem : e ∈ edges)
    (wrong : rows[e.1-1]? ≠ some e.2) : checked rows = false :=
  Bool.eq_false_iff.mpr fun ok => by
    simp only [checked,Bool.and_eq_true] at ok
    exact wrong (eq_of_beq (List.all_eq_true.mp ok.2 e mem))

theorem rejects_body {rows : List String} {b : Body} (mem : b ∈ bodies)
    (wrong : b.checked rows = false) : checked rows = false :=
  Bool.eq_false_iff.mpr fun ok => by
    simp only [checked,Bool.and_eq_true] at ok
    have body := List.all_eq_true.mp ok.1 b mem
    simp [wrong] at body

end RegexRel.SourceMatch.Trust.NativeParserFramePinned14
