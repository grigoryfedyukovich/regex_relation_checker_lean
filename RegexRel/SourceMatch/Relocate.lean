module

public import Std
public import Mathlib.Basic.ExistsUnique

/-!
# Line relocation for textual MIR

All positions are one-based. A function slot is resolved by its full header
with source coordinates removed. Non-function slots name their source
interval explicitly. Relocation may fill a destination gap with empty lines.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Relocate

structure Slot where
  signature : String
  first : Nat
  height : Nat
  deriving Repr

structure TextSlot where
  source : Nat
  first : Nat
  height : Nat
  deriving Repr

/-- Finite forward and inverse maps with identity as the default. -/
structure SpanTable where
  forward : List (String × String)
  inverse : List (String × String)
  deriving Repr

def spanPrefix (chars : List Char) : Option (String × String × List Char) := do
  let (pathChars, suffix) := chars.span fun ch => ch.isAlphanum || "/._-".contains ch
  let path := "src/" ++ String.ofList pathChars
  if !path.endsWith ".rs" then none else
    let ':' :: suffix := suffix | none
    let (line, suffix) := suffix.span Char.isDigit
    let ':' :: suffix := suffix | none
    let (col, suffix) := suffix.span Char.isDigit
    let ':' :: ' ' :: suffix := suffix | none
    let (endLine, suffix) := suffix.span Char.isDigit
    let ':' :: suffix := suffix | none
    let (endCol, rest) := suffix.span Char.isDigit
    if line.isEmpty || col.isEmpty || endLine.isEmpty || endCol.isEmpty then none
    else
      let span := path ++ ":" ++ String.ofList line ++ ":" ++ String.ofList col ++ ": " ++
        String.ofList endLine ++ ":" ++ String.ofList endCol
      some (path, span, rest)

def editSpans (edit : String → String → String) (text : String) : String :=
  if !text.contains "src/" then text
  else
    match text.splitOn "src/" with
    | [] => text
    | first :: rest => String.join (first :: rest.map fun piece =>
        match spanPrefix piece.toList with
        | some (path, span, tail) => edit path span ++ String.ofList tail
        | none => "src/" ++ piece)

def spanPath? (span : String) : Option String :=
  match span.splitOn "src/" with
  | ["", piece] => match spanPrefix piece.toList with
    | some (path, _, []) => some path
    | _ => none
  | _ => none

def SpanTable.lookup (spans : SpanTable) (span : String) : String :=
  (spans.forward.lookup span).getD span

def SpanTable.undo (spans : SpanTable) (span : String) : String :=
  (spans.inverse.lookup span).getD span

def SpanTable.rename (spans : SpanTable) (text : String) : String :=
  editSpans (fun _ span => spans.lookup span) text

def SpanTable.valid (spans : SpanTable) : Bool :=
  let entries := spans.forward ++ spans.inverse
  entries.all (fun (a, b) =>
    match spanPath? a, spanPath? b with
    | some p, some q => p == q
    | _, _ => false) &&
  entries.all (fun (a, _) => spans.undo (spans.lookup a) == a)

private theorem SpanTable.valid_injective {spans : SpanTable} (h : spans.valid = true) :
    Function.Injective spans.lookup := by
  have check := (Bool.and_eq_true_iff.mp h).2
  have undo (a : String) : spans.undo (spans.lookup a) = a := by
    by_cases mem : a ∈ (spans.forward ++ spans.inverse).map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      exact beq_iff_eq.mp (List.all_eq_true.mp check p hp)
    · have missing (l : List (String × String)) (hl : ∀ p ∈ l, p ∈ spans.forward ++ spans.inverse) :
          l.lookup a = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        have ne : a ≠ p.1 := fun eq => mem (eq ▸ List.mem_map_of_mem (f := Prod.fst) (hl p hp))
        simp [ne]
      simp [SpanTable.lookup, SpanTable.undo,
        missing spans.forward (fun p hp => List.mem_append_left _ hp),
        missing spans.inverse (fun p hp => List.mem_append_right _ hp)]
  intro a b same
  rw [← undo a, ← undo b, same]

def signature? (line : String) : Option String :=
  if line.startsWith "fn " then some (editSpans (fun path _ => path) line) else none

def rows (text : String) : Array String :=
  (text.split '\n').toArray.map String.Slice.copy

def headerAtRows (lines : Array String) (i : Nat) : Option String :=
  if i = 0 then none else lines[i - 1]?.bind signature?

def headerAt (raw : String) (i : Nat) : Option String :=
  headerAtRows (rows raw) i

def block (lines : Array String) (first height : Nat) : String :=
  String.intercalate "\n" (lines.extract (first - 1) (first - 1 + height)).toList

def bodyAt (text : String) (first height : Nat) : String :=
  block (rows text) first height

def headers (lines : Array String) : List (Nat × String) :=
  (List.range' 1 lines.size).filterMap fun i => (headerAtRows lines i).map (i, ·)

def hits (index : List (Nat × String)) (signature : String) : List Nat :=
  index.filterMap fun (i, s) => if s == signature then some i else none

private theorem mem_hits (lines : Array String) (i : Nat) (signature : String) :
    i ∈ hits (headers lines) signature ↔ headerAtRows lines i = some signature := by
  constructor
  · intro hm
    obtain ⟨⟨j, s⟩, hj, hhit⟩ := List.mem_filterMap.mp hm
    change (if s == signature then some j else none) = some i at hhit
    by_cases hs : s = signature
    · subst s
      have hji : j = i := by simpa using hhit
      subst j
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hj
      cases he : headerAtRows lines k with
      | none => simp [he] at hk
      | some t =>
        have hkt : k = i ∧ t = signature := by simpa [he] using hk
        obtain ⟨rfl, rfl⟩ := hkt
        exact he
    · simp [hs] at hhit
  · intro h
    have bounded : i ∈ List.range' 1 lines.size := by
      unfold headerAtRows at h
      split at h
      next => contradiction
      next nonzero =>
        cases hx : lines[i - 1]? with
        | none => simp [hx] at h
        | some l =>
          have hi : i - 1 < lines.size := (Array.getElem?_eq_some_iff.mp hx).choose
          simp only [List.mem_range'_1]
          omega
    exact List.mem_filterMap.mpr ⟨(i, signature),
      List.mem_filterMap.mpr ⟨i, bounded, by simp [h]⟩, by simp⟩

def Slot.locate (index : List (Nat × String)) (s : Slot) : Option TextSlot :=
  match hits index s.signature with
  | [i] => some ⟨i, s.first, s.height⟩
  | _ => none

def disjoint (getStart : TextSlot → Nat) (allSlots : List TextSlot) : Bool := Id.run do
  let mut last := 0
  for s in allSlots.mergeSort (fun a b => getStart a ≤ getStart b) do
    let start := getStart s
    if start ≤ last || s.height == 0 then return false
    last := start + s.height - 1
  return true

def assemble (raw : Array String) (spans : SpanTable) (allSlots : List TextSlot) :
    Option String := do
  if !disjoint TextSlot.source allSlots || !disjoint TextSlot.first allSlots then none
  else
    let mut last := 0
    let mut pieces : Array String := #[]
    for s in allSlots.mergeSort (fun a b => a.first ≤ b.first) do
      if raw.size < s.source + s.height - 1 then return ← none
      let padding := String.ofList (List.replicate (s.first - 1 - last) '\n')
      pieces := pieces.push padding
      pieces := pieces.push (spans.rename (block raw s.source s.height))
      pieces := pieces.push "\n"
      last := s.first + s.height - 1
    return String.join pieces.toList

def preserves (raw image : Array String) (spans : SpanTable) (s : TextSlot) : Bool :=
  block image s.first s.height == spans.rename (block raw s.source s.height)

def certified (raw : Array String) (layout : List Slot) (other : List TextSlot)
    (spans : SpanTable) (image : String) : Bool :=
  let index := headers raw
  let result := rows image
  spans.valid &&
    (layout.all fun s => (s.locate index).any (preserves raw result spans)) &&
    other.all (preserves raw result spans)

/-- The source intervals and destination intervals must be disjoint and
nonempty. Every placed body is checked again in the finished line image. -/
def relocateWith (layout : List Slot) (other : List TextSlot) (spans : SpanTable)
    (raw : String) : Option String := do
  let lines := rows raw
  let index := headers lines
  let matched ← layout.mapM (Slot.locate index)
  let image ← assemble lines spans (matched ++ other)
  if certified lines layout other spans image then some image else none

def relocate (layout : List Slot) (spans : SpanTable) (raw : String) : Option String :=
  relocateWith layout [] spans raw

private theorem certified_of_relocated (ok : relocateWith layout other spans raw = some image) :
    certified (rows raw) layout other spans image = true := by
  unfold relocateWith at ok
  cases hm : layout.mapM (Slot.locate (headers (rows raw))) with
  | none => simp [hm] at ok
  | some matched =>
    cases ha : assemble (rows raw) spans (matched ++ other) with
    | none => simp [hm, ha] at ok
    | some candidate =>
      by_cases h : certified (rows raw) layout other spans candidate = true
      · have same : candidate = image := by simpa [hm, ha, h] using ok
        simpa [same] using h
      · simp [hm, ha, h] at ok

theorem relocateWith_sound (ok : relocateWith layout other spans raw = some image)
    (mem : s ∈ layout) :
    ∃! i, headerAt raw i = some s.signature ∧
      bodyAt image s.first s.height = spans.rename (bodyAt raw i s.height) := by
  have accepted := certified_of_relocated ok
  simp only [certified, Bool.and_eq_true_iff] at accepted
  have slotOk := List.all_eq_true.mp accepted.1.2 s mem
  simp only [Slot.locate] at slotOk
  split at slotOk
  next i h =>
    have atUnique (j : Nat) : headerAt raw j = some s.signature ↔ j = i := by
      rw [headerAt, ← mem_hits, h]
      simp
    refine ⟨i, ⟨(atUnique i).2 rfl, ?_⟩, fun j hj => (atUnique j).1 hj.1⟩
    simpa [preserves, bodyAt] using slotOk
  next => contradiction

theorem relocate_sound (ok : relocate layout spans raw = some image) (mem : s ∈ layout) :
    ∃! i, headerAt raw i = some s.signature ∧
      bodyAt image s.first s.height = spans.rename (bodyAt raw i s.height) :=
  relocateWith_sound ok mem

theorem text_sound (ok : relocateWith layout other spans raw = some image) (mem : s ∈ other) :
    bodyAt image s.first s.height = spans.rename (bodyAt raw s.source s.height) := by
  have accepted := certified_of_relocated ok
  simp only [certified, Bool.and_eq_true_iff] at accepted
  simpa [preserves, bodyAt] using List.all_eq_true.mp accepted.2 s mem

theorem spansWith_injective (ok : relocateWith layout other spans raw = some image) :
    Function.Injective spans.lookup := by
  have accepted := certified_of_relocated ok
  simp only [certified, Bool.and_eq_true_iff] at accepted
  exact SpanTable.valid_injective accepted.1.1

theorem spans_injective (ok : relocate layout spans raw = some image) :
    Function.Injective spans.lookup :=
  spansWith_injective ok

def positiveIndex (field : String) : Option Nat := do
  let n ← field.toNat?
  if n == 0 || toString n != field then none else some n

def coversRaw (lines : Array String) (sources : List (Nat × Nat)) : Bool := Id.run do
  let mut offset := 0
  for (source, height) in sources.mergeSort (fun a b => a.1 ≤ b.1) do
    let start := source - 1
    let stop := start + height
    if start < offset || lines.size < stop ||
        lines.any (fun line => !line.isEmpty) offset start then return false
    offset := stop
  return !(lines.any (fun line => !line.isEmpty) offset)

/-- Read the relocation manifest. An F row repeats its source position so
that it can be checked against the raw header and closing brace. A T row
names a source interval without a signature check. An S row is a forward
span entry. Every nonempty raw line must be covered. Relocation checks
that the derived inverse works. -/
def readLayout (tsv raw : String) : Option (List Slot × List TextSlot × SpanTable) := do
  let lines := rows raw
  let records := rows tsv
  let records := if records.back? == some "" then records.pop else records
  let mut functions : List Slot := []
  let mut other : List TextSlot := []
  let mut forward : List (String × String) := []
  let mut sources : List (Nat × Nat) := []
  for record in records do
    match record.splitOn "\t" with
    | [tag, source, first, height, signature] =>
      let source ← positiveIndex source
      let first ← positiveIndex first
      let height ← positiveIndex height
      sources := (source, height) :: sources
      if tag == "F" then
        let close := source + height - 2
        if headerAtRows lines source != some signature || lines[close]? != some "}" ||
            lines.any (· == "}") (source - 1) close then return ← none
        functions := ⟨signature, first, height⟩ :: functions
      else if tag == "T" && signature.isEmpty then
        other := ⟨source, first, height⟩ :: other
      else return ← none
    | ["S", a, b] => forward := (a, b) :: forward
    | _ => return ← none
  forward := forward.reverse
  let keys := forward.map Prod.fst
  if keys.eraseDups.length != keys.length || !coversRaw lines sources then none
  else return (functions.reverse, other.reverse, ⟨forward, forward.map Prod.swap⟩)

end RegexRel.SourceMatch.Relocate
