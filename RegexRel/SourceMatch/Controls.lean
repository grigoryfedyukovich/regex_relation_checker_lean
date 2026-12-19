module

public import RegexRel.SourceMatch.Artifact
public import RegexRel.SourceMatch.Renderer
public import RegexRel.SourceMatch.Binding

/-!
# Mutation controls for the pinned lookup certificate

Only the selected definitions are in scope here. Identity of the rest of
the file is checked separately by the pin check. The executable controls
run this same inspection on edits to full copies of the compiler output.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Controls

open MatchRelA1MirDecode MatchRelA1MirCaptured

def inspect (text : String) : Option Lookup :=
  (Artifact.select text).bind Renderer.decode

def accepts (text : String) : Bool :=
  (inspect text).isSome

theorem inspect_iff (text : String) (p : Lookup) :
    inspect text = some p ↔
    Artifact.select text = some (Renderer.render captured) ∧ p = captured := by
  simp only [inspect, Option.bind_eq_some_iff, Renderer.decode_iff]
  constructor
  · rintro ⟨_, h, rfl, eq⟩
    exact ⟨h, eq⟩
  · rintro ⟨h, eq⟩
    exact ⟨_, h, rfl, eq⟩

theorem accepts_iff (text : String) :
    accepts text = true ↔ inspect text = some captured := by
  simp [accepts, Option.isSome_iff_exists, inspect_iff]

theorem rejects_iff (text : String) :
    inspect text = none ↔ Artifact.select text ≠ some (Renderer.render captured) := by
  simp [Option.eq_none_iff_forall_ne_some, inspect_iff]

/-- A second accepted artifact has both of the exact same selected bodies.
In particular, equality of just the headers or the verdicts does not suffice. -/
theorem reject_changed_selection {source edited : String}
    (good : accepts source = true)
    (change : Artifact.select edited ≠ Artifact.select source) :
    inspect edited = none := by
  rw [rejects_iff, ← ((inspect_iff _ _).mp ((accepts_iff _).mp good)).1]
  exact change

open Artifact

/-- Identify both interiors as rows of this actual input, beginning with the
first method header. No successful parse or valid operation is required. -/
def Framed (text : String) (m c : List String) : Prop :=
  m.all indented = true ∧ c.all indented = true ∧
  ∃ tail, fromMethod (rows text) =
    methodHeader :: (m ++ "}" :: "" :: closureHeader :: (c ++ "}" :: tail))

/-- Every selected pair has a frame, including when used within a longer file. -/
theorem frame_exists {text m c : String} (selected : select text = some (m, c)) :
    ∃ b k, Framed text b k := by
  obtain ⟨_, next, rest, hm, hc⟩ := select_iff.mp selected
  obtain ⟨b, mb, _, _, hb, _⟩ := readBody_shape hm
  obtain ⟨k, ck, _, _, hk, _⟩ := readBody_shape hc
  exact ⟨b, k, hb, hk, rest, by simp [mb, ck]⟩

def interior (lines : List String) : String := join (lines ++ ["}"])

theorem framed_read {header body : String} {lines tail rest : List String}
    (indent : lines.all indented = true)
    (read : readBody header (header :: (lines ++ "}" :: tail)) = some (body, rest)) :
    body = header ++ "\n" ++ interior lines ++ "\n" ∧ rest = tail := by
  have stop : ¬indented "}" = true := by
    simp only [indented, Bool.or_eq_true, beq_iff_eq, String.startsWith_string_iff]
    rintro (h | ⟨s, h⟩)
    · exact (by decide : "}" ≠ "") h
    · have len := congrArg List.length h
      rw [List.length_append] at len
      change 4 + s.length = 1 at len
      omega
  have valid := List.all_eq_true.mp indent
  unfold readBody at read
  simp only [List.takeWhile_append_of_pos valid, List.takeWhile_cons_of_neg stop,
    List.dropWhile_append_of_pos valid, List.dropWhile_cons_of_neg stop,
    List.append_nil] at read
  cases tail with
  | nil => contradiction
  | cons x xs =>
    dsimp only at read
    split at read
    · cases read
      rw [List.cons_append, join, String.intercalate_cons_of_ne_nil (by simp)]
      exact ⟨rfl, rfl⟩
    · contradiction

/-- Reading a frame forces the complete interiors back into the selected text. -/
theorem framed_selection {text method predicate : String} {m c : List String}
    (source : Framed text m c)
    (ok : select text = some (method, predicate)) :
    method = methodHeader ++ "\n" ++ interior m ++ "\n" ∧
    predicate = closureHeader ++ "\n" ++ interior c ++ "\n" := by
  obtain ⟨mi, ci, tail, shape⟩ := source
  obtain ⟨_, next, rest, hm, hc⟩ := select_iff.mp ok
  rw [shape] at hm
  obtain ⟨h, eq⟩ := framed_read mi hm
  rw [(List.cons.inj eq).2] at hc
  exact ⟨h, (framed_read ci hc).1⟩

/-- An edited interior cannot be masked by another edit in the other body
or elsewhere in the artifact. -/
theorem reject_interior {source edited : String} {m c m' c' : List String}
    (good : accepts source = true)
    (original : Framed source m c) (edit : Framed edited m' c')
    (changed : interior m ≠ interior m' ∨ interior c ≠ interior c') :
    inspect edited = none := by
  apply reject_changed_selection good
  intro same
  have selected := ((inspect_iff _ _).mp ((accepts_iff _).mp good)).1
  obtain ⟨h₁, h₂⟩ := framed_selection original selected
  obtain ⟨h₃, h₄⟩ := framed_selection edit (same.trans selected)
  rcases changed with diff | diff
  · exact diff ((String.append_right_inj _).mp ((String.append_left_inj _).mp (h₁.symm.trans h₃)))
  · exact diff ((String.append_right_inj _).mp ((String.append_left_inj _).mp (h₂.symm.trans h₄)))

theorem interior_cons (s : String) (xs : List String) :
    interior (s :: xs) = s ++ "\n" ++ interior xs := by
  unfold interior join
  rw [List.cons_append, String.intercalate_cons_of_ne_nil (by simp)]

theorem interior_cancel (pre xs ys : List String) :
    interior (pre ++ xs) = interior (pre ++ ys) ↔ interior xs = interior ys := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    rw [List.cons_append, List.cons_append, interior_cons, interior_cons,
      String.append_right_inj, ih]

/-- Deleting an entire nonempty group of rows or replacing a single row.
The group can be a terminator, a basic block or any other contiguous part
of a body. The replacement need not belong to the supported MIR syntax. -/
def RowEdit (beforeRows afterRows : List String) : Prop :=
  ∃ pre post line extra,
    beforeRows = pre ++ (line :: (extra ++ post)) ∧
    (afterRows = pre ++ post ∨
     ∃ other, extra = [] ∧ line ≠ other ∧ afterRows = pre ++ (other :: post))

theorem interior_growth (extra post : List String) :
    (interior post).length ≤ (interior (extra ++ post)).length := by
  induction extra with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.cons_append, interior_cons, String.length_append]
    exact ih.trans (Nat.le_add_left _ _)

theorem RowEdit.changes {xs ys : List String} (edit : RowEdit xs ys) :
    interior xs ≠ interior ys := by
  obtain ⟨pre, post, line, extra, rfl, h⟩ := edit
  rcases h with rfl | ⟨other, rfl, diff, rfl⟩
  · intro eq
    have len := congrArg String.length ((interior_cancel _ _ _).mp eq)
    rw [interior_cons, String.length_append, String.length_append] at len
    have grow := interior_growth extra post
    have newline : "\n".length = 1 := rfl
    omega
  · simp only [ne_eq, interior_cancel, List.nil_append, interior_cons, String.append_left_inj]
    exact diff

/-- In particular, dropping an instruction line with its exceptional edge
or changing the capture operand is fatal for the complete-file checker.
The frame hypotheses concern only header location, indentation and braces. -/
theorem reject_row_edit {source edited : String} {m c m' c' : List String}
    (good : accepts source = true)
    (original : Framed source m c) (edit : Framed edited m' c')
    (changed : RowEdit m m' ∨ RowEdit c c') :
    inspect edited = none :=
  reject_interior good original edit (changed.imp RowEdit.changes RowEdit.changes)

/-- The mutation driver uses the same inspection that runs on MIR bytes
when the source checks succeed. -/
theorem load_utf8 (src : ByteArray) (text : String) :
    Binding.load src text.toUTF8 =
      if Binding.checkSource src then inspect text else none := by
  rw [Binding.load, selectBytes_utf8]
  rfl

/-- Rejection persists through the source binding, even if a different
source file accompanies the edited MIR. -/
theorem reject_binding_edit {src : ByteArray} {p : Lookup}
    {source edited : String} {m c m' c' : List String}
    (bound : Binding.load src source.toUTF8 = some p)
    (original : Framed source m c) (edit : Framed edited m' c')
    (changed : RowEdit m m' ∨ RowEdit c c') (otherSrc : ByteArray) :
    Binding.load otherSrc edited.toUTF8 = none := by
  have good : accepts source = true := by
    rw [load_utf8] at bound
    split at bound
    · rw [accepts, bound]
      rfl
    · contradiction
  rw [load_utf8, reject_row_edit good original edit changed, ite_self]

end RegexRel.SourceMatch.Controls
