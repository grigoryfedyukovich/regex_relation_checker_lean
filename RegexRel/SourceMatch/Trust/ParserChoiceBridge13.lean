module

public import RegexRel.SourceMatch.Trust.ParserControls13
public import RegexRel.SourceMatch.Trust.CursorRoute

/-! Replace free option tags by values returned by the bound parser
cursor program. The group-prefix query takes the cursor committed by the
initial opening-parenthesis bump, not an independent position. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserChoiceBridge13

open RustParserRecursive (nextChar stopsConcat)
open RustParserStream (Entry)

def tag (item : Option Entry) : Option Nat :=
  item.map (fun e => e.character.toNat)

def read {mir : String} (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (i : Nat) :
    Option (Option Nat) :=
  (CursorRoute.peek cursor.program {s with pos := i}).map tag

theorem tag_exact (item : Option Entry) (c : Char) :
    tag item = some c.toNat ↔ item.map Entry.character = some c := by
  cases item with
  | none => simp [tag]
  | some e =>
    simp only [tag, Option.map_some, Option.some.injEq]
    exact Char.toNat_inj

theorem tag_none (item : Option Entry) : tag item = none ↔ item = none := by
  cases item <;> simp [tag]

theorem alternative {mir : String} (im : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    (read cursor s i).map im.code.val.alt.run =
      some (if nextChar s.input i = some '|' then 16 else 23) := by
  rw [read, CursorRoute.peek_exact cursor s entries, im.code.property]
  change some (ParserControls13.canonical.alt.run (tag (RustParserStream.peek s.input i))) = _
  simp only [ParserControls13.alt_exact, show (124 : Nat) = '|'.toNat from rfl, tag_exact, nextChar]
  rfl

theorem concatenation {mir : String} (im : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    (read cursor s i).map im.code.val.concat.run =
      some (if stopsConcat s.input i then 16 else 9) := by
  rw [read, CursorRoute.peek_exact cursor s entries, im.code.property]
  change some (ParserControls13.canonical.concat.run (tag (RustParserStream.peek s.input i))) = _
  simp only [ParserControls13.concat_exact, tag_none, show (41 : Nat) = ')'.toNat from rfl,
    show (124 : Nat) = '|'.toNat from rfl, tag_exact]
  unfold stopsConcat nextChar
  cases h : RustParserStream.peek s.input i with
  | none => rfl
  | some e =>
    by_cases a : e.character = ')' <;> by_cases b : e.character = '|' <;>
      simp [a,b,Option.map]

theorem group_prefix {mir : String} (im : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    (read cursor s i).map im.code.val.prefixTest.run =
      some (if nextChar s.input i = some '?' then 23 else 30) := by
  rw [read, CursorRoute.peek_exact cursor s entries, im.code.property]
  change some (ParserControls13.canonical.prefixTest.run (tag (RustParserStream.peek s.input i))) = _
  simp only [ParserControls13.group_exact, show (63 : Nat) = '?'.toNat from rfl, tag_exact, nextChar]
  rfl

def afterGroupBump {mir : String} (im : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (i : Nat) : Option Nat := do
  let step ← CursorRoute.bump cursor.program {s with pos := i}
  let entry ← step.item
  guard (entry.character == '(')
  return im.code.val.prefixTest.run (← read cursor s step.next)

theorem group_after_bump {mir : String} (im : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) (entry : Entry)
    (seen : RustParserStream.peek s.input i = some entry) (opens : entry.character = '(') :
    afterGroupBump im cursor s i =
      some (if nextChar s.input (i+1) = some '?' then 23 else 30) := by
  unfold afterGroupBump
  rw [CursorRoute.bump_exact cursor s entries width, seen]
  simp only [Bind.bind, Option.bind_some, opens, beq_self_eq_true, guard, Pure.pure,
    ite_true]
  have h := group_prefix im cursor s entries (i+1)
  rw [Option.map_eq_bind] at h
  exact h

end RegexRel.SourceMatch.Trust.ParserChoiceBridge13
