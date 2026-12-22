module

public import RegexRel.SourceMatch.Trust.NestedParserStorage

/-! Two independent live admission checks. The byte check covers the initial
cursor peak. The site check continues to the one-slot alternate seed, with
the collected cursor still live. Neither check traverses a completed trace.
Admission here allows the caller to continue, not a claim about later cuts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserLimits

open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open ParserAllocation (Site)
open ParserClassTimeline (Cut denied)
open NestedParserStorage (exceeds ceiling)
open SourceMatch.Resource.FrontendLifetime.Grammar (indexBytes)

def cursor (text : String) : Cut := .parser ⟨.cursorCollect, text.toList.length⟩
def seed : Cut := .parser ⟨.alternateSeed, 1⟩

structure Stop where
  admitted : List Cut
  refused : Cut
  liveCursor : Option ClassRoute.Ready

/-- The continuation receives the very cursor whose allocation was checked.
No child is entered on a refusal, nor is there an ordinary error return. -/
def beginCalls (im : ClassRoute.Image mir) (limits : Site → Nat) (text : String)
    (next : ClassRoute.Ready → Option α) : Option (Except Stop α) := do
  if w : text.utf8ByteSize < 2^64 then
    if denied limits 0 (cursor text) then
      return .error ⟨[], cursor text, none⟩
    let s := ClassRoute.boot im text w
    let _ ← CursorRoute.offset im.cursor.program s.state
    if denied limits 0 seed then
      return .error ⟨[cursor text], seed, some s⟩
    return .ok (← next s)
  else none

theorem cursor_stop (im : ClassRoute.Image mir) (limits : Site → Nat) (text : String)
    (w : text.utf8ByteSize < 2^64) (short : limits .cursorCollect < text.toList.length)
    (next : ClassRoute.Ready → Option α) :
    beginCalls im limits text next = some (.error ⟨[], cursor text, none⟩) := by
  rw [beginCalls, dite_eq_left w]
  simp [cursor,denied,short]

theorem first_stop (im : ClassRoute.Image mir) (limits : Site → Nat) (text : String)
    (w : text.utf8ByteSize < 2^64) (fits : text.toList.length ≤ limits .cursorCollect)
    (short : limits .alternateSeed = 0) (next : ClassRoute.Ready → Option α) :
    beginCalls im limits text next =
      some (.error ⟨[cursor text], seed, some (ClassRoute.boot im text w)⟩) ∧
    denied limits 0 (cursor text) = false ∧ denied limits 0 seed = true := by
  have first : denied limits 0 (cursor text) = false := by simp [denied,cursor,fits]
  have second : denied limits 0 seed = true := by simp [denied,seed,short]
  let s := ClassRoute.boot im text w
  have off : CursorRoute.offset im.cursor.program s.state =
      some (RustParserStream.currentOffset s.state.input s.state.pos) :=
    CursorRoute.offset_exact im.cursor s.state s.entries s.state.pos
  refine ⟨?_,first,second⟩
  unfold s at off
  rw [beginCalls,dite_eq_left w]
  simp only [first,second,off,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
  rfl

theorem entered (im : ClassRoute.Image mir) (limits : Site → Nat) (text : String)
    (w : text.utf8ByteSize < 2^64) (fits : text.toList.length ≤ limits .cursorCollect)
    (paid : 1 ≤ limits .alternateSeed) (next : ClassRoute.Ready → Option α) :
    beginCalls im limits text next = (next (ClassRoute.boot im text w)).map Except.ok := by
  have first : denied limits 0 (cursor text) = false := by simp [denied,cursor,fits]
  have second : denied limits 0 seed = false := by simp [denied,seed]; omega
  let s := ClassRoute.boot im text w
  have off : CursorRoute.offset im.cursor.program s.state =
      some (RustParserStream.currentOffset s.state.input s.state.pos) :=
    CursorRoute.offset_exact im.cursor s.state s.entries s.state.pos
  unfold s at off
  rw [beginCalls,dite_eq_left w]
  simp only [first,second,off,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
  cases next (ClassRoute.boot im text w) <;> rfl

/-- Compare *after* execution. The chronology follows from the positive
alternate layer, the current-offset read and the allocation event prepended
before the first call to concat. -/
theorem seed_prefix (im : ClassAllocation.Image mir) (cfg : NativeConfig)
    (s : ClassRoute.Ready) (p : RecursiveCleanup.Program) (classBytes : Nat) :
    ∃ rest, ParserClassTimeline.cuts im cfg s classBytes
      (ParserClassTimeline.grammar p im defaultAddress cfg.policy s) =
      cursor s.state.input :: seed :: rest := by

  have off := CursorRoute.offset_exact im.base.base.norm.classes.sh.esc.cls.cursor s.state s.entries s.state.pos
  have count : s.state.entries.length = s.state.input.toList.length := by
    rw [s.entries]
    exact Parse.count _
  have fuel : 6 * (s.state.input.toList.length + 1) =
      (6 * s.state.input.toList.length + 5) + 1 := by omega
  unfold ParserClassTimeline.grammar
  rw [fuel, ParserClassTimeline.layer]
  simp only [ParserClassTimeline.cuts, ParserAllocation.alternate, RecursiveCleanup.Run.prepend,
    off, Option.isSome_some, ↓reduceIte, List.cons_append, List.nil_append, List.flatMap_cons, count]
  exact ⟨_, rfl⟩

theorem reference_stop (c : ParserClassTimeline.Certificate files)
    (limits : Site → Nat) (classBytes : Nat) (cfg : NativeConfig) (text : String)
    (w : text.utf8ByteSize < 2^64) (fits : text.toList.length ≤ limits .cursorCollect)
    (short : limits .alternateSeed = 0) :
    ParserClassTimeline.run c limits classBytes cfg text =
      some ⟨.error seed, [cursor text]⟩ := by
  let im := ParserClassAllocation.classImage c.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text w
  have input : s.state.input = text := by
    dsimp only [s]
    rw [ClassRoute.boot_exact]
    rfl
  obtain ⟨rest,h⟩ := seed_prefix im cfg s c.base.base.base.recursive classBytes
  rw [input] at h
  have first : denied limits classBytes (cursor text) = false := by simp [denied,cursor,fits]
  have second : denied limits classBytes seed = true := by simp [denied,seed,short]
  unfold ParserClassTimeline.run
  rw [dite_eq_left w]
  unfold s im at h
  dsimp only
  rw [h]
  simp only [List.find?_cons, first, second, List.takeWhile_cons, Bool.not_false,
    Bool.not_true, ↓reduceIte]
  rfl

def peak (text : String) : Nat := 2 * indexBytes text

def withIndex (room : Nat) (text : String) (next : Unit → α) : Except Nat α :=
  if exceeds room (peak text) then .error (peak text) else .ok (next ())

theorem index_stop (room : Nat) (text : String) (next : Unit → α)
    (short : room < peak text ∨ ceiling ≤ peak text) :
    withIndex room text next = .error (peak text) := by
  simp [withIndex,exceeds,short]

theorem index_paid (room : Nat) (text : String) (next : Unit → α)
    (fits : peak text ≤ room) (narrow : peak text < ceiling) :
    withIndex room text next = .ok (next ()) := by
  rw [withIndex, NestedParserStorage.exceeds_false.mpr ⟨fits,narrow⟩]
  rfl

theorem index_first (c : NestedParserStorage.Certificate files) (room : Nat)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (short : room < peak text ∨ ceiling ≤ peak text) :
    NestedParserStorage.denial room (NestedParserStorage.measure c cfg text w).cuts =
      some (peak text) := by
  apply NestedParserStorage.first_denial.mpr
  exact ⟨[],_,rfl,by simp,short⟩

end RegexRel.SourceMatch.Trust.ParserLimits
