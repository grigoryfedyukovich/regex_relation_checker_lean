module

public import Std

/-!
# Selection from rustc's pinned textual MIR

The file is split on LF only. An identity pass checks *all* matching definition
lines, including the implementation span, receiver, argument type, closure
index, environment span and return type. A second pass takes the two adjacent
definitions through the unindented closing braces. No body is normalized.
Checking the operations in those bodies is a separate obligation.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Artifact

def stem : String := "fn charset::<impl at src/charset.rs:26:1: 26:13>::contains"

def methodHeader : String := stem ++ "(_1: &CharSet, _2: char) -> bool {"

def closureSite : String := "{closure@src/charset.rs:104:30: 104:40}"

def closureHeader : String :=
  stem ++ "::{closure#0}(_1: &mut " ++ closureSite ++ ", _2: &Interval) -> bool {"

def intervalHeader : String :=
  "fn charset::<impl at src/charset.rs:10:1: 10:14>::contains(_1: Interval, _2: u32) -> bool {"

/-- Count even a malformed overload at this span, a second implementation of
the same character lookup, or another function taking the same closure. -/
def candidate (line : String) : Bool :=
  let s := line.trimAscii
  s.startsWith "fn " && (s.startsWith stem ||
    s.contains "::contains(_1: &CharSet," || s.contains closureSite)

def rows (text : String) : List String :=
  (text.split '\n').toList.map String.Slice.copy

def join (ls : List String) : String := String.intercalate "\n" ls

theorem join_rows (text : String) : join (rows text) = text := by
  apply String.toList_inj.mp
  simp [join, rows, String.toList_split_char, String.toList_intercalate, Function.comp_def]

def candidates (text : String) : List String := (rows text).filter candidate

def indented (line : String) : Bool := line == "" || line.startsWith "    "

/-- A matching header, at least one body line, and the first top-level close.
The tail must contain a line, possibly empty, certifying the final LF. -/
def readBody (header : String) (ls : List String) : Option (String × List String) :=
  match ls with
  | [] => none
  | h :: tail =>
    let middle := tail.takeWhile indented
    match tail.dropWhile indented with
    | close :: next :: rest =>
      if h = header ∧ middle ≠ [] ∧ close = "}" then
        some (join (h :: middle ++ [close]) ++ "\n", next :: rest)
      else none
    | _ => none

def fromMethod (ls : List String) : List String :=
  ls.dropWhile (· != methodHeader)

def readClosure (ls : List String) : Option (String × List String) :=
  match ls with
  | "" :: next => readBody closureHeader next
  | _ => none

def select (text : String) : Option (String × String) :=
  let ls := rows text
  if ls.filter candidate = [methodHeader, closureHeader] then do
    let (body, tail) ← readBody methodHeader (fromMethod ls)
    let (closure, _) ← readClosure tail
    some (body, closure)
  else none

theorem different : methodHeader ≠ closureHeader := by decide

theorem select_iff {text body closure : String} :
    select text = some (body, closure) ↔
      candidates text = [methodHeader, closureHeader] ∧
      ∃ next rest,
        readBody methodHeader (fromMethod (rows text)) = some (body, "" :: next) ∧
        readBody closureHeader next = some (closure, rest) := by
  unfold select candidates
  dsimp
  split
  · rename_i h
    simp only [h, true_and, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨m, tail⟩, hm, ⟨c, rest⟩, hc, rfl, rfl⟩
      change readClosure tail = some (c, rest) at hc
      unfold readClosure at hc
      split at hc
      · exact ⟨_, _, hm, hc⟩
      · contradiction
    · rintro ⟨next, rest, hm, hc⟩
      exact ⟨(_, _), hm, (_, _), hc, rfl, rfl⟩
  · rename_i h
    simp [h]

theorem readBody_shape {header text : String} {ls after : List String}
    (h : readBody header ls = some (text, after)) :
    ∃ middle : List String,
      ls = (header :: middle ++ ["}"]) ++ after ∧
      text = join (header :: middle ++ ["}"]) ++ "\n" ∧
      middle ≠ [] ∧ middle.all indented = true ∧ after ≠ [] := by
  unfold readBody at h
  split at h
  · contradiction
  · rename_i first tail
    dsimp at h
    split at h
    · rename_i close next rest drop
      split at h
      · rename_i cond
        rcases cond with ⟨rfl, ne, rfl⟩
        cases h
        refine ⟨_, ?_, rfl, ne, List.all_takeWhile, by simp⟩
        have eq : tail.takeWhile indented ++ ("}" :: next :: rest) = tail := by
          rw [← drop, List.takeWhile_append_dropWhile]
        simpa [List.append_assoc] using congrArg (List.cons first) eq.symm
      · contradiction
    · contradiction

theorem readBody_exact {header text : String} {ls after : List String}
    (h : readBody header ls = some (text, after)) :
    join ls = text ++ join after := by
  obtain ⟨middle, shape, identity, _, _, ne⟩ := readBody_shape h
  rw [shape, identity]
  exact String.intercalate_append_of_ne_nil (by simp) ne

/-- Both selected strings occur verbatim, in order, separated by exactly
one LF beyond the method's closing newline. No whitespace is rewritten. -/
theorem select_exact {text body closure : String}
    (ok : select text = some (body, closure)) :
    ∃ pre post, text = pre ++ body ++ "\n" ++ closure ++ post := by
  obtain ⟨_, next, rest, hm, hc⟩ := select_iff.mp ok
  let pre := (rows text).takeWhile (· != methodHeader)
  let ls := fromMethod (rows text)
  have all : pre ++ ls = rows text := List.takeWhile_append_dropWhile
  have lsNe : ls ≠ [] := by
    intro empty
    change readBody methodHeader ls = _ at hm
    rw [empty] at hm
    contradiction
  have nextNe : next ≠ [] := by
    intro empty
    rw [empty] at hc
    contradiction
  have inner : join ls = body ++ ("\n" ++ (closure ++ join rest)) := by
    rw [readBody_exact hm]
    have sep : join ("" :: next) = "\n" ++ join next := by
      simp [join, String.intercalate_cons_of_ne_nil nextNe]
    rw [sep, readBody_exact hc]
  have original : text = join (pre ++ ls) := by rw [all, join_rows]
  by_cases empty : pre = []
  · refine ⟨"", join rest, ?_⟩
    rw [empty, List.nil_append, inner] at original
    simpa [String.append_assoc] using original
  · refine ⟨join pre ++ "\n", join rest, ?_⟩
    have append : join (pre ++ ls) = join pre ++ "\n" ++ join ls :=
      String.intercalate_append_of_ne_nil empty lsNe
    rw [append, inner] at original
    simpa [String.append_assoc] using original

theorem select_unique {text body closure : String}
    (ok : select text = some (body, closure)) :
    (rows text).count methodHeader = 1 ∧
    (rows text).count closureHeader = 1 ∧
    ∀ l ∈ rows text, candidate l = true ↔ l = methodHeader ∨ l = closureHeader := by
  have filterEq := (select_iff.mp ok).1
  unfold candidates at filterEq
  have mh : candidate methodHeader = true :=
    (List.mem_filter.mp (show methodHeader ∈ (rows text).filter candidate by
      rw [filterEq]; simp)).2
  have ch : candidate closureHeader = true :=
    (List.mem_filter.mp (show closureHeader ∈ (rows text).filter candidate by
      rw [filterEq]; simp)).2
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.count_filter mh, filterEq]
    simp [Ne.symm different]
  · rw [← List.count_filter ch, filterEq]
    simp [different]
  · intro l mem
    have h : l ∈ (rows text).filter candidate ↔ candidate l = true := by simp [mem]
    rw [← h, filterEq]
    simp

/-- Covers zero occurrences and any number of duplicate definitions.
The presence of a same-named Interval overload cannot repair either count. -/
theorem reject_count {text : String}
    (bad : (rows text).count methodHeader ≠ 1 ∨ (rows text).count closureHeader ≠ 1) :
    select text = none := by
  cases h : select text with
  | none => rfl
  | some pair =>
    obtain ⟨hm, hc, _⟩ := select_unique h
    exact (bad.elim (· hm) (· hc)).elim

theorem reject_extra {text l : String} (mem : l ∈ rows text) (extra : candidate l = true)
    (hm : l ≠ methodHeader) (hc : l ≠ closureHeader) :
    select text = none := by
  cases h : select text with
  | none => rfl
  | some pair =>
    have either := ((select_unique h).2.2 l mem).mp extra
    exact (either.elim hm hc).elim

theorem reject_order {text : String}
    (bad : candidates text ≠ [methodHeader, closureHeader]) :
    select text = none := by
  unfold candidates at bad
  simp [select, bad]

/-- Byte stream boundary. Invalid UTF-8 is rejected, never repaired. -/
def selectBytes (bytes : ByteArray) : Option (String × String) :=
  (String.fromUTF8? bytes).bind select

theorem reject_invalid {bytes : ByteArray} (invalid : ¬ bytes.IsValidUTF8) :
    selectBytes bytes = none := by
  simp [selectBytes, String.fromUTF8?, invalid]

theorem selectBytes_utf8 (text : String) :
    selectBytes text.toUTF8 = select text := by
  unfold selectBytes String.fromUTF8?
  rw [dite_eq_left (show text.toUTF8.IsValidUTF8 from text.isValidUTF8)]
  rfl

theorem selectBytes_iff {bytes : ByteArray} {body closure : String} :
    selectBytes bytes = some (body, closure) ↔
      ∃ text : String, bytes = text.toUTF8 ∧ select text = some (body, closure) := by
  constructor
  · intro ok
    by_cases valid : bytes.IsValidUTF8
    · exact ⟨String.fromUTF8 bytes valid, rfl, by
        unfold selectBytes String.fromUTF8? at ok
        rw [dite_eq_left valid] at ok
        exact ok⟩
    · rw [reject_invalid valid] at ok
      contradiction
  · rintro ⟨text, rfl, h⟩
    exact (selectBytes_utf8 text).trans h

theorem selectBytes_exact {bytes : ByteArray} {body closure : String}
    (ok : selectBytes bytes = some (body, closure)) :
    ∃ pre post : ByteArray,
      bytes = pre ++ body.toUTF8 ++ "\n".toUTF8 ++ closure.toUTF8 ++ post := by
  obtain ⟨text, rfl, found⟩ := selectBytes_iff.mp ok
  obtain ⟨pre, post, shape⟩ := select_exact found
  exact ⟨pre.toUTF8, post.toUTF8, congrArg String.toUTF8 shape⟩

end RegexRel.SourceMatch.Artifact
