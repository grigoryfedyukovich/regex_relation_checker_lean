module

public import RegexRel.MatchRelA4JsonCapacity
public import RegexRel.MatchRelG3CliControlRender

/-! `patch_json_number` in cli.mir, lines 18819–19046.
The interpreted str::find service scans byte offsets in increasing order.
This specifies a first occurrence even on malformed drafts with duplicates.
The u128 format arguments use the numeric writer. Bounds on the four
Display arguments and the two usize additions are proved separately.
-/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchJSON (Text lit marker dec sum clear)
open MatchCLI (Reply utf)
open MatchBytes (Hit probe probe_iff candidates candidate replaceRange)
open MatchRelA4JsonCapacity (reportLead suffix intermediate)
open MatchRelA4CliJson (pinnedJson)
open MatchRelA4Numeric (numericBytes numeric_bytes_exact)
open MatchRelF3 (jsonDraft)
open MatchRelG3CliControl (RunError)

def scan (x p : ByteArray) : Nat → Option Nat
  | 0 => none
  | n + 1 => match scan x p n with
    | some i => some i
    | none => if probe x p n then some n else none

theorem scan_miss (x p : ByteArray) (n : Nat) :
    scan x p n = none ↔ ∀ j, j < n → ¬ Hit x p j := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    cases prev : scan x p n with
    | none =>
      have clean := ih.mp prev
      simp only
      constructor
      · intro no j bound h
        by_cases last : j = n
        · subst j
          simp [(probe_iff ..).mpr h] at no
        · exact clean j (by omega) h
      · intro clear
        simp [(MatchBytes.probe_false ..).mpr (clear n (by omega))]
    | some i =>
      constructor
      · intro h
        contradiction
      · intro clean
        have miss := ih.mpr (fun j hj => clean j (by omega))
        rw [prev] at miss
        contradiction

theorem scan_hit (x p : ByteArray) (n i : Nat) :
    scan x p n = some i ↔ i < n ∧ Hit x p i ∧ ∀ j, Hit x p j → i ≤ j := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    cases prev : scan x p n with
    | none =>
      have clean := (scan_miss ..).mp prev
      simp only
      constructor
      · split
        · rename_i found
          intro eq
          cases eq
          exact ⟨Nat.lt_succ_self _, (probe_iff ..).mp found, fun j hj => Nat.le_of_not_gt (fun h => clean j h hj)⟩
        · intro h
          contradiction
      · rintro ⟨lt,hit,_⟩
        have ge := Nat.le_of_not_gt (fun h => clean i h hit)
        have : i = n := by omega
        subst i
        exact ite_eq_left ((probe_iff ..).mpr hit)
    | some k =>
      constructor
      · intro eq
        cases eq
        obtain ⟨lt,h⟩ := ih.mp prev
        exact ⟨by omega,h⟩
      · rintro ⟨lt,hit,least⟩
        by_cases early : i < n
        · exact prev.symm.trans (ih.mpr ⟨early,hit,least⟩)
        · have miss := (scan_miss x p n).mpr (fun j hj h => by have := least j h; omega)
          rw [prev] at miss
          contradiction

def find (x p : ByteArray) : Option Nat := scan x p (candidates x p)

theorem find_first (x p : ByteArray) (i : Nat) :
    find x p = some i ↔ Hit x p i ∧ ∀ j, Hit x p j → i ≤ j := by
  rw [find, scan_hit, candidate]
  exact ⟨And.right, fun h => ⟨h.1.1,h⟩⟩

theorem find_miss (x p : ByteArray) :
    find x p = none ↔ ∀ i, ¬ Hit x p i := by
  rw [find, scan_miss]
  exact ⟨fun h i hit => h i ((candidate ..).mpr hit.1) hit, fun h i _ => h i⟩

theorem find_checked_end {x p : ByteArray} {i : Nat}
    (fits : x.size < 2^64) (found : find x p = some i) : i + p.size < 2^64 :=
  Nat.lt_of_le_of_lt ((find_first ..).mp found).1.1 fits

theorem utf_eq (xs : Text) : utf xs = xs.utf8Encode := by
  rw [utf, String.toByteArray_ofList]

theorem utf_append (xs ys : Text) : utf (xs ++ ys) = utf xs ++ utf ys := by
  rw [utf_eq, List.utf8Encode_append, utf_eq, utf_eq]

theorem find_split (head p tail : Text) (ne : p ≠ []) (clean : clear p head = true) :
    find (utf (head ++ (p ++ tail))) (utf p) = some (utf head).size := by
  rw [utf_eq, utf_eq, utf_eq, find_first]
  exact MatchRelA4JsonCapacity.first_marker_hit head p tail ne clean

theorem range_split (head p r tail : Text) (ne : p ≠ []) :
    replaceRange (utf (head ++ (p ++ tail))) (utf r) (utf head).size
        ((utf head).size + (utf p).size) = some (utf (head ++ (r ++ tail))) := by
  simp only [utf_eq, MatchBytes.range_some]
  refine ⟨MatchRelA4JsonCapacity.split_marker_range head p tail ne,
    ByteArray.isValidUTF8_utf8Encode, ?_⟩
  rw [List.utf8Encode_append, List.utf8Encode_append, List.utf8Encode_append,
      List.utf8Encode_append]
  exact (MatchJSON.splice_eq ..).symm

abbrev Result := Option (Except RunError ByteArray)

/-- Only the two ASCII field names from run bb97 and bb100 reach Debug. -/
def missing (field : String) : RunError :=
  ⟨3, lit ("internal error while finalizing JSON timing field \"" ++ field ++ "\"")⟩

def formatArg (field : String) (n : Nat) : ByteArray :=
  utf ('"' :: (lit field ++ ['"', ':', ' '] ++ numericBytes n))

theorem format_arg (field : String) (n : Nat) :
    formatArg field n = utf (marker (lit field) ++ dec n) := by
  rw [formatArg, numeric_bytes_exact]
  rfl

/-- The library checks the boundaries. The Rust add assertion is discharged
on addressable inputs by find_checked_end. -/
def edit (field : String) (old new : Nat) (x : ByteArray) : Result :=
  let p := formatArg field old
  let r := formatArg field new
  match find x p with
  | none => some (.error (missing field))
  | some i => (replaceRange x r i (i + p.size)).map Except.ok

theorem edit_missing (field : String) (old new : Nat) (x : ByteArray) :
    edit field old new x = some (.error (missing field)) ↔
      ∀ i, ¬ Hit x (formatArg field old) i := by
  rw [← find_miss]
  simp only [edit]
  cases find x (formatArg field old) with
  | none => exact iff_of_true rfl rfl
  | some i => simp

theorem edit_split (field : String) (old new : Nat) (head tail : Text)
    (clean : clear (marker (lit field)) head = true) :
    edit field old new (utf (head ++ ((marker (lit field) ++ dec old) ++ tail))) =
      some (.ok (utf (head ++ ((marker (lit field) ++ dec new) ++ tail)))) := by
  have ne : marker (lit field) ++ dec old ≠ [] := by simp [marker]
  simp only [edit, format_arg, find_split head _ tail ne (MatchJSON.clear_extend clean _)]
  rw [range_split _ _ _ _ ne]
  rfl

theorem edit_rendering (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (r : Reply) (old new : Nat) :
    edit pinnedJson.renderingKey old new (utf (jsonDraft b m r old)) =
      some (.ok (utf (intermediate b m r old new))) :=
  edit_split _ _ _ (reportLead b m r).text
    (MatchJSON.gap ++ ((marker MatchJSON.total ++ dec (sum (MatchText.metrics r).2.1 old)) ++
      suffix b m r)) (reportLead b m r).safe.1

theorem edit_total (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (r : Reply) (old new : Nat) :
    edit pinnedJson.totalKey (sum (MatchText.metrics r).2.1 old) (sum (MatchText.metrics r).2.1 new)
        (utf (intermediate b m r old new)) = some (.ok (utf (jsonDraft b m r new))) := by
  simp only [intermediate, jsonDraft, MatchJSON.separate_total]
  exact edit_split _ _ _ _ (suffix b m r) (MatchJSON.safe_to_total (reportLead b m r) new)

end RegexRel.SourceMatch.JsonOut
