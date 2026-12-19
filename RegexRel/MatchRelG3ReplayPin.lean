module

public import RegexRel.MatchSource
public import RegexRel.SliceBundle

@[expose] public section
namespace RegexRel.MatchRelG3ReplayPin

open MatchSource (Site slice agrees checkedSites checked_sites checked_line slice_present)
open MatchSource (startStepSite membershipSite closureSite)

def intervalFields : Site := ⟨3, [
  "#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize)]",
  "pub struct Interval {",
  "    pub start: u32,",
  "    pub end: u32,",
  "}"]⟩

def intervalConstructor : Site := ⟨9, [
  "impl Interval {",
  "    pub fn new(start: u32, end: u32) -> Self {",
  "        debug_assert!(start <= end);",
  "        Self { start, end }",
  "    }"]⟩

def charsetFields : Site := ⟨20, [
  "#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize)]",
  "pub struct CharSet {",
  "    intervals: Vec<Interval>,",
  "}"]⟩

def normalizeIntervals : Site := ⟨52, [
  "    pub(crate) fn from_u32_intervals(mut intervals: Vec<Interval>) -> Self {",
  "        intervals.sort_by_key(|interval| (interval.start, interval.end));",
  "        let mut merged: Vec<Interval> = Vec::with_capacity(intervals.len());",
  "        for interval in intervals {",
  "            if let Some(last) = merged.last_mut() {",
  "                if interval.start <= last.end.saturating_add(1) {",
  "                    last.end = last.end.max(interval.end);",
  "                    continue;",
  "                }",
  "            }",
  "            merged.push(interval);",
  "        }",
  "        Self { intervals: merged }",
  "    }"]⟩

def lookupSite : Site := ⟨99, [
  "    pub fn contains(&self, ch: char) -> bool {",
  "        let value = ch as u32;",
  "        let insertion = self",
  "            .intervals",
  "            .partition_point(|interval| interval.start <= value);",
  "        insertion > 0 && self.intervals[insertion - 1].end >= value",
  "    }"]⟩

def graphFields : Site := ⟨3, [
  "#[derive(Clone, Debug)]",
  "pub struct Transition {",
  "    pub set: CharSet,",
  "    pub target: usize,",
  "}",
  "",
  "#[derive(Clone, Debug, Default)]",
  "pub struct State {",
  "    pub epsilon: Vec<usize>,",
  "    pub transitions: Vec<Transition>,",
  "}",
  "",
  "#[derive(Clone, Debug)]",
  "pub struct Nfa {",
  "    pub states: Vec<State>,",
  "    pub start: usize,",
  "    pub accept: usize,",
  "}"]⟩

def charsetSites : List Site :=
  [intervalFields, intervalConstructor, charsetFields, normalizeIntervals, lookupSite]

def graphSites : List Site :=
  [graphFields, startStepSite, membershipSite, closureSite]

/-- Byte-exact guarded Rust lines, using only the two source files.
Acceptance provides a drift check and has no execution semantics. -/
def guarded (charset nfa : List String) : Bool :=
  checkedSites charsetSites charset && checkedSites graphSites nfa

theorem guarded_sites {charset nfa : List String} :
    guarded charset nfa = true ↔
      (∀ s ∈ charsetSites, slice s charset = s.lines) ∧
      (∀ s ∈ graphSites, slice s nfa = s.lines) := by
  rw [guarded, Bool.and_eq_true, checked_sites, checked_sites]

private theorem checked_rejects_replacement {sites : List Site} {text : List String}
    (ok : checkedSites sites text = true) {s : Site} (included : s ∈ sites)
    {i : Nat} (hi : i < s.lines.length) {newLine : String} (different : some newLine ≠ s.lines[i]?) :
    checkedSites sites (text.set (s.offset + i) newLine) = false := by
  have same := (checked_sites ..).mp ok s included
  have present := slice_present ((MatchSource.slice_exact ..).mpr same) (by omega)
  have inBounds : s.offset + i < text.length := by omega
  cases accepted : checkedSites sites (text.set (s.offset + i) newLine) with
  | false => rfl
  | true =>
    have hit := (checked_sites ..).mp accepted s included
    have row := checked_line ((MatchSource.slice_exact ..).mpr hit) i hi
    rw [List.getElem?_set_self inBounds] at row
    exact False.elim (different row)

theorem changed_charset_line {charset nfa : List String} (ok : guarded charset nfa = true)
    {s : Site} (included : s ∈ charsetSites) {i : Nat} (hi : i < s.lines.length)
    {newLine : String} (different : some newLine ≠ s.lines[i]?) :
    guarded (charset.set (s.offset + i) newLine) nfa = false := by
  have charsetOK := (Bool.and_eq_true_iff.mp ok).1
  simp [guarded, checked_rejects_replacement charsetOK included hi different]

theorem changed_graph_line {charset nfa : List String} (ok : guarded charset nfa = true)
    {s : Site} (included : s ∈ graphSites) {i : Nat} (hi : i < s.lines.length)
    {newLine : String} (different : some newLine ≠ s.lines[i]?) :
    guarded charset (nfa.set (s.offset + i) newLine) = false := by
  have graphOK := (Bool.and_eq_true_iff.mp ok).2
  simp [guarded, checked_rejects_replacement graphOK included hi different]

theorem lookup_and_replay_lines {charset nfa : List String} (ok : guarded charset nfa = true) :
    charset[103]? = some "            .partition_point(|interval| interval.start <= value);" ∧
    charset[104]? = some "        insertion > 0 && self.intervals[insertion - 1].end >= value" ∧
    nfa[110]? = some "            if subset.is_empty() {" ∧
    nfa[111]? = some "                return false;" ∧
    nfa[114]? = some "        self.is_accepting(&subset)" := by
  obtain ⟨cs, ns⟩ := guarded_sites.mp ok
  have lookup := checked_line ((MatchSource.slice_exact ..).mpr (cs lookupSite (by simp [charsetSites])))
  have replay := checked_line ((MatchSource.slice_exact ..).mpr (ns membershipSite (by simp [graphSites])))
  exact ⟨lookup 4 (by decide), lookup 5 (by decide),
    replay 4 (by decide), replay 5 (by decide), replay 8 (by decide)⟩

end RegexRel.MatchRelG3ReplayPin
