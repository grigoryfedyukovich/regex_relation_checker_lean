module

public import RegexRel.RustSourceScore
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Source-node collection and common candidate eligibility

Traversal is preorder over the actual n-ary source syntax. Collected targets
retain the first occurrence's original spans: canonical keys identify entries
but are not substituted for their stored source representatives. Equal keys
have equal saturated scores, so Rust's conditional replacement by a later
strictly larger same-key score cannot occur.

`commonCandidates` expects inputs already normalized by the source normalizer.
It collects the common proper keys meeting the score threshold, before any
ranking, count limit, or marker assignment. The list used to enumerate dictionary
keys is a reference representation; no HashMap iteration order is asserted.
The first-representative and eligibility theorems do not identify source nodes
with subtrees introduced by binary lowering.
-/

namespace RegexRel.RustSourceCandidates

open RustAstAdapter RustSourceKey RustSourceScore

/-- Source preorder, including the root and retaining every source span. -/
def subexprs : Expr → List Expr
  | .empty s => [.empty s]
  | .literal value s => [.literal value s]
  | .charSet set s => [.charSet set s]
  | .concat parts s => .concat parts s :: parts.flatMap subexprs
  | .alt branches s => .alt branches s :: branches.flatMap subexprs
  | .repeat body lo hi s => .repeat body lo hi s :: subexprs body
  | .anchorStart s => [.anchorStart s]
  | .anchorEnd s => [.anchorEnd s]

@[simp] theorem root_mem_subexprs (r : Expr) : r ∈ subexprs r := by
  cases r <;> simp [subexprs]

@[simp] theorem subexprs_head (r : Expr) : (subexprs r).head? = some r := by
  cases r <;> simp [subexprs]

theorem mem_subexprs_concat (r : Expr) (parts : List Expr) (s : Span) :
    r ∈ subexprs (.concat parts s) ↔
      r = .concat parts s ∨ ∃ child ∈ parts, r ∈ subexprs child := by
  simp [subexprs, List.mem_flatMap]

theorem mem_subexprs_alt (r : Expr) (branches : List Expr) (s : Span) :
    r ∈ subexprs (.alt branches s) ↔
      r = .alt branches s ∨ ∃ child ∈ branches, r ∈ subexprs child := by
  simp [subexprs, List.mem_flatMap]

theorem mem_subexprs_repeat (r body : Expr) (lo : Nat) (hi : Option Nat) (s : Span) :
    r ∈ subexprs (.repeat body lo hi s) ↔
      r = .repeat body lo hi s ∨ r ∈ subexprs body := by
  simp [subexprs]

/-- Find the first actual source node with the requested canonical key.
The fallback is unreachable when that key occurs in the supplied source list. -/
def firstRepresentative (nodes : List Expr) (canonical : Expr) : Expr :=
  (nodes.find? (fun r => decide (key r = canonical))).getD canonical

theorem firstRepresentative_find (nodes : List Expr) (canonical : Expr)
    (hkey : canonical ∈ nodes.map key) :
    ∃ r, nodes.find? (fun q => decide (key q = canonical)) = some r := by
  cases hfind : nodes.find? (fun q => decide (key q = canonical)) with
  | some r => exact ⟨r, rfl⟩
  | none =>
      obtain ⟨r, hr, hk⟩ := List.mem_map.mp hkey
      have hnone := List.find?_eq_none.mp hfind
      exact False.elim (hnone r hr (by simpa using hk))

theorem firstRepresentative_spec (nodes : List Expr) (canonical : Expr)
    (hkey : canonical ∈ nodes.map key) :
    firstRepresentative nodes canonical ∈ nodes ∧
      key (firstRepresentative nodes canonical) = canonical := by
  obtain ⟨r, hfind⟩ := firstRepresentative_find nodes canonical hkey
  have hr := List.mem_of_find?_eq_some hfind
  have hk : key r = canonical := of_decide_eq_true
    (List.find?_some (p := fun q : Expr => decide (key q = canonical)) hfind)
  simpa [firstRepresentative, hfind] using And.intro hr hk

/-- No earlier occurrence in the source preorder has the retained node's key. -/
theorem firstRepresentative_is_first (nodes : List Expr) (canonical : Expr)
    (hkey : canonical ∈ nodes.map key) :
    ∃ before after, nodes = before ++ firstRepresentative nodes canonical :: after ∧
      ∀ r ∈ before, key r ≠ canonical := by
  obtain ⟨r, hfind⟩ := firstRepresentative_find nodes canonical hkey
  obtain ⟨_, before, after, hnodes, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
  refine ⟨before, after, ?_, ?_⟩
  · simpa [firstRepresentative, hfind] using hnodes
  · intro q hq
    simpa using hbefore q hq

/-- One key entry with its first original representative. The key enumeration
order is separate from the eventual score/key ranking. -/
def collect (nodes : List Expr) : List Expr :=
  ((nodes.map key).dedup).map (firstRepresentative nodes)

theorem collect_keys (nodes : List Expr) :
    (collect nodes).map key = (nodes.map key).dedup := by
  unfold collect
  rw [List.map_map]
  calc
    ((nodes.map key).dedup).map (key ∘ firstRepresentative nodes) =
        ((nodes.map key).dedup).map (fun canonical => canonical) := by
      apply List.map_congr_left
      intro canonical hkey
      exact (firstRepresentative_spec nodes canonical (List.mem_dedup.mp hkey)).2
    _ = (nodes.map key).dedup := List.map_id' _

theorem collect_key_nodup (nodes : List Expr) : ((collect nodes).map key).Nodup := by
  rw [collect_keys]
  exact List.nodup_dedup _

/-- Membership records the chosen representative, not all span variants. -/
theorem collect_mem (nodes : List Expr) (r : Expr) :
    r ∈ collect nodes ↔ r ∈ nodes ∧ firstRepresentative nodes (key r) = r := by
  constructor
  · intro h
    obtain ⟨canonical, hkey, hr⟩ := List.mem_map.mp h
    have hs := firstRepresentative_spec nodes canonical (List.mem_dedup.mp hkey)
    subst r
    exact ⟨hs.1, by rw [hs.2]⟩
  · rintro ⟨hr, hfirst⟩
    apply List.mem_map.mpr
    exact ⟨key r, List.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), hfirst⟩

theorem collect_subset (nodes : List Expr) : collect nodes ⊆ nodes := by
  intro r hr
  exact ((collect_mem nodes r).mp hr).1

theorem collect_first (nodes : List Expr) {r : Expr} (hr : r ∈ collect nodes) :
    ∃ before after, nodes = before ++ r :: after ∧ ∀ q ∈ before, key q ≠ key r := by
  obtain ⟨hm, hfirst⟩ := (collect_mem nodes r).mp hr
  simpa only [hfirst] using
    firstRepresentative_is_first nodes (key r) (List.mem_map.mpr ⟨r, hm, rfl⟩)

/-- Collection loses no structural key, although it keeps only one span-bearing
representative for repeated occurrences of that key. -/
theorem collect_key_complete (nodes : List Expr) (r : Expr) (hr : r ∈ nodes) :
    ∃ representative ∈ collect nodes, key representative = key r := by
  have hk : key r ∈ (collect nodes).map key := by
    rw [collect_keys]
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact List.mem_map.mp hk

/-- The `collect_subexprs` same-key score-update branch is unreachable: the
first stored occurrence and any later same-key node have identical scores. -/
theorem later_same_key_not_larger (scoreCap : Nat) (nodes : List Expr)
    (canonical stored incoming : Expr)
    (hfind : nodes.find? (fun r => decide (key r = canonical)) = some stored)
    (hincoming : key incoming = canonical) :
    ¬ exprSize scoreCap stored < exprSize scoreCap incoming := by
  have hstored : key stored = canonical := of_decide_eq_true
    (List.find?_some (p := fun q : Expr => decide (key q = canonical)) hfind)
  rw [exprSize_key_eq scoreCap (hstored.trans hincoming.symm)]
  exact Nat.lt_irrefl _

/-- Shared keys meeting the minimum size, before sorting and root exclusion.
Rust builds this collection before its descending-score/key sort. -/
def sharedCandidates (scoreCap : Nat) (left right : Expr) : List Expr :=
  (collect (subexprs left)).filter (fun r =>
    (subexprs right).any (fun q => sameKey r q) && decide (3 ≤ exprSize scoreCap r))

/-- Exclude either input's root key while preserving all stored source metadata. -/
def rootAllowed (left right r : Expr) : Bool :=
  decide (key r ≠ key left) && decide (key r ≠ key right)

theorem rootAllowed_iff (left right r : Expr) :
    rootAllowed left right r = true ↔ key r ≠ key left ∧ key r ≠ key right := by
  simp [rootAllowed]

/-- Unranked common proper candidates. Sorting and filtering can later be
related without changing the chosen first source representative. -/
def commonCandidates (scoreCap : Nat) (left right : Expr) : List Expr :=
  (sharedCandidates scoreCap left right).filter (rootAllowed left right)

theorem sharedCandidates_mem (scoreCap : Nat) (left right r : Expr) :
    r ∈ sharedCandidates scoreCap left right ↔
      r ∈ collect (subexprs left) ∧
      (∃ q ∈ subexprs right, key r = key q) ∧ 3 ≤ exprSize scoreCap r := by
  simp [sharedCandidates, List.any_eq_true, sameKey_iff]

theorem sharedCandidates_key_nodup (scoreCap : Nat) (left right : Expr) :
    ((sharedCandidates scoreCap left right).map key).Nodup := by
  exact List.Nodup.sublist (List.Sublist.map key List.filter_sublist)
    (collect_key_nodup (subexprs left))

theorem commonCandidates_key_nodup (scoreCap : Nat) (left right : Expr) :
    ((commonCandidates scoreCap left right).map key).Nodup := by
  exact List.Nodup.sublist (List.Sublist.map key List.filter_sublist)
    (sharedCandidates_key_nodup scoreCap left right)

/-- Exact representative membership before count-limited selection. -/
theorem commonCandidates_mem (scoreCap : Nat) (left right r : Expr) :
    r ∈ commonCandidates scoreCap left right ↔
      r ∈ collect (subexprs left) ∧
      (∃ q ∈ subexprs right, key r = key q) ∧ 3 ≤ exprSize scoreCap r ∧
      key r ≠ key left ∧ key r ≠ key right := by
  simp only [commonCandidates, List.mem_filter, sharedCandidates_mem, rootAllowed_iff]
  tauto

/-- Independent node-level eligibility, without a choice of representative. -/
def Eligible (scoreCap : Nat) (left right r : Expr) : Prop :=
  r ∈ subexprs left ∧
    (∃ q ∈ subexprs right, key r = key q) ∧ 3 ≤ exprSize scoreCap r ∧
    key r ≠ key left ∧ key r ≠ key right

theorem commonCandidates_eligible (scoreCap : Nat) (left right : Expr)
    {r : Expr} (h : r ∈ commonCandidates scoreCap left right) :
    Eligible scoreCap left right r := by
  obtain ⟨hc, hright, hsize, hleftRoot, hrightRoot⟩ :=
    (commonCandidates_mem scoreCap left right r).mp h
  exact ⟨collect_subset (subexprs left) hc, hright, hsize, hleftRoot, hrightRoot⟩

theorem commonCandidates_mem_iff (scoreCap : Nat) (left right r : Expr) :
    r ∈ commonCandidates scoreCap left right ↔
      Eligible scoreCap left right r ∧ firstRepresentative (subexprs left) (key r) = r := by
  simp only [commonCandidates_mem, collect_mem, Eligible]
  tauto

/-- Every selected representative is the first actual left source occurrence
of its structural key; its original spans have not been canonicalized. -/
theorem commonCandidates_first (scoreCap : Nat) (left right : Expr)
    {r : Expr} (h : r ∈ commonCandidates scoreCap left right) :
    ∃ before after, subexprs left = before ++ r :: after ∧
      ∀ q ∈ before, key q ≠ key r :=
  collect_first (subexprs left) ((commonCandidates_mem scoreCap left right r).mp h).1

/-- Completeness is up to canonical keys: repeated source spans intentionally
share the first stored representative. No count capacity has yet been applied. -/
theorem commonCandidates_key_complete (scoreCap : Nat) (left right r : Expr)
    (h : Eligible scoreCap left right r) :
    ∃ representative ∈ commonCandidates scoreCap left right, key representative = key r := by
  obtain ⟨hleft, hright, hsize, hleftRoot, hrightRoot⟩ := h
  obtain ⟨representative, hm, hk⟩ := collect_key_complete (subexprs left) r hleft
  refine ⟨representative, (commonCandidates_mem scoreCap left right representative).mpr ?_, hk⟩
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · simpa only [hk] using hright
  · rw [exprSize_key_eq scoreCap hk]
    exact hsize
  · simpa only [hk] using hleftRoot
  · simpa only [hk] using hrightRoot

/-- The computed key set is exactly the independently eligible source keys. -/
theorem commonCandidates_key_iff (scoreCap : Nat) (left right canonical : Expr) :
    canonical ∈ (commonCandidates scoreCap left right).map key ↔
      ∃ r, Eligible scoreCap left right r ∧ key r = canonical := by
  constructor
  · intro h
    obtain ⟨r, hr, hk⟩ := List.mem_map.mp h
    exact ⟨r, commonCandidates_eligible scoreCap left right hr, hk⟩
  · rintro ⟨r, heligible, hk⟩
    obtain ⟨representative, hr, hrep⟩ :=
      commonCandidates_key_complete scoreCap left right r heligible
    exact List.mem_map.mpr ⟨representative, hr, hrep.trans hk⟩

namespace Examples

def firstOccurrence : Expr := .repeat (.empty ⟨1, 2⟩) 2 (some 3) ⟨0, 4⟩
def laterOccurrence : Expr := .repeat (.empty ⟨9, 10⟩) 2 (some 3) ⟨8, 12⟩

theorem repeated_key : key laterOccurrence = key firstOccurrence := by
  simp [laterOccurrence, firstOccurrence, key, zeroSpans]

/-- Both current and descendant spans are retained from the first node. -/
theorem keeps_first_actual_source :
    collect [firstOccurrence, laterOccurrence] = [firstOccurrence] := by
  simp [collect, repeated_key, firstRepresentative]

theorem keeps_first_root_span :
    (firstRepresentative [firstOccurrence, laterOccurrence] (key firstOccurrence)).span =
      ⟨0, 4⟩ := by
  simp [firstRepresentative, firstOccurrence, Expr.span]

end Examples

end RegexRel.RustSourceCandidates
