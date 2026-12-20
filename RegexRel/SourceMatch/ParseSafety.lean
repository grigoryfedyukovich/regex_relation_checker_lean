module

public import RegexRel.SourceMatch.ParseCursor
public import RegexRel.SourceMatch.ParseFuel

/-!
# Word sizes, vector growth and stack needs of the grammar

The input-dependent condition below bounds layout, independently of
allocator availability. Frame and service bytes are explicit parameters.
An alternate allocator, stride or capacity growth requires its own bound.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (Address fullAlt)
open MatchRelB2MirCaptured (captured)
open MatchRelB2MirSyntaxBudget (treeSize forestSize)
open MatchRelB2MirSafety (sliceLimit)
open MatchRelC1NfaResource
open RustParserRecursive (nextChar Parsed Sequence)
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)

/-- Two target layout assumptions are a stride of 16 for (usize,char)
and at most 48 for Expr. The vector bound covers intermediate growth
requests up to the usual doubling policy, even on failing input. -/
structure Ready (s : String) : Prop where
  bytes : s.utf8ByteSize ≤ sliceLimit
  expressions : FitsLayout 48 (requestCeiling 4 (s.toList.length + 2))

theorem ready_iff (s : String) :
    Ready s ↔ s.utf8ByteSize ≤ sliceLimit ∧ s.toList.length ≤ (2^63 - 1) / 96 - 1 := by
  constructor
  · intro h
    have limit := h.expressions
    unfold FitsLayout requestCeiling at limit
    exact ⟨h.bytes, by omega⟩
  · rintro ⟨bytes, limit⟩
    refine ⟨bytes, ?_⟩
    unfold FitsLayout requestCeiling
    omega

theorem Ready.index {s : String} (h : Ready s) : IndexReady s := by
  refine ⟨h.bytes, ?_⟩
  have bound : FitsLayout 48 (requestCeiling 4 s.toList.length) :=
    layout_mono (request_ceiling_mono (by omega)) h.expressions
  exact (Nat.mul_le_mul_right _ (by decide : 16 ≤ 48)).trans_lt bound

theorem Ready.vector {s : String} (h : Ready s) {n : Nat} (live : n ≤ s.toList.length + 2) :
    FitsLayout 48 (requestCeiling 4 n) ∧ FitsLayout 48 n ∧ FitsWord n := by
  have growth := layout_mono (request_ceiling_mono live) h.expressions
  have exactSize := layout_mono (exact_request_le_ceiling 4 n) growth
  exact ⟨growth, exactSize, layout_capacity_word (by decide) exactSize⟩

theorem Ready.push {s : String} (h : Ready s) {old proposed : Nat}
    (room : old + 1 ≤ s.toList.length + 2)
    (policy : proposed ≤ max 4 (max (old + 1) (2 * old))) :
    FitsLayout 48 proposed ∧ FitsWord (2 * old) ∧ FitsWord (old + 1) := by
  have fits := (h.vector (show old ≤ s.toList.length + 2 by omega)).2.1
  exact ⟨layout_mono (push_request_le_ceiling room policy) h.expressions,
    push_arithmetic (by decide) fits le_rfl⟩

/-- Concat pushes after reading a whole piece, while alternation can
push a first (possibly empty) branch before seeing a delimiter. -/
structure Progress (s : String) (start cursor extra count : Nat) : Prop where
  ordered : start ≤ cursor
  inside : cursor ≤ s.toList.length
  credit : count ≤ cursor - start + extra
  first : extra ≤ 1

theorem begin_concat {s : String} {i : Nat} (pos : i ≤ s.toList.length) :
    Progress s i i 0 0 := ⟨le_rfl, pos, by omega, by decide⟩

theorem first_branch {p : Policy} {s : String} {fuel i : Nat} {x : Sequence}
    (pos : i ≤ s.toList.length) (cat : (ParserSites.layer p s fuel).cat i = .ok x) :
    Progress s i x.next 1 1 := by
  obtain ⟨forward, inside⟩ := after_concat pos cat
  exact ⟨forward, inside, by omega, le_rfl⟩

theorem concat_push {p : Policy} {s : String} {fuel start i n : Nat} {x : Parsed}
    {body : Expr} {next : Nat} (prior : Progress s start i 0 n)
    (atom : (ParserSites.layer p s fuel).leaf i = .ok x)
    (piece : ParserSites.repeatAt p s x.expr x.next = .ok (body, next)) :
    Progress s start next 0 (n + 1) := by
  obtain ⟨forward, inside⟩ := after_piece atom piece
  obtain ⟨order, _, credit, first⟩ := prior
  exact ⟨order.trans forward.le, inside, by omega, first⟩

theorem branch_push {p : Policy} {s : String} {fuel start i n : Nat} {x : Sequence}
    (prior : Progress s start i 1 n) (bar : nextChar s i = some '|')
    (cat : (ParserSites.layer p s fuel).cat (i + 1) = .ok x) :
    Progress s start x.next 1 (n + 1) := by
  obtain ⟨forward, inside⟩ := after_concat (after_read bar) cat
  obtain ⟨order, _, credit, first⟩ := prior
  exact ⟨by omega, inside, by omega, first⟩

theorem Progress.room {s : String} {start cursor extra count : Nat}
    (progress : Progress s start cursor extra count) : count ≤ s.toList.length + 1 := by
  obtain ⟨_, _, _, _⟩ := progress
  omega

theorem Progress.layout {s : String} {start cursor extra count : Nat}
    (progress : Progress s start cursor extra count) (h : Ready s) :
    FitsLayout 48 (requestCeiling 4 count) ∧ FitsLayout 48 count ∧ FitsWord count :=
  h.vector (progress.room.trans (by omega))

/-- The two singleton Vec::pop().expect sites. -/
theorem pop_one (xs : List Expr) (one : xs.length = 1) :
    ∃ x, xs.getLast? = some x ∧ xs.dropLast = [] ∧ xs = [x] := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
  exact ⟨x, rfl, rfl, rfl⟩

/-- A guard reading the same character before a peek or bump establishes
the Some precondition for the opening brace, group prefix, hyphen and
second quantifier expect sites. -/
theorem guarded_expect {s : String} {i : Nat} {c : Char} (ready : Ready s)
    (guard : nextChar s i = some c) :
    ∃ entry, entry.character = c ∧ atWord s (.ofNat 64 i) = some entry ∧
      bumpWord s (.ofNat 64 i) = (some entry, .ofNat 64 i + 1) ∧
      Graph.Cell 16 s.toList.length i := by
  have inside := after_read guard
  obtain ⟨entry, seen, same⟩ := Option.map_eq_some_iff.mp guard
  have peeked := (lookup s i (position s i ready.index (by omega)).1).trans seen
  exact ⟨entry, same, peeked, by rw [bumpWord, peeked]; rfl, (read_cell _ _ ready.index _ seen).1⟩

/-- The tree is budgeted *before* complete-input and anchor checks. This
also bounds the tree dropped on either of those error paths. -/
theorem before_checks (a : Address) (cfg : NativeConfig) (s : String) (x : Parsed)
    (result : fullAlt a (captured.new s cfg.policy) = .ok x) :
    x.next ≤ s.toList.length ∧ (nextChar s x.next = none ∨ nextChar s x.next = some ')') ∧
    (treeSize x.expr).nodes ≤ s.toList.length + 2 := by
  let fuel := 6 * (s.toList.length + 1)
  change (MatchRelB2MirEndpoint.layer a cfg.policy s fuel).alt 0 = .ok x at result
  rw [layer_exact] at result
  have raw := (ParserSites.layer_eq cfg.policy s fuel).2.2.2 0
  rw [result] at raw
  have progress := (RustParserRecursive.phases_progress cfg.policy s fuel).2.2.2 0 x
    (Nat.zero_le _) raw.symm
  have cost := (MatchRelB2MirSyntaxBudget.phase_budget cfg.policy s fuel).2.2.2 0 x
    (Nat.zero_le _) raw.symm
  exact ⟨progress.2.1, progress.2.2, cost.1.trans (by have endIn := progress.2.1; omega)⟩

theorem positive_nodes (e : Expr) : 1 ≤ (treeSize e).nodes := by
  cases e <;> simp [treeSize]

theorem children_count (xs : List Expr) : xs.length ≤ (forestSize xs).nodes := by
  induction xs with
  | nil => simp [forestSize]
  | cons x xs ih =>
    have pos := positive_nodes x
    simp only [List.length_cons, forestSize]
    omega

theorem anchor_access {s : String} {a : Address} {cfg : NativeConfig} {parts : List Expr}
    {span : RustAstAdapter.Span} {stop i : Nat} (ready : Ready s)
    (result : fullAlt a (captured.new s cfg.policy) = .ok ⟨.concat parts span, stop⟩)
    (inside : i < parts.length) :
    Graph.Cell 48 parts.length i ∧ i + 1 < 2^64 := by
  have bound := (before_checks _ _ _ _ result).2.2
  simp only [treeSize] at bound
  have count := children_count parts
  have layout := ready.vector (show parts.length ≤ s.toList.length + 2 by omega)
  exact ⟨Graph.cell (by decide) layout.2.1 inside, (Nat.succ_le_of_lt inside).trans_lt layout.2.2⟩

/-- The count of pending group openings is bounded by the current cursor.
The bound only includes grammar frames. Callers and external services
reserve their own stack separately. -/
theorem opening_depth {s : String} {i pending : Nat}
    (depth : pending ≤ i) (opened : nextChar s i = some '(') :
    pending + 1 ≤ i + 1 ∧ i + 1 ≤ s.toList.length :=
  ⟨Nat.succ_le_succ depth, after_read opened⟩

def stackNeed (s : String) (frame service : Nat) : Nat :=
  service + 4 * (s.toList.length + 1) * frame

theorem grammar_stack {s : String} {depth i frames frame service available : Nat}
    (pending : depth ≤ i) (inside : i ≤ s.toList.length)
    (live : frames ≤ 4 * (depth + 1)) (reserved : stackNeed s frame service ≤ available) :
    service + frames * frame ≤ available := by
  apply le_trans _ reserved
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem tree_stack {s : String} {a : Address} {cfg : NativeConfig} {x : Parsed}
    {frames frame service available : Nat}
    (result : fullAlt a (captured.new s cfg.policy) = .ok x)
    (live : frames ≤ (treeSize x.expr).nodes) (reserved : stackNeed s frame service ≤ available) :
    service + frames * frame ≤ available := by
  have cost := (before_checks _ _ _ _ result).2.2
  apply le_trans _ reserved
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

end RegexRel.SourceMatch.Parse
