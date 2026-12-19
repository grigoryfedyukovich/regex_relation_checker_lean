module

public import RegexRel.MatchRelB2MirEndpoint
public import RegexRel.RustParserComplete

@[expose] public section
namespace RegexRel.MatchRelB2MirSafety

open RegexSourceLanguage (Policy Form)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed)
open RustParserStream (Entry peek byteWidth)

def wordLimit : Nat := 2^64 - 1
def sliceLimit : Nat := 2^63 - 1

theorem scalar_count_bytes (chars : List Char) : chars.length ≤ byteWidth chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    have pos := c.utf8Size_pos
    simp only [List.length_cons, byteWidth]
    omega

theorem scalar_count_input (input : String) : input.toList.length ≤ input.utf8ByteSize := by
  simpa [RustParserStream.byte_width_exact] using scalar_count_bytes input.toList

/-- The single lookahead may add one even at EOF. An actual bump increments
    only after a successful read. A full valid Rust slice supplies the
    stated byte bound, independently of a subsequent Vec allocation. -/
theorem cursor_additions (input : String) (cursor : Nat)
    (position : cursor ≤ input.toList.length) (bytes : input.utf8ByteSize ≤ sliceLimit) :
    cursor + 1 ≤ wordLimit ∧
    (∀ entry, peek input cursor = some entry → cursor + 1 ≤ input.toList.length) := by
  have scalars := scalar_count_input input
  refine ⟨?_, ?_⟩
  · unfold sliceLimit at bytes
    unfold wordLimit
    omega
  · intro entry read
    exact (RustParserStream.bump_success input cursor entry read).2.1

/-- The byte addition after a successful char read is either the real byte
    width, or one for a one-byte delimiter. This covers atomic spans, group
    closing spans, group prefix, braced closing spans and errors. -/
theorem byte_additions (input : String) (cursor : Nat) (entry : Entry)
    (read : peek input cursor = some entry) (bytes : input.utf8ByteSize ≤ sliceLimit) :
    entry.offset + entry.character.utf8Size ≤ input.utf8ByteSize ∧
    entry.offset + 1 ≤ input.utf8ByteSize ∧
    entry.offset + entry.character.utf8Size ≤ wordLimit := by
  have observed := RustParserStream.bump_success input cursor entry read
  have endpoint := RustParserStream.offset_bounded input (cursor + 1)
  rw [observed.2.2.2.1] at endpoint
  have pos := entry.character.utf8Size_pos
  refine ⟨endpoint, by omega, endpoint.trans (bytes.trans ?_)⟩
  decide

theorem repeat_width (policy : Policy) (input : String) (cursor : Nat) (out : RustParserRepeat.Bounds)
    (counted : policy.maxRepeat ≤ wordLimit)
    (h : RustParserRepeat.quantifier policy input cursor = .ok (some out)) :
    out.lo ≤ wordLimit ∧
    (∀ hi, out.hi = some hi → out.lo ≤ hi ∧ hi ≤ wordLimit) ∧
    (out.explicit = true → out.hi.getD out.lo ≤ policy.maxRepeat) := by
  have sizes := RustParserRepeat.quantifier_word_bounds policy input cursor wordLimit out (by decide) counted h
  have agreement := RustParserRepeat.quantifier_bounds policy input cursor out h
  exact ⟨sizes.1, fun hi present => ⟨agreement.1 hi present, sizes.2 hi present⟩, agreement.2⟩

/-- These are obligations at the AST boundary of the extracted parser. The
    successful run supplies every span and all tagged bounds recursively. -/
theorem parser_ast_width (policy : Policy) (input : String) (tree : Parsed)
    (word : policy.wordMax = wordLimit) (counted : policy.maxRepeat ≤ wordLimit)
    (bytes : input.utf8ByteSize ≤ sliceLimit)
    (parsed : MatchRelB2MirEndpoint.inner policy input = .ok tree) :
    tree.next = input.toList.length ∧ RustNfaCompile.SourceAdmissible wordLimit tree.expr ∧
    ∀ node ∈ RustSourceCandidates.subexprs tree.expr,
      node.span.start ≤ node.span.stop ∧ node.span.stop ≤ wordLimit := by
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
    MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
    MatchRelB2MirParseRefine.captured_inner] at parsed
  have check := (ParserSites.parse_ok policy input tree).mp parsed
  have inv := RustParserSound.successful_parse_invariants policy input tree
    (by rw [word]; decide) (by rw [word]; exact counted) check
  refine ⟨inv.1, (by simpa only [word] using inv.2.2.1), ?_⟩
  intro node member
  have s := inv.2.1 node member
  exact ⟨s.1, s.2.1.trans (bytes.trans (by decide))⟩

/-- A chain of live recursive group callers has strictly increasing opening
    character indices, since each consumes its opening parenthesis before
    calling parse_alt. Four grammar methods are live per pending group.
    At most four more are live at the current level. -/
theorem live_group_depth (openings : List Nat) (input : String)
    (ordered : openings.Pairwise (· < ·))
    (inRange : ∀ i ∈ openings, i < input.toList.length) :
    openings.length ≤ input.utf8ByteSize ∧
    4 * (openings.length + 1) ≤ 4 * (input.utf8ByteSize + 1) := by
  have unique := ordered.imp Nat.ne_of_lt
  have subset : openings.toFinset ⊆ Finset.range input.toList.length := by
    intro i present
    exact Finset.mem_range.mpr (inRange i (List.mem_toFinset.mp present))
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique, Finset.card_range] at count
  have depth := count.trans (scalar_count_input input)
  exact ⟨depth, by omega⟩

theorem closed_group_depth (openings closings : List Nat) (input : String)
    (distinct : (openings ++ closings).Nodup) (matched : openings.length = closings.length)
    (inRange : ∀ i ∈ openings ++ closings, i < input.toList.length) :
    2 * openings.length ≤ input.utf8ByteSize := by
  have subset : (openings ++ closings).toFinset ⊆ Finset.range input.toList.length := by
    intro i present
    exact Finset.mem_range.mpr (inRange i (List.mem_toFinset.mp present))
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup distinct, Finset.card_range, List.length_append, ← matched] at count
  have fits := scalar_count_input input
  omega

/-- Vec's contiguous layout must fit isize bytes. Capacity choice,
    allocator availability and native frames are independent requirements. -/
def charIndexLayout (input : String) (stride : Nat) : Prop :=
  input.toList.length * stride ≤ sliceLimit

theorem char_index_limit_for_sixteen (input : String) :
    charIndexLayout input 16 ↔ input.toList.length ≤ 2^59 - 1 := by
  unfold charIndexLayout sliceLimit
  omega

theorem ast_vector_layout (children stride maximum : Nat)
    (range : maximum ≤ sliceLimit / stride)
    (count : children ≤ maximum) : children * stride ≤ sliceLimit := by
  exact (Nat.mul_le_mul_right stride (count.trans range)).trans (Nat.div_mul_le_self _ _)


end RegexRel.MatchRelB2MirSafety
