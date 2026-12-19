module

public import RegexRel.ParserSites
public import RegexRel.RustParserSound

@[expose] public section
namespace RegexRel.MatchRelB2MirFaultSpans

open ParserSites
open MatchCLI (Location Rejection locationOf place)
open RegexSourceLanguage (Policy ClassItem ClassToken Escape)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed Sequence nextChar leafNode escapeNode)
open RustParserStream (peek sourceSpan)
open RustParserLeaves (Failure)
open RustParserAnchors (AnchorError checkPart nested validateAnchors)
open RustSourceCandidates (subexprs)

def SourceLocation (input : String) (location : Location) : Prop :=
  (⟨location.start⟩ : String.Pos.Raw).IsValid input ∧
    (⟨location.stop⟩ : String.Pos.Raw).IsValid input

theorem source_location (input : String) (start stop : Nat) :
    SourceLocation input (place (sourceSpan input start stop)) :=
  ⟨RustParserStream.offset_boundary input start, RustParserStream.offset_boundary input stop⟩

theorem location_bounds (input : String) (location : Location) (source : SourceLocation input location) :
    location.start ≤ input.utf8ByteSize ∧ location.stop ≤ input.utf8ByteSize :=
  ⟨String.Pos.Raw.le_iff.mp source.1.le_rawEndPos, String.Pos.Raw.le_iff.mp source.2.le_rawEndPos⟩

def OnError {ε α : Type} (e : Except ε α) (valid : ε → Prop) : Prop :=
  ∀ f, e = .error f → valid f

private theorem on_ok {ε α : Type} (a : α) (valid : ε → Prop) : OnError (.ok a) valid := by
  intro f h
  cases h

private theorem on_err {ε α : Type} (f : ε) {valid : ε → Prop} (known : valid f) :
    OnError (.error (α := α) f) valid := by
  intro g h
  cases Except.error.inj h
  exact known

private theorem on_bind {ε α β : Type} {a : Except ε α} {k : α → Except ε β} {valid : ε → Prop}
    (first : OnError a valid) (later : ∀ b, OnError (k b) valid) : OnError (a >>= k) valid := by
  cases a with
  | error f => exact on_err f (first f rfl)
  | ok b => exact later b

private theorem on_map {ε α β : Type} (k : α → β) {a : Except ε α} {valid : ε → Prop}
    (first : OnError a valid) : OnError (a.map k) valid := by
  cases a with
  | error f => exact on_err f (first f rfl)
  | ok b => exact on_ok _ _

abbrev FaultLocation (s : String) (f : Fault) := SourceLocation s (locationOf f.report)
abbrev HitLocation (s : String) (f : Hit) := SourceLocation s (locationOf f.output)
abbrev RawLocation (s : String) (f : Failure) := SourceLocation s (place f.span)

private theorem number_location (p : Policy) (s : String) (i : Nat) :
    OnError (number p s i) (FaultLocation s) := by
  intro f h
  obtain ⟨stop, _, _, _, position, _⟩ := number_error p s i f h
  rw [FaultLocation, position]
  exact source_location s i (stop + 1)

private theorem bounds_location (p : Policy) (s : String) (span : Span) (j lo : Nat)
    (hi : Option Nat) (valid : SourceLocation s (place span)) :
    OnError (bounds p span j lo hi) (FaultLocation s) := by
  cases hi <;> simp only [bounds] <;> split <;> first
    | exact on_ok _ _
    | exact on_err _ valid
    | (split <;> first | exact on_ok _ _ | exact on_err _ valid)

private theorem delimiter_location (s : String) (i j : Nat) (comma : Bool) :
    FaultLocation s (delim s i j comma) := by
  unfold delim
  cases nextChar s j
  · exact source_location s i s.toList.length
  · exact source_location s j (j + 1)

private theorem closing_location (p : Policy) (s : String) (i j lo : Nat) (hi : Option Nat) :
    OnError (close p s i j lo hi) (FaultLocation s) := by
  unfold close
  split
  · exact bounds_location p s _ j lo hi (source_location s i (j + 1))
  · exact on_err _ (delimiter_location s i j true)

private theorem braces_location (p : Policy) (s : String) (i : Nat) :
    OnError (braces p s i) (FaultLocation s) := by
  unfold braces
  apply on_bind (number_location p s (i + 1))
  rintro ⟨a,j⟩
  cases a with
  | none => exact on_err _ (source_location s i j)
  | some lo =>
    dsimp only
    split
    · exact closing_location p s i j lo (some lo)
    · apply on_bind (number_location p s (j + 1))
      rintro ⟨hi,k⟩
      exact closing_location p s i k lo hi
    · exact on_err _ (delimiter_location s i j false)

private theorem quant_location (p : Policy) (s : String) (i : Nat) :
    OnError (quant p s i) (FaultLocation s) := by
  unfold quant
  split <;> first | exact on_ok _ _ | exact on_map _ (braces_location p s i)

private theorem suffix_location (s : String) (i : Nat) (f : Fault) (h : suffixAt s i = some f) :
    FaultLocation s f := by
  unfold suffixAt at h
  split at h <;> first | contradiction | (cases Option.some.inj h; exact source_location s i (i + 1))

private theorem repeat_location (p : Policy) (s : String) (x : Expr) (i : Nat) :
    OnError (repeatAt p s x i) (FaultLocation s) := by
  unfold repeatAt
  apply on_bind (quant_location p s i)
  intro b
  cases b with
  | none => exact on_ok _ _
  | some v =>
    dsimp only
    cases h : suffixAt s v.next with
    | none => exact on_ok _ _
    | some f => exact on_err f (suffix_location s v.next f h)

private theorem token_location (p : Policy) (s : String) (first : Bool) (item : ClassToken)
    (i j : Nat) :
    OnError (inspectToken p first item (sourceSpan s i j)) (HitLocation s) := by
  intro h read
  rw [HitLocation, (token_bad p first item (sourceSpan s i j) h read).2]
  exact source_location s i j

private theorem combine_location (s : String) (i j k : Nat) (left right : Escape) :
    OnError (combine s i j k left right) (HitLocation s) := by
  unfold combine
  split
  · split
    · exact on_ok _ _
    · exact on_err _ (source_location s i k)
  · exact on_err _ (source_location s j k)

private theorem item_location (p : Policy) (s : String) (first : Bool) (i k : Nat) (a : ClassItem) :
    OnError (itemAt p s first i k a) (HitLocation s) := by
  cases a with
  | unit a =>
    unfold itemAt
    apply on_bind (token_location p s first a i k)
    intro got
    cases got <;> exact on_ok _ _
  | range left right =>
    unfold itemAt rangeAt
    apply on_bind (token_location p s first left i (i + left.spelling.length))
    intro a
    apply on_bind (token_location p s false right (i + left.spelling.length + 1) k)
    intro b
    exact combine_location s i (i + left.spelling.length) k a b

private theorem incomplete_location (p : Policy) (s : String) (first : Bool) (i : Nat) :
    FaultLocation s (incomplete p s first i) := by
  unfold incomplete
  split
  · exact source_location s i s.toList.length
  · split
    next h he => exact token_location _ _ _ _ _ _ h he
    next => exact source_location s _ s.toList.length

private theorem walk_location (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    OnError (walkAt p s start fuel seen i) (FaultLocation s) := by
  induction fuel generalizing seen i with
  | zero => rw [walkAt]; exact on_err _ (source_location s start i)
  | succ n ih =>
    rw [walkAt]
    split
    · exact on_err _ (source_location s start i)
    · split
      · exact on_ok _ _
      · split
        · exact on_err _ (incomplete_location p s (!seen) i)
        · split
          next h he => exact on_err _ (item_location _ _ _ _ _ _ h he)
          next => exact on_map _ (ih true _)

private theorem class_location (p : Policy) (s : String) (i : Nat) :
    OnError (classAt p s i) (FaultLocation s) := by
  have bracket : OnError (bracketAt p s i) (FaultLocation s) := by
    unfold bracketAt
    apply on_bind (walk_location p s i _ _ _)
    intro t
    exact on_ok _ _
  unfold classAt
  split
  next f h => exact on_err f (bracket f h)
  next => exact on_ok _ _

private theorem raw_escape_location (p : Policy) (inside : Bool) (s : String) (i : Nat) :
    OnError (RustParserLeaves.parseEscape p inside s i) (RawLocation s) := by
  unfold RustParserLeaves.parseEscape
  split
  · exact on_err _ (source_location s (i - 1) i)
  · split
    · exact on_err _ (source_location s (i - 1) (i + 1))
    · unfold RustParserLeaves.literal
      split
      · exact on_ok _ _
      · exact on_err _ (source_location s (i - 1) (i + 1))
    · exact on_ok _ _

private theorem escape_location_source (p : Policy) (s : String) (i : Nat) :
    OnError (escapeAt p s i) (FaultLocation s) := by
  intro f h
  have raw : escapeNode p s i = .error f.raw := by
    rw [← escape_eq p s i, h]
    rfl
  rw [FaultLocation, escape_location p s i f h]
  unfold escapeNode at raw
  split at raw
  · rename_i failure e
    cases Except.error.inj raw
    exact raw_escape_location p false s (i + 1) f.raw e
  · contradiction
  · contradiction

private theorem raw_leaf_location (p : Policy) (s : String) (i : Nat) (c : Char) (normal : c ≠ '[')
    (plain : c ≠ '\\') : OnError (leafNode p s i c) (RawLocation s) := by
  unfold leafNode
  split
  all_goals try (first | contradiction | exact on_ok _ _ | exact on_err _ (source_location s i (i + 1)))
  dsimp only
  split
  · exact on_ok _ _
  · exact on_err _ (source_location s i (i + 1))

private theorem leaf_location (p : Policy) (s : String) (i : Nat) (c : Char) :
    OnError (leafAt p s i c) (FaultLocation s) := by
  unfold leafAt
  split
  · exact class_location p s i
  · rename_i notBracket
    split
    · exact escape_location_source p s i
    · rename_i notEscape
      intro f ran
      obtain ⟨read, report⟩ := (annotate_err ..).mp ran
      have loc := raw_leaf_location p s i c notBracket notEscape f.raw read
      rw [FaultLocation, report]
      split <;> first | exact loc | (rw [lexical_location]; exact loc)

private theorem group_location (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (h : ∀ j, OnError (inner j) (FaultLocation s)) : OnError (groupAt s inner i) (FaultLocation s) := by
  unfold groupAt
  split
  · exact on_err _ (source_location s i (i + 2))
  · apply on_bind (h _)
    intro x
    unfold groupEnd
    split
    · exact on_ok _ _
    · cases nextChar s x.next
      · exact on_err _ (source_location s i s.toList.length)
      · exact on_err _ (source_location s x.next (x.next + 1))

private theorem atom_location (p : Policy) (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (h : ∀ j, OnError (inner j) (FaultLocation s)) : OnError (atomStep p s inner i) (FaultLocation s) := by
  unfold atomStep
  split
  · exact on_err _ (source_location s i i)
  · exact group_location s inner i h
  · exact leaf_location p s i _

private theorem concat_location (p : Policy) (s : String) (a : Nat → Result Parsed)
    (t : Nat → Result Sequence) (ha : ∀ i, OnError (a i) (FaultLocation s))
    (ht : ∀ i, OnError (t i) (FaultLocation s)) (i : Nat) :
    OnError (concatStep p s a t i) (FaultLocation s) := by
  unfold concatStep
  split
  · exact on_ok _ _
  · apply on_bind (ha _)
    intro x
    apply on_bind (repeat_location p s x.expr x.next)
    rintro ⟨b,j⟩
    apply on_bind (ht j)
    intro xs
    exact on_ok _ _

theorem layer_location (p : Policy) (s : String) (n : Nat) :
    (∀ i, OnError ((layer p s n).leaf i) (FaultLocation s)) ∧
    (∀ i, OnError ((layer p s n).cat i) (FaultLocation s)) ∧
    (∀ i, OnError ((layer p s n).branches i) (FaultLocation s)) ∧
    (∀ i, OnError ((layer p s n).alt i) (FaultLocation s)) := by
  induction n with
  | zero =>
    rw [layer]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;>
      exact on_err (abortAt s i) (source_location s i i)
  | succ n ih =>
    rw [layer]
    obtain ⟨a,c,b,t⟩ := ih
    refine ⟨fun i => atom_location p s _ i t, concat_location p s _ _ a c, ?_, ?_⟩
    · intro i
      change OnError (branchesStep s (layer p s n).cat (layer p s n).branches i) (FaultLocation s)
      unfold branchesStep
      split
      · exact on_bind (c _) (fun x => on_bind (b x.next) (fun _ => on_ok _ _))
      · exact on_ok _ _
    · intro i
      unfold altStep
      exact on_bind (c _) (fun x => on_bind (b x.next) (fun _ => on_ok _ _))

theorem whole_location (p : Policy) (s : String) : OnError (whole p s) (FaultLocation s) := by
  unfold whole
  apply on_bind ((layer_location p s _).2.2.2 0)
  intro x f ran
  obtain ⟨_, _, _, position⟩ := complete_stop s x f ran
  rw [FaultLocation, position]
  exact source_location s x.next (x.next + 1)

private theorem nested_node (expr : Expr) (e : AnchorError) (ran : nested expr = some e) :
    ∃ node ∈ subexprs expr, node.span = e.span := by
  unfold nested at ran
  obtain ⟨node, read, eq⟩ := Option.map_eq_some_iff.mp ran
  exact ⟨node, List.mem_of_find?_eq_some read, congrArg AnchorError.span eq⟩

private theorem checked_part_node (expr : Expr) (len index : Nat) (e : AnchorError)
    (ran : checkPart len (expr,index) = some e) :
    ∃ node ∈ subexprs expr, node.span = e.span := by
  cases expr <;> simp only [checkPart] at ran
  all_goals first
    | exact nested_node _ _ ran
    | (split at ran
       · contradiction
       · cases Option.some.inj ran
         exact ⟨_, RustSourceCandidates.root_mem_subexprs _, rfl⟩)

theorem anchor_error_node (expr : Expr) (e : AnchorError) (ran : validateAnchors expr = some e) :
    ∃ node ∈ subexprs expr, node.span = e.span := by
  cases expr <;> simp only [validateAnchors] at ran
  all_goals try (first | exact nested_node _ _ ran | contradiction)
  rename_i pieces span
  obtain ⟨⟨expr,index⟩, member, rejected⟩ := List.exists_of_findSome?_eq_some ran
  obtain ⟨node, inPart, same⟩ := checked_part_node expr pieces.length index e rejected
  refine ⟨node, (RustSourceCandidates.mem_subexprs_concat ..).mpr (.inr ?_), same⟩
  exact ⟨expr, List.fst_mem_of_mem_zipIdx member, inPart⟩

theorem whole_ast_locations (p : Policy) (s : String) (x : Parsed) (ran : whole p s = .ok x) :
    RustParserSound.AllSpans s x.expr := by
  have raw : RustParserRecursive.wholeRun p s = .ok x := by
    rw [← whole_eq p s, ran]
    rfl
  unfold RustParserRecursive.wholeRun at raw
  cases parsed : RustParserRecursive.alternating p s (6 * (s.toList.length + 1)) 0 with
  | error reason => simp [parsed, bind, Except.bind] at raw
  | ok out =>
    simp only [parsed, bind, Except.bind] at raw
    split at raw
    · simp only [pure, Except.pure, Except.ok.injEq] at raw
      subst x
      exact (RustParserSound.phases_spanned p s _).2.2.2 0 out (Nat.zero_le _) parsed
    · contradiction

theorem parse_fault_location (p : Policy) (s : String) (f : Fault) (ran : parse p s = .error f) :
    SourceLocation s (locationOf f.report) := by
  unfold parse at ran
  cases prior : whole p s with
  | error f0 =>
    simp only [prior, Bind.bind, Except.bind, Except.error.injEq] at ran
    subst f0
    exact whole_location p s f prior
  | ok x =>
    simp only [prior, Bind.bind, Except.bind] at ran
    unfold anchor at ran
    split at ran
    · contradiction
    · rename_i e received
      cases Except.error.inj ran
      obtain ⟨node, inside, same⟩ := anchor_error_node x.expr e received
      have span := whole_ast_locations p s x prior node inside
      rw [same] at span
      exact ⟨span.2.2.1, span.2.2.2⟩


end RegexRel.MatchRelB2MirFaultSpans
