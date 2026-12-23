module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.QuantFrames
public import RegexRel.SourceMatch.Trust.ChildExtents

/-! Span constructor checks and parser-derived bounds.
Byte offsets are recovered from the two consumed stream entries. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchSpanJoins

open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RustParserRepeat (Bounds)
open RustParserStream (Entry currentOffset peek sourceSpan)

variable {mir : String}

def join (left right : Span) : Span :=
  ⟨min left.start right.start,max left.stop right.stop⟩

def joinChecked (mir : String) (left right : Span) : Option Span :=
  if PublicPin.pin27985.check (Artifact.rows mir) then some (join left right) else none

def newChecked (mir : String) (start stop : Nat) : Option Span :=
  if PublicPin.pin27974.check (Artifact.rows mir) then some ⟨start,stop⟩ else none

theorem join_admitted (mir : String) (left right : Span)
    (checked : PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir)) :
    joinChecked mir left right = some (join left right) := by
  simp [joinChecked,PublicPin.Body.check_iff.mpr checked]

theorem new_admitted (mir : String) (start stop : Nat)
    (checked : PublicPin.Bound PublicPin.pin27974 (Artifact.rows mir)) :
    newChecked mir start stop = some ⟨start,stop⟩ := by
  simp [newChecked,PublicPin.Body.check_iff.mpr checked]

/-- The existing admitted library image includes both span bodies. -/
theorem constructors_bound (mir : String) (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    PublicPin.Bound PublicPin.pin27974 (Artifact.rows mir) ∧
    PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir) :=
  ⟨image.read (List.mem_of_getElem? (rfl : Fix04.PublicPin.pinBodies[40]? = some PublicPin.pin27974)),
    image.read (List.mem_of_getElem? (rfl : Fix04.PublicPin.pinBodies[41]? = some PublicPin.pin27985))⟩


open ParserFrames (Image)
open RustParserRepeat (parseBraces closeBraces localNumber)
open MatchRelB2MirEndpoint (Address)

theorem read_bound (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (b : Bounds)
    (ran : QuantFrames.readQuantifier im p s i = some (.bounds b)) :
    ParserSites.quant p s.state.input i = .ok (some b) := by
  rw [QuantFrames.quantifier_exact,Repetition.quant_exact,MatchRelB2MirCountRefine.quant_exact,
    MatchRelB2MirGrammarCaptured.captured_grammar,
    show MatchRelB2MirGrammar.standard.quant p s.state.input i =
      ParserSites.quant p s.state.input i from rfl] at ran
  cases h : ParserSites.quant p s.state.input i with
  | error e => rw [h] at ran; cases ran
  | ok answer =>
    cases answer with
    | none => rw [h] at ran; cases ran
    | some value =>
      rw [h] at ran
      cases ran
      rfl

theorem bound_progress (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (b : Bounds)
    (ran : QuantFrames.readQuantifier im p s i = some (.bounds b)) :
    i < b.next ∧ b.next ≤ s.state.input.toList.length :=
  RustParserRepeat.quantifier_progress p _ i b ((ParserSites.quant_eq p s.state.input i).symm.trans
    (congrArg ParserSites.forget (read_bound im p s i b ran)))

private theorem short_last (input : String) (i : Nat) (c : Char)
    (read : (peek input i).map Entry.character = some c) (single : c.utf8Size = 1) :
    ∃ e, peek input (i+1-1) = some e ∧ e.character.utf8Size = 1 := by
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨e,found,single⟩

private theorem last_close (p : Policy) (input : String) (i j lo : Nat)
    (hi : Option Nat) (b : Bounds) (ran : closeBraces p input i j lo hi = .ok b) :
    ∃ e, peek input (b.next-1) = some e ∧ e.character = '}' := by
  unfold closeBraces at ran
  split at ran
  · rename_i last
    obtain ⟨e,read,h⟩ := Option.map_eq_some_iff.mp last
    split at ran
    · contradiction
    · cases ran
      exact ⟨e,read,h⟩
  · contradiction

private theorem braced_last (p : Policy) (input : String) (i : Nat) (b : Bounds)
    (ran : parseBraces p input i = .ok b) :
    ∃ e, peek input (b.next-1) = some e ∧ e.character = '}' := by
  unfold parseBraces at ran
  cases low : localNumber p input (i+1) with
  | error e => simp [low,bind,Except.bind] at ran
  | ok pair =>
    obtain ⟨minimum,j⟩ := pair
    simp only [low,bind,Except.bind] at ran
    cases minimum with
    | none => contradiction
    | some lo =>
      simp only at ran
      split at ran
      · exact last_close p input _ _ _ _ b ran
      · cases high : localNumber p input (j+1) with
        | error e => simp [high] at ran
        | ok pair =>
          obtain ⟨hi,k⟩ := pair
          simp only [high] at ran
          exact last_close p input _ _ _ _ b ran
      · contradiction

theorem quantifier_last (p : Policy) (input : String) (i : Nat) (b : Bounds)
    (ran : RustParserRepeat.quantifier p input i = .ok (some b)) :
    ∃ e, peek input (b.next-1) = some e ∧ e.character.utf8Size = 1 := by
  unfold RustParserRepeat.quantifier at ran
  split at ran
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact short_last input i '*' (by assumption) (by decide)
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact short_last input i '+' (by assumption) (by decide)
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact short_last input i '?' (by assumption) (by decide)
  · cases parsed : RustParserRepeat.parseBraces p input i with
    | error e => simp [parsed,Except.map] at ran
    | ok bound =>
      simp only [parsed,Except.map,Except.ok.injEq,Option.some.injEq] at ran
      subst b
      obtain ⟨e,seen,close⟩ := braced_last p input i bound parsed
      exact ⟨e,seen,by rw [close]; decide⟩
  · cases Except.ok.inj ran

/-- Recover both byte fields passed to Span::new at repeat bb54 from
the actual checked bound and its consumed scalar positions. -/
theorem bound_bytes (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (b : Bounds)
    (ran : QuantFrames.readQuantifier im p s i = some (.bounds b)) :
    ∃ opener closer, peek s.state.input i = some opener ∧
      peek s.state.input (b.next-1) = some closer ∧ closer.character.utf8Size = 1 ∧
      sourceSpan s.state.input i b.next = ⟨opener.offset,closer.offset+1⟩ ∧ closer.offset+1 < 2^64 := by
  obtain ⟨moves,inside⟩ := bound_progress im p s i b ran
  have present : ∃ opener, peek s.state.input i = some opener := by
    cases read : peek s.state.input i with
    | none =>
      have outside := (RustParserStream.end_of_input s.state.input i).mp read
      omega
    | some opener => exact ⟨opener,rfl⟩
  obtain ⟨opener,first⟩ := present
  have raw := (ParserSites.quant_eq p s.state.input i).symm.trans
    (congrArg ParserSites.forget (read_bound im p s i b ran))
  obtain ⟨closer,last,one⟩ := quantifier_last p s.state.input i b raw
  have start := (RustParserStream.bump_success s.state.input i opener first).2.2.1
  have stop := (RustParserStream.bump_success s.state.input (b.next-1) closer last).2.2.2.1
  rw [one,Nat.sub_add_cancel (by omega : 1 ≤ b.next)] at stop
  exact ⟨opener,closer,first,last,one,by simp only [sourceSpan,start,stop],
    by rw [← stop]; exact (RustParserStream.offset_bounded s.state.input b.next).trans_lt s.width⟩

theorem base_positions (im : RepeatParser.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (n i : Nat) (base : Parsed)
    (leaf : (RepeatParser.layer im a p s n).leaf i = .ok base) :
    i < base.next ∧ base.next ≤ s.state.input.toList.length ∧
      base.expr.span = sourceSpan s.state.input i base.next := by
  have exactSpan := (ChildExtents.layer_extents im a p s n).1 i base leaf
  rw [ChildExtents.layer_to_sites] at leaf
  have source := (ParserSites.layer_eq p s.state.input n).1 i |>.symm.trans
    (congrArg ParserSites.forget leaf)
  obtain ⟨ahead,within⟩ := (RustParserRecursive.phases_progress p s.state.input n).1 i base source
  exact ⟨ahead,within,exactSpan⟩

/-- The native join is executed against the body's byte span and the
bound's byte span. Both inequalities needed to reduce min and max
follow from the actual checked base and quantifier results. -/
theorem reached_join (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (base : Parsed) (b : Bounds)
    (leaf : (RepeatParser.layer im.base a p s n).leaf i = .ok base)
    (bound : QuantFrames.readQuantifier im p s base.next = some (.bounds b))
    (checked : PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir)) :
    QuantFrames.transferredTree im s base b =
      (joinChecked mir base.expr.span (sourceSpan s.state.input base.next b.next)).map
        (fun span => ⟨.repeat base.expr b.lo b.hi span,b.next⟩) := by
  obtain ⟨advance,_,span⟩ := base_positions im.base a p s n i base leaf
  have strictlyLater := (bound_progress im p s base.next b bound).1
  have start : base.expr.span.start ≤ currentOffset s.state.input base.next :=
    span.symm ▸ (RustParserStream.span_valid s.state.input i base.next advance.le).1
  have stop : base.expr.span.stop ≤ currentOffset s.state.input b.next :=
    span.symm ▸ (RustParserStream.span_valid s.state.input base.next b.next strictlyLater.le).1
  rw [QuantFrames.transferred_tree_exact,join_admitted _ _ _ checked,Option.map_some]
  have joined : (RustParserRepeat.repeated s.state.input base.expr b).span =
      join base.expr.span (sourceSpan s.state.input base.next b.next) :=
    QuantFrames.joined_span s.state.input base b start stop
  change some (⟨.repeat base.expr b.lo b.hi
    (RustParserRepeat.repeated s.state.input base.expr b).span,b.next⟩ : Parsed) = _
  rw [joined]

/-- At the native call site, the bound span comes from the opening
tuple's offset and the last consumed ASCII scalar's offset plus one. -/
theorem reached_join_fields (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (base : Parsed) (b : Bounds)
    (leaf : (RepeatParser.layer im.base a p s n).leaf i = .ok base)
    (bound : QuantFrames.readQuantifier im p s base.next = some (.bounds b))
    (checked : PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir)) :
    ∃ opener closer, peek s.state.input base.next = some opener ∧
      peek s.state.input (b.next-1) = some closer ∧ closer.character.utf8Size = 1 ∧
      QuantFrames.transferredTree im s base b =
        (joinChecked mir base.expr.span ⟨opener.offset,closer.offset+1⟩).map
          (fun span => ⟨.repeat base.expr b.lo b.hi span,b.next⟩) := by
  obtain ⟨left,right,first,last,one,span,_⟩ := bound_bytes im p s base.next b bound
  exact ⟨left,right,first,last,one,span ▸ reached_join im a p s n i base b leaf bound checked⟩

end RegexRel.SourceMatch.Trust.BranchSpanJoins
