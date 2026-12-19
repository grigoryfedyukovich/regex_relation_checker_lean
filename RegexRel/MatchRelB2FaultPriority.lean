module

public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy ClassToken Diagnostic)
open RustParserClass (readItem token walk)
open RustParserStream (Entry peek sourceSpan)
open ParserSites (Fault Origin incomplete lexical parse walkAt)
open MatchCLI (locationOf messageOf place severity unsupportedEscape)

/-- When range reading runs out at the right endpoint, the raw parser keeps
    the incomplete-item failure and the public diagnostic prefers a faulty
    left escape it can already identify. The two spans stay distinct. -/
theorem incomplete_range_escape_priority (policy : Policy) (pattern : String)
    (start fuel cursor next : Nat) (seen : Bool) (entry : Entry) (escaped : Char)
    (present : peek pattern cursor = some entry)
    (openClass : (seen && entry.character == ']') = false)
    (left : token pattern cursor = some (.escaped escaped, next))
    (missing : readItem pattern cursor = none)
    (unsupported : (ClassToken.escaped escaped).meaning policy (!seen) = .error .unknownEscape) :
    let wide := sourceSpan pattern cursor pattern.toList.length
    let short := sourceSpan pattern cursor next
    let fault : Fault := ⟨⟨.trailingBackslash, wide⟩, lexical .unknownEscape short escaped⟩
    walk policy pattern start (fuel + 1) seen cursor = .error fault.raw ∧
      walkAt policy pattern start (fuel + 1) seen cursor = .error fault ∧
      locationOf fault.report = place short ∧ severity fault.report = .unsupported ∧
      messageOf fault.report = unsupportedEscape escaped ∧
      short.stop < wide.stop := by
  obtain ⟨dash, slash, ends⟩ :=
    ParserSites.broken_right pattern cursor next (.escaped escaped) left missing
  have shorter : (sourceSpan pattern cursor next).stop <
      (sourceSpan pattern cursor pattern.toList.length).stop := by
    change RustParserStream.currentOffset pattern next <
      RustParserStream.currentOffset pattern pattern.toList.length
    have pastDash := (ParserSites.char_extent pattern next '-' dash).2
    have pastSlash := (ParserSites.char_extent pattern (next + 1) '\\' slash).2
    rw [ends]
    exact pastDash.trans pastSlash
  have raw := ParserSites.incomplete_raw policy pattern (!seen) cursor
  have report := ParserSites.earlier_fault policy pattern (!seen) cursor next
    (.escaped escaped) .unknownEscape left unsupported
  have annotated : incomplete policy pattern (!seen) cursor =
      ⟨⟨.trailingBackslash, sourceSpan pattern cursor pattern.toList.length⟩,
        lexical .unknownEscape (sourceSpan pattern cursor next) escaped⟩ := by
    cases h : incomplete policy pattern (!seen) cursor
    simp only [h, ParserSites.code] at raw report
    simp [raw, report]
  exact ⟨by simp [walk, present, openClass, missing], by simp [walkAt, present, openClass, missing, annotated],
    rfl, rfl, rfl, shorter⟩

/-- The leading unsupported escape wins over the later trailing backslash
    in the public parser, while erasing the annotation gives the raw error. -/
theorem incomplete_range_escape_parse (policy : Policy) :
    let pattern := "[\\q-\\"
    let fault : Fault := ⟨⟨.trailingBackslash, ⟨1,5⟩⟩, lexical .unknownEscape ⟨1,3⟩ 'q'⟩
    parse policy pattern = .error fault ∧
      RustParserAnchors.checkedWhole policy pattern = .error fault.raw ∧
      Origin fault.report := by
  dsimp only
  have rejected : parse policy "[\\q-\\" =
      .error ⟨⟨.trailingBackslash, ⟨1,5⟩⟩, lexical .unknownEscape ⟨1,3⟩ 'q'⟩ := by
    with_unfolding_all rfl
  refine ⟨rejected, ?_, ParserSites.parse_source _ _ _ rejected⟩
  rw [← ParserSites.parse_eq, rejected]
  rfl

/-- A complete range highlights only its unsupported right escape.
    The raw span still covers both endpoints and the separator. -/
theorem unicode_range_escape_span (dot : Bool) (repeatLimit wordMax : Nat) :
    let policy : Policy := ⟨.unicode, dot, repeatLimit, wordMax⟩
    let pattern := "[雪-\\q]"
    let fault : Fault := ⟨⟨.unknownEscape, ⟨1,7⟩⟩, lexical .unknownEscape ⟨5,7⟩ 'q'⟩
    parse policy pattern = .error fault ∧
      RustParserAnchors.checkedWhole policy pattern = .error fault.raw ∧
      Origin fault.report := by
  dsimp only
  have rejected : parse ⟨.unicode, dot, repeatLimit, wordMax⟩ "[雪-\\q]" =
      .error ⟨⟨.unknownEscape, ⟨1,7⟩⟩, lexical .unknownEscape ⟨5,7⟩ 'q'⟩ := by
    with_unfolding_all rfl
  refine ⟨rejected, ?_, ParserSites.parse_source _ _ _ rejected⟩
  rw [← ParserSites.parse_eq, rejected]
  rfl

end RegexRel.MatchRelB2
