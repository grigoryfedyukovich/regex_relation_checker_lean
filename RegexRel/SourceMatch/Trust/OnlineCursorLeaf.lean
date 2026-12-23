module

public import RegexRel.SourceMatch.Trust.OnlineCursorSteps
public import RegexRel.SourceMatch.Trust.ClassFrames
public import RegexRel.SourceMatch.Trust.LeafDotCall

/-! After the leaf charge, build the actual node from the selected cursor
entry and checked interval call. The error report and the AST use those
same cached byte offsets. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineCursorLeaf

open OnlineCursorSteps (read groupPrefix)
open ClassEntrySpans (span abortAt)
open RustAstAdapter (Span)
open RustParserStream (Entry peek)
open ParserSites (Result Fault)
open RustParserRecursive (Parsed)
open RustParserLeaves (ReadLeaf Failure)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (defaultAddress)

def route (im : CharsetMatch.Image mir) : EscapeRoute.Image mir := im.norm.classes.sh.esc

def lexical (d : RegexSourceLanguage.Diagnostic) (place : Span) (code : Char) : Result Parsed :=
  .error ⟨⟨d,place⟩,ParserSites.lexical d place code⟩

def shorthand (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i next : Nat) (loc : Span) (code : Char) : Result Parsed :=
  match CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
      p.alphabet (some defaultAddress.value) code with
  | some (.ok (some rows)) =>
    match ClassFrames.checkedTreeWithSpan next rows (fun _ => loc) with
    | some tree => .ok tree
    | none => .error (abortAt s i)
  | _ => .error (abortAt s i)

def escape (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) : Result Parsed :=
  match ClassRoute.take (route im).cls.cursor.program s.state (i+1) with
  | none => lexical .trailingBackslash (span s i (i+1)) '\\'
  | some (e,next) =>
    let loc := span s i next
    match EscapeRoute.escaped (route im) p false loc e.character with
    | .error h => .error ⟨⟨h.why,loc⟩,h.output⟩
    | .ok (.literal value) => .ok ⟨.literal (RustDebugChar.ofChar value) loc,next⟩
    | .ok (.charSet _) => shorthand im p s i next loc e.character

private theorem parsed_error (p : Policy) (s : String) (i : Nat) (failure : Failure)
    (found : RustParserLeaves.parseEscape p false s (i+1) = .error failure) :
    RustParserRecursive.escapeNode p s i = .error failure := by
  unfold RustParserRecursive.escapeNode
  split <;> rename_i ran <;> rw [found] at ran <;> cases ran
  rfl

private theorem parsed_literal (p : Policy) (s : String) (i j : Nat) (loc : Span) (c : Char)
    (found : RustParserLeaves.parseEscape p false s (i+1) = .ok ⟨.literal c,loc,j⟩) :
    RustParserRecursive.escapeNode p s i = .ok ⟨.literal (RustDebugChar.ofChar c) loc,j⟩ := by
  unfold RustParserRecursive.escapeNode
  split <;> rename_i ran <;> rw [found] at ran <;> cases ran
  rfl

private theorem parsed_shorthand (p : Policy) (s : String) (i j : Nat) (loc : Span)
    (set : CharClass) (found : RustParserLeaves.parseEscape p false s (i+1) = .ok ⟨.charSet set,loc,j⟩) :
    ∃ (checked : RustAstAdapter.CheckedSet), checked.val = RustCharsetAlphabet.encodeClass p.alphabet set ∧
      RustParserRecursive.escapeNode p s i = .ok ⟨.charSet checked loc,j⟩ := by
  unfold RustParserRecursive.escapeNode
  split <;> rename_i ran <;> rw [found] at ran <;> cases ran
  exact ⟨_,rfl,rfl⟩

theorem escape_exact (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) : escape im p s i = ParserSites.escapeAt p s.state.input i := by
  unfold escape
  rw [ClassRoute.take_exact (route im).cls s]
  cases loaded : peek s.state.input (i+1) with
  | none =>
    have found : RustParserLeaves.parseEscape p false s.state.input (i+1) =
        .error ⟨.trailingBackslash,RustParserStream.sourceSpan s.state.input i (i+1)⟩ := by
      simp only [RustParserLeaves.parseEscape,loaded,Nat.add_sub_cancel]
    rw [ParserSites.escapeAt,parsed_error _ _ _ _ found]
    simp only [lexical,ClassEntrySpans.span_exact,ParserSites.annotate,RustParserRecursive.nextChar,loaded,
      Option.map_none,Option.getD_none]
  | some e =>
    simp only [Option.map_some,EscapeRoute.escaped_exact,ClassEntrySpans.span_exact]
    let loc := RustParserStream.sourceSpan s.state.input i (i+1+1)
    have source := RustParserLeaves.escape_dispatch p false s.state.input (i+1) e loaded
    dsimp only at source
    rw [Nat.add_sub_cancel] at source
    unfold ParserSites.escapeAt
    simp only [RustParserRecursive.nextChar,loaded,Option.map_some,Option.getD_some]
    cases interpreted : RegexSourceLanguage.escape false e.character with
    | error reason =>
      have found : RustParserLeaves.parseEscape p false s.state.input (i+1) = .error ⟨reason,loc⟩ :=
        source.trans (by rw [interpreted])
      rw [parsed_error _ _ _ _ found]
      rfl
    | ok mark =>
      cases mark with
      | literal value =>
        by_cases allowed : RegexSourceLanguage.acceptsChar p value = true
        · have found : RustParserLeaves.parseEscape p false s.state.input (i+1) =
              .ok ⟨.literal value,loc,i+1+1⟩ := by
            rw [source,interpreted]
            exact (RustParserLeaves.literal_contract p value loc (i+1+1)).1 allowed
          rw [parsed_literal _ _ _ _ _ _ found]
          simp only [allowed,ite_true,ParserSites.annotate,loc]
        · have found : RustParserLeaves.parseEscape p false s.state.input (i+1) =
              .error ⟨.nonAlphabetLiteral,loc⟩ := by
            rw [source,interpreted]
            exact (RustParserLeaves.literal_contract p value loc (i+1+1)).2 (Bool.eq_false_iff.mpr allowed)
          rw [parsed_error _ _ _ _ found]
          simp only [allowed,Bool.false_eq_true,ite_false,ParserSites.annotate,loc]
      | charSet set =>
        have found : RustParserLeaves.parseEscape p false s.state.input (i+1) =
            .ok ⟨.charSet set,loc,i+1+1⟩ := source.trans (by rw [interpreted])
        obtain ⟨checked,rows,emitted⟩ := parsed_shorthand p s.state.input i _ loc set found
        have admitted := RustParserLeaves.parsed_escape_set_fits p false s.state.input (i+1) set loc _ found
        have shape := (RustCharsetAlphabet.encode_class_correct p.alphabet set admitted).2.1
        rw [emitted]
        unfold shorthand
        rw [CharsetMatch.shorthand_exact,im.norm.classes.sh.expected,
          ShorthandRoute.run_policy_exact p defaultAddress false,interpreted]
        simp only [MatchRelB2MirShorthandRefine.setOf,Option.map_some,ClassFrames.checkedTreeWithSpan,
          dite_eq_left (List.all_eq_true.mpr (fun row present => decide_eq_true (shape.1 row present))),
          dite_eq_left (show (RustCharsetAlphabet.encodeClass p.alphabet set).Pairwise
              (fun a b : Interval => a.hi < b.lo) from shape.separated)]
        have expected : (⟨RustCharsetAlphabet.encodeClass p.alphabet set,shape.wellFormed,shape.separated⟩ :
            RustAstAdapter.CheckedSet) = checked := by cases checked; cases rows; rfl
        cases expected
        rfl

def literal (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (loc : Span) (c : Char) : Result Parsed :=
  match EscapeRoute.literalPayload (route im) p loc c c with
  | .ok (.literal value) => .ok ⟨.literal (RustDebugChar.ofChar value) loc,i+1⟩
  | .error hit => .error ⟨⟨hit.why,loc⟩,hit.output⟩
  | .ok (.charSet _) => .error (abortAt s i)

theorem literal_exact (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (loc : Span) (c : Char) :
    literal im p s i loc c =
      if RegexSourceLanguage.acceptsChar p c then .ok ⟨.literal (RustDebugChar.ofChar c) loc,i+1⟩
      else lexical .nonAlphabetLiteral loc c := by
  rw [literal,EscapeRoute.literal_payload_exact]
  by_cases admitted : RegexSourceLanguage.acceptsChar p c = true
  · simp only [admitted,ite_true]
  · simp only [admitted,Bool.false_eq_true,ite_false,lexical]

def leafAt (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char) :
    Result Parsed :=
  let loc := span s i (i+1)
  if c = '\\' then escape im p s i
  else if c = '.' then .ok (LeafDotCall.parsed im defaultAddress p loc (i+1))
  else if c = '^' then .ok ⟨.anchorStart loc,i+1⟩
  else if c = '$' then .ok ⟨.anchorEnd loc,i+1⟩
  else if c = ')' then .error ⟨⟨.unmatchedGroup,loc⟩,
    .invalid ⟨MatchCLI.place loc,"unmatched ')'",.general⟩⟩
  else if c = '*' ∨ c = '+' ∨ c = '?' ∨ c = '{' then
    .error ⟨⟨.missingAtom,loc⟩,.invalid
      ⟨MatchCLI.place loc,"quantifier " ++ MatchCLI.showChar c ++ " has no preceding atom",.general⟩⟩
  else literal im p s i loc c

theorem leaf_exact (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (c : Char) (notBracket : c ≠ '[') :
    leafAt im p s i c = ParserSites.leafAt p s.state.input i c := by
  unfold leafAt ParserSites.leafAt
  simp only [ClassEntrySpans.span_exact,ite_eq_right notBracket]
  by_cases escaped : c = '\\'
  · subst c; exact escape_exact im p s i
  rw [ite_eq_right escaped,ite_eq_right escaped]
  by_cases dot : c = '.'
  · subst c
    exact congrArg Except.ok (LeafDotCall.parsed_exact im defaultAddress p _ _)
  rw [ite_eq_right dot]
  by_cases beginning : c = '^'
  · subst c; rfl
  by_cases ending : c = '$'
  · subst c; rfl
  by_cases close : c = ')'
  · subst c; rfl
  by_cases mark : c = '*' ∨ c = '+' ∨ c = '?' ∨ c = '{'
  · rcases mark with h|h|h|h <;> subst c <;> rfl
  simp only [ite_eq_right beginning,ite_eq_right ending,ite_eq_right close,ite_eq_right mark,
    RustParserRecursive.leafNode.eq_11 _ _ _ _ notBracket dot escaped beginning ending
      (fun h => mark (.inl h)) (fun h => mark (.inr (.inl h))) (fun h => mark (.inr (.inr (.inl h))))
      (fun h => mark (.inr (.inr (.inr h)))) close]
  rw [literal_exact]
  by_cases allowed : RegexSourceLanguage.acceptsChar p c = true
  · simp [allowed,ParserSites.annotate]
  · simp [allowed,ParserSites.annotate,lexical]

def value (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) : Result Parsed :=
  let cursor := (route im).cls.cursor
  match read cursor s i with
  | none => .error (abortAt s i)
  | some '(' =>
    if read cursor s (i+1) = some '?' then groupPrefix s i
    else .error (abortAt s (i+1))
  | some c => leafAt im p s i c

theorem value_exact (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (notBracket : RustParserRecursive.nextChar s.state.input i ≠ some '[') :
    value im p s i = ParserSites.atomStep p s.state.input (fun j => .error (ParserSites.abortAt s.state.input j)) i := by
  simp only [value,ParserSites.atomStep,OnlineCursorSteps.read_exact,ClassEntrySpans.abort_at]
  cases loaded : RustParserRecursive.nextChar s.state.input i with
  | none => rfl
  | some c =>
    by_cases opened : c = '('
    · subst c
      change (if RustParserRecursive.nextChar s.state.input (i+1) = some '?' then groupPrefix s i else _) =
        ParserSites.groupAt s.state.input (fun j => .error (ParserSites.abortAt s.state.input j)) i
      split
      · exact OnlineCursorSteps.group_prefix_exact s i _ (by assumption)
      · rw [ParserSites.groupAt,ite_eq_right (by assumption)]
        rfl
    have other : c ≠ '[' := fun h => notBracket (loaded.trans (congrArg some h))
    have compared := leaf_exact im p s i c other
    split
    · contradiction
    · rename_i _ eq
      exact False.elim (opened (Option.some.inj eq))
    · rename_i _ d _ eq
      cases Option.some.inj eq
      rw [compared]
      generalize ParserSites.leafAt p s.state.input i = leaf
      generalize ParserSites.groupAt s.state.input
        (fun j => .error (ParserSites.abortAt s.state.input j)) i = grouped
      symm
      split <;> simp_all only [Option.some.injEq,reduceCtorEq]

end RegexRel.SourceMatch.Trust.OnlineCursorLeaf
