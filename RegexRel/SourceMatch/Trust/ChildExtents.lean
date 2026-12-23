module

public import RegexRel.SourceMatch.Trust.RepeatParser
public import RegexRel.RustParserSound

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ChildExtents

open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed Sequence concatNode)
open RustParserStream (currentOffset sourceSpan)

variable {mir : String}

theorem layer_to_sites (im : RepeatParser.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (n : Nat) :
    RepeatParser.layer im a p s n = ParserSites.layer p s.state.input n := by
  let cur := im.charset.norm.classes.sh.esc.cls.cursor
  rw [RepeatParser.layer_exact, CharsetMatch.layer_exact, ClassMatch.layer_exact,
    ClassCompilation.all_depths, ShorthandRoute.all_depths, EscapeRoute.all_depths,
    ClassRoute.all_depths, CursorRoute.all_depths cur a p s.state s.entries s.width,
    LexicalRoute.all_depths, ClassEscape.all_depths, RecursiveParser.all_depths,
    Concatenation.admitted cur.lexical.parser.base.concatenated,
    Concatenation.layer_exact, Parser.decode_exact cur.lexical.parser.base.parsed]
  change Parser.Alternation.layer Parser.Alternation.canonical a p s.state.input n = _
  rw [Parser.Alternation.layer_exact, MatchRelB2MirEndpoint.layer_exact, MatchRelB2MirClassRefine.layer_exact,
    MatchRelB2MirEscapeRefine.layer_exact, MatchRelB2MirCountRefine.combined_layer_exact,
    MatchRelB2MirAtomRefine.captured_layer, MatchRelB2MirGrammarRefine.grammar_layer_exact]

theorem span_eq (start stop : Nat) {a b : Nat} (first : start = a) (last : stop = b) :
    (⟨start,stop⟩ : Span) = ⟨a,b⟩ := by rw [first,last]

def FirstStarts (text : String) (start : Nat) (parts : List Expr) : Prop :=
  (parts.head?.map (fun e => e.span.start)).getD (currentOffset text start) = currentOffset text start

def LastEnds (text : String) (start stop : Nat) (parts : List Expr) : Prop :=
  (parts.getLast?.map (fun e => e.span.stop)).getD (currentOffset text start) = currentOffset text stop

theorem last_ends_empty (text : String) (i : Nat) : LastEnds text i i [] := rfl

theorem last_ends_push (text : String) (call i : Nat) (items : List Expr) (item : Expr)
    (ended : item.span.stop = currentOffset text i) :
    LastEnds text call i (items ++ [item]) := by
  simpa [LastEnds] using ended

theorem concat_span (text : String) (start stop : Nat) (parts : List Expr)
    (first : FirstStarts text start parts) (last : LastEnds text start stop parts) :
    (concatNode text start stop parts).span = sourceSpan text start stop := by
  rcases parts with _|⟨x,parts⟩
  · simp only [LastEnds,List.getLast?_nil,Option.map_none,Option.getD_none] at last
    change sourceSpan text start start = sourceSpan text start stop
    simp only [sourceSpan,last]
  · cases parts with
    | nil =>
      change x.span.start = currentOffset text start at first
      change x.span.stop = currentOffset text stop at last
      cases h : x.span with
      | mk lo hi =>
        rw [h] at first last
        simp only [concatNode,sourceSpan,h,Span.mk.injEq]
        exact ⟨first,last⟩
    | cons y ys => rfl

private theorem repeated_span (p : Policy) (text : String) (i : Nat) (child : Parsed)
    (start : child.expr.span = sourceSpan text i child.next)
    (body : Expr) (stop : Nat)
    (ran : RustParserRepeat.parseRepeat p text child.expr child.next = .ok (body,stop)) :
    body.span = sourceSpan text i stop := by
  rcases RustParserRepeat.parse_repeat_contract p text child.expr child.next body stop ran with
    ⟨_,rfl,rfl⟩ | ⟨b,_,_,rfl,rfl,_,_,_⟩
  · exact start
  · change (⟨child.expr.span.start,currentOffset text b.next⟩ : Span) = sourceSpan text i b.next
    rw [start]
    rfl

private theorem repeat_site_span (p : Policy) (text : String) (i : Nat) (child tree : Parsed)
    (start : child.expr.span = sourceSpan text i child.next)
    (ran : (ParserSites.repeatAt p text child.expr child.next).map (fun (e,k) => (⟨e,k⟩ : Parsed)) = .ok tree) :
    tree.expr.span = sourceSpan text i tree.next := by
  cases result : ParserSites.repeatAt p text child.expr child.next with
  | error e => rw [result] at ran; contradiction
  | ok pair =>
    rcases pair with ⟨body,stop⟩
    rw [result] at ran
    have same : tree = ⟨body,stop⟩ := (Except.ok.inj ran).symm
    subst tree
    exact repeated_span p text i child start body stop
      ((ParserSites.repeat_eq p text child.expr child.next).symm.trans
        (congrArg ParserSites.forget result))

private theorem concat_extents (p : Policy) (text : String) (n i : Nat) (result : Sequence)
    (ran : RustParserRecursive.concatenating p text n i = .ok result) :
    FirstStarts text i result.expressions ∧ LastEnds text i result.next result.expressions := by
  induction n generalizing i result with
  | zero => simp [RustParserRecursive.concatenating] at ran
  | succ n ih =>
    rw [RustParserRecursive.concatenating] at ran
    split at ran
    · cases ran
      exact ⟨rfl,rfl⟩
    · cases read : RustParserRecursive.atom p text n i with
      | error e => simp [read,Bind.bind,Except.bind] at ran
      | ok child =>
        simp only [read,Bind.bind,Except.bind] at ran
        cases adjusted : RustParserRepeat.parseRepeat p text child.expr child.next with
        | error e => simp [adjusted] at ran
        | ok pair =>
          rcases pair with ⟨body,next⟩
          simp only [adjusted] at ran
          cases tail : RustParserRecursive.concatenating p text n next with
          | error e => simp [tail] at ran
          | ok more =>
            simp only [tail,Pure.pure,Except.pure,Except.ok.injEq] at ran
            subst result
            have bodySpan := repeated_span p text i child
              ((RustParserSound.phases_spanned p text n).1 i child read).1 body next adjusted
            have ends := (ih next more tail).2
            constructor
            · simp [FirstStarts,bodySpan,sourceSpan]
            · cases items : more.expressions with
              | nil =>
                simp only [LastEnds,items,List.getLast?_nil,Option.map_none,Option.getD_none] at ends
                simpa [LastEnds,items,bodySpan,sourceSpan] using ends
              | cons first rest =>
                simp only [LastEnds,items,List.getLast?_cons,Option.map_some,
                  Option.getD_some] at ends ⊢
                exact ends

theorem layer_extents (im : RepeatParser.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (n : Nat) :
    (∀ i r, (RepeatParser.layer im a p s n).leaf i = .ok r →
      r.expr.span = sourceSpan s.state.input i r.next) ∧
    (∀ i r, (RepeatParser.layer im a p s n).cat i = .ok r →
      FirstStarts s.state.input i r.expressions ∧ LastEnds s.state.input i r.next r.expressions) := by
  rw [layer_to_sites]
  exact ⟨fun i r h => ((RustParserSound.phases_spanned p s.state.input n).1 i r
    (((ParserSites.layer_eq p s.state.input n).1 i).symm.trans (congrArg ParserSites.forget h))).1,
    fun i r h => concat_extents p s.state.input n i r
      (((ParserSites.layer_eq p s.state.input n).2.1 i).symm.trans (congrArg ParserSites.forget h))⟩

theorem number_repeat_span (im : RepeatParser.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (tree : Parsed)
    (ran : NumberClosure.afterAtom im.number p s.state.input i ((RepeatParser.layer im a p s n).leaf i) =
      some (.ok tree)) :
    tree.expr.span = sourceSpan s.state.input i tree.next := by
  rw [NumberClosure.after_atom_exact _ _ _ _ _ s.width, Repetition.after_atom_exact im.number.grammarChecked] at ran
  cases read : (RepeatParser.layer im a p s n).leaf i with
  | error e => simp [read,Bind.bind,Except.bind] at ran
  | ok child =>
    rw [read] at ran
    simp only [Bind.bind,Except.bind,MatchRelB2MirCountRefine.repeat_exact,
      MatchRelB2MirGrammarCaptured.captured_grammar,MatchRelB2MirGrammarRefine.repeat_exact] at ran
    exact repeat_site_span p s.state.input i child tree
      ((layer_extents im a p s n).1 i child read) (Option.some.inj ran)

end RegexRel.SourceMatch.Trust.ChildExtents
