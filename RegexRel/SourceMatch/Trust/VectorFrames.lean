module

public import RegexRel.SourceMatch.Trust.RepeatFrames

/-! On a flat run, register 4 of parse_concat is the list of children
already pushed, in input order. There is one parse_concat call per first
branch, even when it takes several trips through bb3. The uninitialized
alternate seed remains live across this call. A child error keeps the
prefix for bb15, whereas a successful multi-part constructor consumes it.

The vector and single-slot allocation operations use their ordinary
successful-return contracts. FromResidual for the same error type
preserves the payload. The one-branch model records destructor calls and
assumes allocator success and pointer validity. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.VectorFrames

open RustParserRecursive (Parsed Sequence nextChar concatNode)
open RustAstAdapter (Expr)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy ordinary acceptsChar)
open RepeatFrames (malformed plainEvents badEvents)
open ParserReleases (Program canonical close identityResidual)

variable {mir : String}

def suffix (bad : Bool) : List Char := if bad then ['{','2'] else []

def Admitted (p : Policy) (cs : List Char) : Prop :=
  ∀ c ∈ cs, ordinary c = true ∧ acceptsChar p c = true

theorem head_drop (input : String) (i : Nat) :
    nextChar input i = (input.toList.drop i).head? := by
  rw [nextChar, RustParserStream.peek_exact, List.head?_drop]
  cases input.toList[i]? <;> rfl

theorem drop_step (input : String) (i : Nat) (c : Char) (rest : List Char)
    (h : input.toList.drop i = c :: rest) : input.toList.drop (i + 1) = rest := by
  rw [← List.drop_drop, h]
  rfl

theorem admitted_lookahead (input : String) (i : Nat) (p : Policy) (cs : List Char) (bad : Bool)
    (text : input.toList.drop i = cs ++ suffix bad) (live : bad = true → cs ≠ [])
    (ok : Admitted p cs) (x : Char) (seen : nextChar input i = some x) : ordinary x = true := by
  rw [head_drop, text] at seen
  cases cs with
  | nil =>
    cases bad with
    | false => contradiction
    | true => exact False.elim (live rfl rfl)
  | cons c _ =>
    have equal : c = x := Option.some.inj seen
    subst x
    exact (ok c (by simp)).1

theorem literal_decision (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : ordinary c = true) :
    Concatenation.decision cur.lexical.parser.base.concat
      (CursorRoute.nextChar cur.program s.state i) = some 9 := by
  have miss : ¬ (c = ')' ∨ c = '|') := by
    rintro (rfl | rfl) <;> contradiction
  rw [CursorRoute.character_exact cur s.state s.entries, read,
    Concatenation.admitted cur.lexical.parser.base.concatenated]
  simp [Concatenation.decision, Concatenation.canonical, Parser.branchTarget, miss]

theorem eof_decision (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (i : Nat) (read : nextChar s.state.input i = none) :
    Concatenation.decision cur.lexical.parser.base.concat
      (CursorRoute.nextChar cur.program s.state i) = some 16 ∧
    Parser.Alternation.repeatDecision cur.lexical.parser.base.parser.alternation
      (CursorRoute.nextChar cur.program s.state i) = some 23 := by
  rw [CursorRoute.character_exact cur s.state s.entries, read,
    Concatenation.admitted cur.lexical.parser.base.concatenated,
    Parser.decode_exact cur.lexical.parser.base.parsed]
  exact ⟨rfl, rfl⟩

def cursor (im : ParserFrames.Image mir) := im.base.charset.norm.classes.sh.esc.cls.cursor

abbrev Return := Except FrontendError Parsed × List ParserFrames.Event

/-- The result and the drop list both come from the interpreted return. -/
def leave (prog : Program) (r : ParserReleases.Routine) (call pc : Nat)
    (locals : List (Nat × ParserReleases.Value)) (flags : List (Nat × Bool)) :
    Option Return := do
  let out ← close prog identityResidual r pc locals flags
  return (out.output, [⟨r,call,pc,out.drops⟩])

def prepend (events : List ParserFrames.Event) (after : Option Return) : Option Return :=
  after.map fun out => (out.1, events ++ out.2)

/-- bb16–bb21 inspect the last child's byte end and the vector length.
bb23 pops the sole child. bb22 moves the entire vector and clears flag 35. -/
def finish (prog : Program) (call start i : Nat) (parts : List Expr) : Option Return :=
  let tree : Parsed := ⟨MatchRelB2MirGrammar.sourceConcat start parts, i⟩
  match parts with
  | [] => leave prog .concat call 26 [(4,.vector []),(24,.tree tree)] [(35,true)]
  | [_] => leave prog .concat call 28 [(4,.vector []),(27,.tree tree)] [(35,true)]
  | _ :: _ :: _ => leave prog .concat call 30 [(31,.tree tree)] [(35,false)]

/-- Each successful bb13 push transfers the just-returned expression into
the vector. Only that branch advances the cursor and re-enters the loop. -/
def scan (prog : Program) (im : ParserFrames.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (call start : Nat) : Nat → Nat → List Expr → Option Return
  | 0, _, _ => none
  | fuel + 1, i, parts =>
    let cur := cursor im
    let cat := cur.lexical.parser.base.concat
    match Concatenation.decision cat (CursorRoute.nextChar cur.program s.state i) with
    | some 16 => finish prog call start i parts
    | some 9 =>
      match RepeatFrames.run prog im p s i with
      | some (.ok node, events) =>
        if Parser.branchTarget cat.result "0" = some 13 then
          prepend events (scan prog im p s call start fuel node.next (parts ++ [node.expr]))
        else none
      | some (.error e, events) =>
        if Parser.branchTarget cat.result "1" = some 14 then
          prepend events (leave prog .concat call 14 [(4,.vector parts),(12,.broken e)] [(35,true)])
        else none
      | none => none
    | _ => none

/-- The nested success has initialized a one-element branch vector.
Only the no-delimiter edge reaches the pop in this interpreter. bb7
instead consumes the broken result and releases the uninitialized seed. -/
def resume (prog : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (i : Nat) (seed : ParserReleases.Value) (first : Option Return) : Option Return :=
  let rules := cur.lexical.parser.base.parser.alternation
  match seed, first with
  | .allocation, some (.error e, events) =>
    if Parser.branchTarget rules.first "1" = some 7 then
      prepend events (leave prog .alternate i 7 [(6,seed),(7,.broken e)] [(40,false)])
    else none
  | .allocation, some (.ok tree, events) =>
    if Parser.branchTarget rules.first "0" = some 6 then
      match Parser.Alternation.repeatDecision rules (CursorRoute.nextChar cur.program s.state tree.next) with
      | some 23 =>
        prepend events (leave prog .alternate i 31 [(4,.vector []),(32,.tree tree)] [(40,true)])
      | _ => none
    else none
  | _, _ => none

def run (prog : Program) (im : ParserFrames.Image mir) (p : Policy) (s : ClassRoute.Ready) :
    Nat → Nat → Option Return
  | 0, _ => none
  | fuel + 1, i => do
    let cur := cursor im
    let _ ← CursorRoute.offset cur.program {s.state with pos := i}
    let seed : ParserReleases.Value := .allocation
    let start ← CursorRoute.offset cur.program {s.state with pos := i}
    resume prog cur s i seed (scan prog im p s i start fuel i [])

def pieces (input : String) : Nat → List Char → List Expr
  | _, [] => []
  | i, c :: cs => (RepeatFrames.literal input i c).expr :: pieces input (i + 1) cs

def children (input : String) : Nat → List Char → Bool → List ParserFrames.Event
  | _, [], _ => []
  | i, _ :: cs, bad =>
    if bad = true ∧ cs = [] then badEvents i
    else plainEvents i (nextChar input (i + 1)) ++ children input (i + 1) cs bad

def concatEvent (i size : Nat) (bad : Bool) : ParserFrames.Event :=
  if bad then ⟨.concat,i,14,[(15,4)]⟩
  else match size with
    | 0 => ⟨.concat,i,26,[(35,4)]⟩
    | 1 => ⟨.concat,i,28,[(35,4)]⟩
    | _ + 2 => ⟨.concat,i,30,[]⟩

def altEvent (i : Nat) (bad : Bool) : ParserFrames.Event :=
  if bad then ⟨.alternate,i,7,[(8,6)]⟩ else ⟨.alternate,i,31,[(39,4)]⟩

def history (input : String) (i : Nat) (cs : List Char) (bad : Bool) : List ParserFrames.Event :=
  children input i cs bad ++ [concatEvent i cs.length bad, altEvent i bad]

def expected (input : String) (i : Nat) (cs : List Char) (bad : Bool) : ParserSites.Result Parsed :=
  if bad then .error (malformed input (i + cs.length - 1))
  else .ok ⟨concatNode input i (i + cs.length) (pieces input i cs), i + cs.length⟩

theorem finish_exact (call start i : Nat) (parts : List Expr) :
    finish canonical call start i parts =
      some (.ok ⟨MatchRelB2MirGrammar.sourceConcat start parts, i⟩,
        [concatEvent call parts.length false]) := by
  cases parts with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

theorem reject_moved_concat_flag (tree : Parsed) :
    close canonical identityResidual .concat 30 [(31,.tree tree)] [(35,true)] = none := rfl

theorem reject_empty_alt_flag (tree : Parsed) :
    close canonical identityResidual .alternate 31 [(4,.vector []),(32,.tree tree)] [(40,false)] = none := rfl

theorem reject_duplicate_part (tree : Parsed) :
    close canonical identityResidual .concat 28
      [(4,.vector []),(4,.vector [tree.expr]),(27,.tree tree)] [(35,true)] = none := rfl

theorem reject_swapped_alt_target (e : FrontendError) (xs : List Expr) :
    close canonical identityResidual .alternate 7
      [(4,.vector xs),(19,.broken e)] [(40,true)] = none := rfl

theorem pieces_end (input : String) (i : Nat) (cs : List Char) (live : cs ≠ []) :
    ((pieces input i cs).getLast?.map fun e => e.span.stop).getD
      (RustParserStream.currentOffset input i) =
      RustParserStream.currentOffset input (i + cs.length) := by
  suffices h : ∀ (j fallback : Nat),
      ((pieces input j cs).getLast?.map fun e => e.span.stop).getD fallback =
        RustParserStream.currentOffset input (j + cs.length) from h _ _
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    intro j fallback
    cases cs with
    | nil => rfl
    | cons d ds =>
      have h := ih (by simp) (j + 1) fallback
      rw [pieces] at h
      rw [pieces, pieces, List.getLast?_cons_cons, h]
      congr 1
      simp only [List.length_cons]
      omega

private theorem scan_more (im : ParserFrames.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (call start fuel i : Nat) (parts : List Expr) (c : Char)
    (read : nextChar s.state.input i = some c) (plain : ordinary c = true)
    (accept : acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i + 1) = some x → ordinary x = true) :
    scan canonical im p s call start (fuel + 1) i parts =
      prepend (plainEvents i (nextChar s.state.input (i + 1)))
        (scan canonical im p s call start fuel (i + 1)
          (parts ++ [(RepeatFrames.literal s.state.input i c).expr])) := by
  rw [scan]
  dsimp only
  rw [literal_decision (cursor im) s i c read plain,
    RepeatFrames.run_plain im p s i c read plain accept look,
    Concatenation.admitted (cursor im).lexical.parser.base.concatenated]
  rfl

private theorem scan_bad (im : ParserFrames.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (call start fuel i : Nat) (parts : List Expr) (c : Char)
    (read : nextChar s.state.input i = some c) (plain : ordinary c = true)
    (accept : acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i + 1) = ['{','2']) (fits : 2 ≤ p.wordMax) :
    scan canonical im p s call start (fuel + 1) i parts =
      some (ParserFrames.raw (.error (malformed s.state.input i)),
        badEvents i ++ [concatEvent call parts.length true]) := by
  rw [scan]
  dsimp only
  rw [literal_decision (cursor im) s i c read plain,
    RepeatFrames.run_bad im p s i c read plain accept tail fits,
    Concatenation.admitted (cursor im).lexical.parser.base.concatenated]
  rfl

private theorem cat_more (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : ordinary c = true) (accept : acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i + 1) = some x → ordinary x = true) :
    (RepeatParser.layer im.base a p s (n + 1 + 1)).cat i =
      (do
        let tail ← (RepeatParser.layer im.base a p s (n + 1)).cat (i + 1)
        return ⟨(RepeatFrames.literal s.state.input i c).expr :: tail.expressions, tail.next⟩) := by
  let prev := RepeatParser.layer im.base a p s (n + 1)
  change RepeatParser.sequence im.base.number (cursor im) p s prev.leaf prev.cat i = _
  unfold RepeatParser.sequence
  dsimp only
  rw [literal_decision (cursor im) s i c read plain,
    RepeatFrames.project_plain im p s i c read plain accept look a n,
    Concatenation.admitted (cursor im).lexical.parser.base.concatenated]
  rfl

private theorem cat_bad (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : ordinary c = true) (accept : acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i + 1) = ['{','2']) (fits : 2 ≤ p.wordMax) :
    (RepeatParser.layer im.base a p s (n + 1 + 1)).cat i =
      .error (malformed s.state.input i) := by
  let prev := RepeatParser.layer im.base a p s (n + 1)
  change RepeatParser.sequence im.base.number (cursor im) p s prev.leaf prev.cat i = _
  unfold RepeatParser.sequence
  dsimp only
  rw [literal_decision (cursor im) s i c read plain,
    RepeatFrames.project_bad im p s i c read plain accept tail fits a n,
    Concatenation.admitted (cursor im).lexical.parser.base.concatenated]
  rfl

def seqAnswer (input : String) (i : Nat) (cs : List Char) (bad : Bool) : ParserSites.Result Sequence :=
  if bad then .error (malformed input (i + cs.length - 1))
  else .ok ⟨pieces input i cs, i + cs.length⟩

def scanAnswer (input : String) (start i : Nat) (parts : List Expr)
    (cs : List Char) (bad : Bool) : ParserSites.Result Parsed :=
  if bad then .error (malformed input (i + cs.length - 1))
  else .ok ⟨MatchRelB2MirGrammar.sourceConcat start (parts ++ pieces input i cs), i + cs.length⟩

/-- Paired induction over the unread letters. The imperative accumulator
can contain any initialized prefix, including the empty one. The old
sequence callback builds its list from the other end on return. -/
theorem scan_exact (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (call start fuel i : Nat) (parts : List Expr) (cs : List Char) (bad : Bool)
    (text : s.state.input.toList.drop i = cs ++ suffix bad)
    (live : bad = true → cs ≠ []) (ok : Admitted p cs)
    (fits : 2 ≤ p.wordMax) (room : cs.length + 1 ≤ fuel) :
    scan canonical im p s call start fuel i parts =
      some (ParserFrames.raw (scanAnswer s.state.input start i parts cs bad),
        children s.state.input i cs bad ++ [concatEvent call (parts.length + cs.length) bad]) ∧
    (RepeatParser.layer im.base a p s fuel).cat i = seqAnswer s.state.input i cs bad := by
  induction cs generalizing fuel i parts with
  | nil =>
    have good : bad = false := by cases bad <;> simp_all
    subst bad
    cases fuel with
    | zero => simp at room
    | succ n =>
      have eof : nextChar s.state.input i = none := by rw [head_drop, text]; rfl
      have stop := (eof_decision (cursor im) s i eof).1
      constructor
      · rw [scan]
        dsimp only
        rw [stop]
        simpa only [scanAnswer, children, pieces, List.append_nil, List.nil_append,
          List.length_nil, Nat.add_zero, Bool.false_eq_true, ite_false, ParserFrames.raw, Except.mapError]
          using finish_exact call start i parts
      · let prev := RepeatParser.layer im.base a p s n
        change RepeatParser.sequence im.base.number (cursor im) p s prev.leaf prev.cat i = _
        unfold RepeatParser.sequence
        dsimp only
        rw [stop]
        rfl
  | cons c cs ih =>
    obtain ⟨plain, accept⟩ := ok c (by simp)
    have rest : Admitted p cs := fun x hx => ok x (List.mem_cons_of_mem c hx)
    have read : nextChar s.state.input i = some c := by rw [head_drop, text]; rfl
    have tail := drop_step s.state.input i c (cs ++ suffix bad) text
    simp only [List.length_cons] at room
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 + 1 := ⟨fuel - 2, by omega⟩
    by_cases last : bad = true ∧ cs = []
    · obtain ⟨rfl, rfl⟩ := last
      rw [scan_bad im p s call start (n + 1) i parts c read plain accept tail fits,
        cat_bad im a p s n i c read plain accept tail fits]
      simp only [scanAnswer, children, seqAnswer, List.length_cons, List.length_nil,
        Nat.add_sub_cancel, and_self, ite_true, concatEvent, Nat.zero_add]
    · have keep : bad = true → cs ≠ [] := fun b e => last ⟨b,e⟩
      have look := admitted_lookahead s.state.input (i + 1) p cs bad tail keep rest
      obtain ⟨hscan,hcat⟩ := ih (n + 1) (i + 1) (parts ++ [(RepeatFrames.literal s.state.input i c).expr])
        tail keep rest (by omega)
      rw [scan_more im p s call start (n + 1) i parts c read plain accept look, hscan,
        cat_more im a p s n i c read plain accept look, hcat]
      have add (j : Nat) : j + 1 + cs.length = j + (cs.length + 1) := by omega
      simp only [prepend, Option.map_some, children, last, ite_false, scanAnswer,
        List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        add, List.append_assoc, List.cons_append, List.nil_append, pieces]
      cases bad <;> simp [seqAnswer, pieces, add, Bind.bind, Except.bind]
      rfl

private theorem branch_stop (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i : Nat) (eof : nextChar s.state.input i = none) :
    (RepeatParser.layer im.base a p s (n + 1)).branches i = .ok ⟨[],i⟩ := by
  let prev := RepeatParser.layer im.base a p s n
  change CursorRoute.branches (cursor im) s.state prev.cat prev.branches i = _
  unfold CursorRoute.branches
  dsimp only
  rw [(eof_decision (cursor im) s i eof).2]
  rfl

theorem layer_shape (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (fuel i : Nat) (cs : List Char) (bad : Bool)
    (text : s.state.input.toList.drop i = cs ++ suffix bad) (live : cs ≠ [])
    (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) (room : cs.length + 2 ≤ fuel) :
    (RepeatParser.layer im.base a p s fuel).alt i = expected s.state.input i cs bad := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 + 1 := ⟨fuel - 2, by omega⟩
  have cat := (scan_exact im a p s i 0 (n + 1) i [] cs bad text (fun _ => live) ok fits
    (by omega)).2
  let prev := RepeatParser.layer im.base a p s (n + 1)
  change CursorRoute.alternate (cursor im) s.state prev.cat prev.branches i = _
  unfold CursorRoute.alternate
  dsimp only
  rw [CursorRoute.offset_exact (cursor im) s.state s.entries,
    Parser.decode_exact (cursor im).lexical.parser.base.parsed, cat]
  cases bad with
  | true => rfl
  | false =>
    have eof : nextChar s.state.input (i + cs.length) = none := by
      rw [head_drop, ← List.drop_drop, text]
      simp [suffix]
    let first : Sequence := ⟨pieces s.state.input i cs,i + cs.length⟩
    change (show ParserSites.Result Parsed from do
      let rest ← prev.branches (i + cs.length)
      let node := concatNode s.state.input i first.next first.expressions
      match rest.expressions with
      | [] => return ⟨node,rest.next⟩
      | alts => return ⟨.alt (node :: alts) ⟨RustParserStream.currentOffset s.state.input i,
          RustParserStream.currentOffset s.state.input rest.next⟩,rest.next⟩) = _
    rw [branch_stop im a p s n _ eof]
    rfl

private theorem resume_ok (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat)
    (tree : Parsed) (events : List ParserFrames.Event) (eof : nextChar s.state.input tree.next = none) :
    resume canonical cur s i .allocation (some (.ok tree,events)) =
      some (.ok tree,events ++ [altEvent i false]) := by
  have ok : Parser.branchTarget cur.lexical.parser.base.parser.alternation.first "0" = some 6 := by
    rw [Parser.decode_exact cur.lexical.parser.base.parsed]
    rfl
  simp only [resume, ok, ite_true, (eof_decision cur s tree.next eof).2]
  rfl

private theorem resume_error (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat)
    (e : FrontendError) (events : List ParserFrames.Event) :
    resume canonical cur s i .allocation (some (.error e,events)) =
      some (.error e,events ++ [altEvent i true]) := by
  unfold resume
  rw [Parser.decode_exact cur.lexical.parser.base.parsed]
  rfl

/-- The returned tree has the actual child spans. In the malformed family,
the base of the last letter is never pushed. All earlier successful pushes
remain in register 4 until the failing concat exit releases it. -/
theorem run_shape {prog : Program} (check : ParserReleases.decode mir = some prog)
    (im : ParserFrames.Image mir) (p : Policy) (s : ClassRoute.Ready) (fuel i : Nat) (cs : List Char)
    (bad : Bool) (text : s.state.input.toList.drop i = cs ++ suffix bad) (live : cs ≠ [])
    (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) (room : cs.length + 2 ≤ fuel) :
    run prog im p s fuel i =
      some (ParserFrames.raw (expected s.state.input i cs bad), history s.state.input i cs bad) := by
  obtain rfl := (ParserReleases.decode_exact check).1
  cases fuel with
  | zero => omega
  | succ n =>
    have scanned := (scan_exact im MatchRelB2MirEndpoint.defaultAddress p s i
      (RustParserStream.currentOffset s.state.input i) n i [] cs bad text
      (fun _ => live) ok fits (by omega)).1
    rw [run]
    simp only [CursorRoute.offset_exact (cursor im) s.state s.entries, Bind.bind, Option.bind_some,
      scanned, List.length_nil, Nat.zero_add, history]
    cases bad with
    | true =>
      simp only [scanAnswer, expected, ite_true, ParserFrames.raw, Except.mapError, resume_error, List.append_assoc,
        List.cons_append, List.nil_append]
    | false =>
      have eof : nextChar s.state.input (i + cs.length) = none := by
        rw [head_drop, ← List.drop_drop, text]
        simp [suffix]
      have exactNode := MatchRelB2MirGrammar.concat_constructor s.state.input i (i + cs.length)
        (pieces s.state.input i cs) (pieces_end s.state.input i cs live)
      simp only [scanAnswer, expected, Bool.false_eq_true, ite_false, List.nil_append, exactNode,
        ParserFrames.raw, Except.mapError]
      let tree : Parsed := ⟨concatNode s.state.input i (i + cs.length) (pieces s.state.input i cs),
        i + cs.length⟩
      rw [resume_ok (cursor im) s i tree _ eof]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

theorem run_exact {prog : Program} (check : ParserReleases.decode mir = some prog)
    (im : ParserFrames.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (fuel i : Nat) (cs : List Char) (bad : Bool)
    (text : s.state.input.toList.drop i = cs ++ suffix bad) (live : cs ≠ [])
    (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) (room : cs.length + 2 ≤ fuel) :
    run prog im p s fuel i =
      some (ParserFrames.raw ((RepeatParser.layer im.base a p s fuel).alt i), history s.state.input i cs bad) := by
  rw [layer_shape im a p s fuel i cs bad text live ok fits room]
  exact run_shape check im p s fuel i cs bad text live ok fits room

end RegexRel.SourceMatch.Trust.VectorFrames
