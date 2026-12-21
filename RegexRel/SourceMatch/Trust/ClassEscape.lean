module

public import RegexRel.SourceMatch.Trust.Frontend

/-! The ordinary literal path and the two calls in parse_class_atom share
literal_expr. In the escape branch the ExprKind tag selects the class
fields to construct and decides whether the temporary still owns a value.
Each returning branch below checks its own continuation. Admission also
checks the surrounding bodies on the same captured image, including
argument order and the range and class-loop control.

The token projection reads the stream using the existing class scanner.
It preserves the first error even when lookahead has already established
a missing second endpoint. It uses the existing container, allocation,
UTF-8 and diagnostic rendering contracts, and assumes normal returns. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassEscape

open _root_.RegexRel.SourceMatch.Trust.Parser (branchTarget branchPairs uniqueLine literalBetween)
open PublicPin (pin56131 pin56705 pin57159 pin57855 pin58163)
open RustParserStream (peek bump sourceSpan)
open RustParserRecursive (Parsed)
open RustParserClass (ClassWalk)
open RustAstAdapter (Span)
open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem Escape)
open ParserSites (Result Hit Fault Layer)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)

structure Routes where
  atomSpan : Nat
  atomReturn : Nat
  exprReturn : Nat
  escapeReturn : Nat
  inside : Bool
  escaped : Nat
  escapedResult : Atom.Targets
  kind : Atom.Targets
  firstBracket : Nat
  literal : Nat
  cleanup : Atom.Targets
  dropEscaped : Nat
  raw : Nat
  rawResult : Atom.Targets
  dropRaw : Nat
  rawLiteral : Nat
  singleton : Nat
  deriving DecidableEq, Repr

def canonical : Routes :=
  ⟨69,71,11,63,true,16,[("0",18),("1",19),("otherwise",4)],
   [("1",22),("2",21),("otherwise",20)],12,23,[("2",32),("otherwise",33)],
   32,25,[("0",27),("1",28),("otherwise",4)],29,30,1⟩

def continuation (lines : List String) (call : String) : Option Nat := do
  let lead := "        " ++ call ++ " -> [return: bb"
  let text ← literalBetween (← uniqueLine lines lead) lead ", unwind unreachable];"
  text.toNat?

def candidate (mir : String) : Option Routes := do
  let rows := Artifact.rows mir
  let atom := Artifact.rows (pin56131.codeAt rows)
  let escaped := Artifact.rows (pin56705.codeAt rows)
  let lit := Artifact.rows (pin57159.codeAt rows)
  let cls := Artifact.rows (pin57855.codeAt rows)
  let single := Artifact.rows (pin58163.codeAt rows)
  let lead := "        _23 = Parser::<'_>::parse_escape(copy _1, const "
  let text ← literalBetween (← uniqueLine cls lead) lead ", unwind unreachable];"
  let [context,block] := text.splitOn ") -> [return: bb" | none
  let inside ← match context with
    | "true" => some true
    | "false" => some false
    | _ => none
  return ⟨← continuation atom "_87 = Span::new(copy _2, copy _11)",
    ← continuation atom "_0 = Parser::<'_>::literal_expr(move _86, copy _3, move _87)",
    ← continuation lit "_20 = Expr::new(move _21, copy _3)",
    ← continuation escaped "_0 = Parser::<'_>::literal_expr(move _58, move _59, copy _17)",
    inside,← block.toNat?,← branchPairs cls 24,← branchPairs cls 27,
    ← continuation cls "_19 = ClassAtom::literal(const ']', copy _14)",
    ← continuation cls "_29 = ClassAtom::literal(copy _28, move _30)",
    ← branchPairs cls 46,← continuation cls "drop((_21.0: ast::ExprKind))",
    ← continuation cls "_39 = Parser::<'_>::literal_expr(move _40, copy _5, copy _14)",
    ← branchPairs cls 41,← continuation cls "drop(_37)",
    ← continuation cls "_44 = ClassAtom::literal(copy _5, copy _14)",
    ← continuation single "_3 = CharSet::singleton(copy _1)"⟩

structure Image (mir : String) where
  base : RecursiveParser.Image mir
  routes : Routes
  extracted : candidate mir = some routes
  expected : routes = canonical

variable {mir : String}

def attach (base : RecursiveParser.Image mir) : Option (Image mir) :=
  match h : candidate mir with
  | none => none
  | some routes => if e : routes = canonical then some ⟨base,routes,h,e⟩ else none

def decode (mir : String) : Option (Image mir) :=
  (RecursiveParser.decode mir).bind attach

theorem attach_iff (base : RecursiveParser.Image mir) :
    (∃ image, attach base = some image ∧ image.base = base) ↔ candidate mir = some canonical := by
  constructor
  · rintro ⟨image,_,_⟩
    exact image.extracted.trans (congrArg some image.expected)
  · intro h
    unfold attach
    split
    · rename_i no
      rw [h] at no
      cases no
    · rename_i got
      have same := Option.some.inj (got.symm.trans h)
      simp only [same, ↓reduceDIte]
      exact ⟨_,rfl,rfl⟩

theorem bodies (image : Image mir) :
    PublicPin.Bound pin56131 (Artifact.rows mir) ∧
    ∀ body ∈ [pin56705,pin57159,pin57855,pin58163], PublicPin.Bound body (Artifact.rows mir) := by
  obtain ⟨_,atom,_,all,_⟩ := Atom.decode_iff.mp image.base.atomic
  refine ⟨atom,fun b member => all b ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp [Atom.sites,Atom.Escape.sites,ClassLoop.bodies]

/-- Other functions in a capture cannot silently change these operands.
The two admitted parsers may have different MIR texts. -/
theorem candidate_invariant {other : String} (one : RecursiveParser.Image mir)
    (two : RecursiveParser.Image other) : candidate mir = candidate other := by
  obtain ⟨_,a,_,e,_⟩ := Atom.decode_iff.mp one.atomic
  obtain ⟨_,b,_,f,_⟩ := Atom.decode_iff.mp two.atomic
  have equal (body : PublicPin.Body) (member : body ∈ Atom.sites) :
      body.codeAt (Artifact.rows mir) = body.codeAt (Artifact.rows other) :=
    (e body member).code.trans (f body member).code.symm
  unfold candidate
  dsimp only
  rw [a.code.trans b.code.symm,
    equal pin56705 (by simp [Atom.sites,Atom.Escape.sites]),
    equal pin57159 (by simp [Atom.sites,Atom.Escape.sites]),
    equal pin57855 (by simp [Atom.sites,ClassLoop.bodies]),
    equal pin58163 (by simp [Atom.sites,ClassLoop.bodies])]

/-- One successful extraction suffices to prove the new decoder admits
every already bound recursive parser. Each execution still decodes its
own five bodies. -/
theorem admission_stable {other : String} (image : Image mir) (base : RecursiveParser.Image other) :
    ∃ fresh, attach base = some fresh ∧ fresh.base = base ∧ fresh.routes = image.routes := by
  have extracted := (candidate_invariant base image.base).trans
    (image.extracted.trans (congrArg some image.expected))
  obtain ⟨fresh,got,bound⟩ := (attach_iff base).mpr extracted
  exact ⟨fresh,got,bound,fresh.expected.trans image.expected.symm⟩

theorem escape_program (image : Image mir) :
    image.base.atom.escapes = Atom.Escape.canonical :=
  congrArg Atom.Program.escapes (Atom.decode_iff.mp image.base.atomic).2.2.2.2

/-- Project the same Option<char> and singleton payload that the range
endpoint test reads. A moved set has no literal field. -/
structure Value where
  set : CharClass
  literalField : Option Char
  span : Span

def Value.ofEscape (span : Span) : Escape → Value
  | .literal c => ⟨literal c.toNat,some c,span⟩
  | .charSet set => ⟨set,none,span⟩

def Value.payload (v : Value) : Escape :=
  match v.literalField with
  | some c => .literal c
  | none => .charSet v.set

theorem payload_roundtrip (l : Span) (e : Escape) : (Value.ofEscape l e).payload = e := by
  cases e <;> rfl

/-- bb31 drops the residual literal expression. The moved CharSet takes
bb32 directly. A wrong return edge or invalid field choice is refused. -/
def transfer (r : Routes) (l : Span) : Escape → Option Value
  | .literal c =>
    if branchTarget r.kind "1" = some 22 ∧ r.singleton = 1 ∧ r.literal = 23 ∧
        branchTarget r.cleanup "otherwise" = some 33 ∧ r.dropEscaped = 32
    then some (Value.ofEscape l (.literal c)) else none
  | .charSet set =>
    if branchTarget r.kind "2" = some 21 ∧ branchTarget r.cleanup "2" = some 32
    then some (Value.ofEscape l (.charSet set)) else none

theorem transfer_exact (l : Span) (e : Escape) :
    transfer canonical l e = some (Value.ofEscape l e) := by
  cases e <;> rfl

theorem move_set {r : Routes} {l : Span} {set : CharClass} {value : Value}
    (done : transfer r l (.charSet set) = some value) :
    branchTarget r.cleanup "2" = some 32 ∧ value.set = set ∧ value.literalField = none ∧
    value.span = l := by
  rw [transfer] at done
  split at done
  · rename_i ok
    cases done
    exact ⟨ok.2,rfl,rfl,rfl⟩
  · contradiction

theorem retain_literal {r : Routes} {l : Span} {c : Char} {value : Value}
    (done : transfer r l (.literal c) = some value) :
    branchTarget r.cleanup "otherwise" = some 33 ∧ r.dropEscaped = 32 ∧
    value.set = literal c.toNat ∧ value.literalField = some c ∧ value.span = l := by
  rw [transfer] at done
  split at done
  · rename_i ok
    cases done
    exact ⟨ok.2.2.2.1,ok.2.2.2.2,rfl,rfl,rfl⟩
  · contradiction

/-- The literal callee rejects a scalar above the decoded ASCII cutoff.
The three contexts have different continuations for its result. -/
def callLiteral (r : Routes) (p : Atom.Escape.Program) (policy : Policy) (c : Char) :
    Option (Except Diagnostic Char) :=
  if Atom.Escape.literalAllowed p policy c then
    if r.exprReturn = 11 then some (.ok c) else none
  else some (.error .nonAlphabetLiteral)

theorem call_exact (policy : Policy) (c : Char) :
    callLiteral canonical Atom.Escape.canonical policy c =
      some (if RegexSourceLanguage.acceptsChar policy c then .ok c else .error .nonAlphabetLiteral) := by
  rw [callLiteral,Atom.Escape.literal_exact]
  cases RegexSourceLanguage.acceptsChar policy c <;> rfl

def ordinary (r : Routes) (p : Atom.Escape.Program) (policy : Policy)
    (s : String) (i : Nat) (c : Char) : Result Parsed :=
  let l := sourceSpan s i (i+1)
  if r.atomSpan = 69 ∧ r.atomReturn = 71 then
    match callLiteral r p policy c with
    | some (.ok x) => .ok ⟨.literal (RustDebugChar.ofChar x) l,i+1⟩
    | some (.error d) => .error ⟨⟨d,l⟩,ParserSites.lexical d l c⟩
    | none => .error (ParserSites.abortAt s i)
  else .error (ParserSites.abortAt s i)

theorem ordinary_exact (policy : Policy) (s : String) (i : Nat) (c : Char) :
    ordinary canonical Atom.Escape.canonical policy s i c =
      MatchRelB2MirFullParser.literalNode policy s i c := by
  simp only [ordinary,call_exact,MatchRelB2MirFullParser.literalNode,
    MatchRelB2MirLiteralRefine.captured_policy_literal]
  cases RegexSourceLanguage.acceptsChar policy c <;> rfl

/-- bb14 of parse_class_atom invokes parse_escape with its literal Boolean
operand. The scanner has already read the scalar after the slash. -/
def parseEscaped (r : Routes) (p : Atom.Escape.Program) (policy : Policy) (c : Char) :
    Option (Except Diagnostic Escape) :=
  if r.escaped = 16 ∧ branchTarget p.bumpResult "1" = some 10 then
    match Atom.Escape.dispatch p r.inside c with
    | .error d => some (.error d)
    | .ok (.charSet set) => some (.ok (.charSet set))
    | .ok (.literal x) =>
      if r.escapeReturn = 63 then
        (callLiteral r p policy x).map (fun value => value.map Escape.literal)
      else none
  else none

theorem parse_escaped_exact (policy : Policy) (first : Bool) (c : Char) :
    parseEscaped canonical Atom.Escape.canonical policy c =
      some ((ClassToken.escaped c).meaning policy first) := by
  rw [parseEscaped,ClassToken.meaning,Atom.Escape.dispatch_exact]
  simp only [show canonical.inside = true from rfl,show canonical.escaped = 16 from rfl,
    show branchTarget Atom.Escape.canonical.bumpResult "1" = some 10 from rfl,
    show canonical.escapeReturn = 63 from rfl, and_self,↓reduceIte]
  cases RegexSourceLanguage.escape true c with
  | error => rfl
  | ok v =>
    cases v with
    | charSet => rfl
    | literal x =>
      simp only [call_exact,Bind.bind,Except.bind]
      cases RegexSourceLanguage.acceptsChar policy x <;> rfl

def escapedResult (r : Routes) (l : Span) : Except Diagnostic Escape →
    Option (Except Diagnostic Value)
  | .error d =>
    if branchTarget r.escapedResult "1" = some 19 then some (.error d) else none
  | .ok e =>
    if branchTarget r.escapedResult "0" = some 18 then (transfer r l e).map Except.ok else none

theorem escaped_result_exact (l : Span) (v : Except Diagnostic Escape) :
    escapedResult canonical l v = some (v.map (Value.ofEscape l)) := by
  cases v with
  | error => rfl
  | ok e => cases e <;> rfl

/-- In bb27 the temporary Expr returned to the raw-atom path must be
dropped before the singleton is created from the original char. -/
def rawResult (r : Routes) (l : Span) (c : Char) : Except Diagnostic Char →
    Option (Except Diagnostic Value)
  | .error d =>
    if branchTarget r.rawResult "1" = some 28 then some (.error d) else none
  | .ok _ =>
    if branchTarget r.rawResult "0" = some 27 ∧ r.dropRaw = 29 ∧
        r.rawLiteral = 30 ∧ r.singleton = 1 then some (.ok (Value.ofEscape l (.literal c))) else none

def value (r : Routes) (p : Atom.Escape.Program) (policy : Policy) (first : Bool)
    (l : Span) : ClassToken → Option (Except Diagnostic Value)
  | .escaped c => (parseEscaped r p policy c).bind (escapedResult r l)
  | .raw c =>
    if c = '\\' then
      if branchTarget p.bumpResult "0" = some 11 then some (.error .trailingBackslash) else none
    else if c = ']' then
      if first then
        if r.firstBracket = 12 ∧ r.singleton = 1 then some (.ok (Value.ofEscape l (.literal c))) else none
      else some (.error .unterminatedClass)
    else if r.raw = 25 then (callLiteral r p policy c).bind (rawResult r l c)
    else none

theorem value_exact (policy : Policy) (first : Bool) (l : Span) (t : ClassToken) :
    value canonical Atom.Escape.canonical policy first l t =
      some ((t.meaning policy first).map (Value.ofEscape l)) := by
  cases t with
  | escaped c =>
    rw [value,parse_escaped_exact policy first,Option.bind_some,escaped_result_exact]
  | raw c =>
    by_cases slash : c = '\\'
    · subst c; rfl
    by_cases close : c = ']'
    · subst c
      have allowed : RegexSourceLanguage.acceptsChar policy ']' = true := by
        rw [← Atom.Escape.literal_exact]
        by_cases asc : policy.alphabet = .ascii <;>
          simp [Atom.Escape.literalAllowed,Atom.Escape.test,Atom.Escape.canonical,branchTarget,asc]
      cases first <;> simp [value,ClassToken.meaning,allowed,canonical,Except.map]
    · simp only [value,ClassToken.meaning,slash,close,false_and,↓reduceIte,call_exact]
      cases RegexSourceLanguage.acceptsChar policy c <;> rfl

/-- The source-level token and its byte range determine the exact
diagnostic. No unsupported control edge survives image admission. -/
def inspect (r : Routes) (p : Atom.Escape.Program) (policy : Policy)
    (first : Bool) (t : ClassToken) (l : Span) : Except Hit Escape :=
  match value r p policy first l t with
  | some (.ok v) => .ok v.payload
  | some (.error d) => .error ⟨d,ParserSites.lexical d l (ParserSites.code t)⟩
  | none => .error ⟨.missingAtom,(ParserSites.abortAt "" 0).report⟩

theorem inspect_exact (policy : Policy) (first : Bool) (t : ClassToken) (l : Span) :
    inspect canonical Atom.Escape.canonical policy first t l = ParserSites.inspectToken policy first t l := by
  rw [inspect,value_exact,ParserSites.inspectToken]
  cases t.meaning policy first with
  | error => rfl
  | ok e => exact congrArg Except.ok (payload_roundtrip l e)

theorem inspect_span {policy : Policy} {first : Bool} {t : ClassToken} {l : Span} {h : Hit}
    (image : Image mir)
    (failed : inspect image.routes image.base.atom.escapes policy first t l = .error h) :
    t.meaning policy first = .error h.why ∧ MatchCLI.locationOf h.output = MatchCLI.place l := by
  rw [image.expected,escape_program image,inspect_exact] at failed
  exact ParserSites.token_bad _ _ _ _ _ failed

/-- bb30 and bb48 return independently. A malformed left escape stops
before computing a range diagnostic or a right endpoint failure. -/
def interpret (r : Routes) (p : Atom.Escape.Program) (cfg : ClassLoop.Control)
    (policy : Policy) (s : String) (first : Bool) (i k : Nat) : ClassItem → Except Hit CharClass
  | .unit a => do
    match ← ClassLoop.resume cfg.left 31 32 (inspect r p policy first a (sourceSpan s i k)) with
    | .literal v => return literal v.toNat
    | .charSet t => return t
  | .range a b => do
    let j := i + a.spelling.length
    let x ← ClassLoop.resume cfg.left 31 32 (inspect r p policy first a (sourceSpan s i j))
    let y ← ClassLoop.resume cfg.right 49 50 (inspect r p policy false b (sourceSpan s (j+1) k))
    ClassLoop.combine cfg s i j k x y

theorem interpret_exact (cfg : ClassLoop.Control) (policy : Policy) (s : String)
    (first : Bool) (i k : Nat) (t : ClassItem) :
    interpret canonical Atom.Escape.canonical cfg policy s first i k t =
      ClassLoop.interpret cfg policy s first i k t := by
  cases t <;> simp only [interpret,ClassLoop.interpret,inspect_exact]; rfl

theorem range_left_before_right (image : Image mir) (policy : Policy) (s : String)
    (first : Bool) (i k : Nat) (a b : ClassToken) (h : Hit)
    (bad : inspect image.routes image.base.atom.escapes policy first a
      (sourceSpan s i (i+a.spelling.length)) = .error h) :
    interpret image.routes image.base.atom.escapes image.base.atom.brackets.cfg
      policy s first i k (.range a b) = .error h := by
  simp only [interpret,bad,image.base.atom.brackets.supported]; rfl

def incomplete (r : Routes) (p : Atom.Escape.Program) (cfg : ClassLoop.Control)
    (policy : Policy) (s : String) (first : Bool) (i : Nat) : Fault :=
  let old := RustParserLeaves.Failure.mk .trailingBackslash (sourceSpan s i s.toList.length)
  let trailing := fun offset => if branchTarget p.bumpResult "0" = some 11 then
      ParserSites.trailing s offset else (ParserSites.abortAt s offset).report
  match ClassLoop.token cfg.atom s (!first) i with
  | none => ⟨old,trailing i⟩
  | some (a,j) =>
    match inspect r p policy first a (sourceSpan s i j) with
    | .error h => ⟨old,h.output⟩
    | .ok _ => ⟨old,trailing (j+1)⟩

theorem incomplete_exact (policy : Policy) (s : String) (first : Bool) (i : Nat) :
    incomplete canonical Atom.Escape.canonical ClassLoop.control policy s first i =
      ParserSites.incomplete policy s first i := by
  simp only [incomplete,ParserSites.incomplete,show ClassLoop.control.atom = ClassLoop.atomControl from rfl,
    ClassLoop.token_exact,inspect_exact,show branchTarget Atom.Escape.canonical.bumpResult "0" = some 11 from rfl,
    ↓reduceIte]; rfl

theorem incomplete_priority (image : Image mir) (policy : Policy) (s : String)
    (first : Bool) (i j : Nat) (a : ClassToken) (d : Diagnostic)
    (token : RustParserClass.token s i = some (a,j)) (failed : a.meaning policy first = .error d) :
    (incomplete image.routes image.base.atom.escapes image.base.atom.brackets.cfg
      policy s first i).report = ParserSites.lexical d (sourceSpan s i j) (ParserSites.code a) := by
  rw [image.expected,escape_program image,image.base.atom.brackets.supported,incomplete_exact]
  exact ParserSites.earlier_fault _ _ _ _ _ _ _ token failed

/-- Every iteration inspects both endpoints through the decoded return
sites. Negative classes use the same scanner before complement. -/
def walk (image : Image mir) (policy : Policy) (s : String) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0,_,i => .error (ParserSites.bad .unterminatedClass (sourceSpan s start i)
      "unterminated character class")
  | n+1,seen,i =>
    let cfg := image.base.atom.brackets.cfg
    match ClassLoop.head cfg seen (peek s i) with
    | 17 => .error (ParserSites.bad .unterminatedClass (sourceSpan s start i)
        "unterminated character class")
    | 19 => .ok ⟨[],i+1⟩
    | 27 =>
      match ClassLoop.item cfg s seen i with
      | none => .error (incomplete image.routes image.base.atom.escapes cfg policy s (!seen) i)
      | some (tok,k) =>
        match interpret image.routes image.base.atom.escapes cfg policy s (!seen) i k tok with
        | .error hit => .error ⟨⟨hit.why,sourceSpan s i k⟩,hit.output⟩
        | .ok cls => (walk image policy s start n true k).map
            (fun tail => ⟨(tok,cls) :: tail.entries,tail.stop⟩)
    | _ => .error (ParserSites.abortAt s i)

theorem walk_exact (image : Image mir) (policy : Policy) (s : String)
    (start n : Nat) (seen : Bool) (i : Nat) :
    walk image policy s start n seen i = ClassLoop.walk ClassLoop.control policy s start n seen i := by
  induction n generalizing seen i with
  | zero => rfl
  | succ n ih =>
    rw [walk,ClassLoop.walk]
    simp only [image.expected,escape_program image,image.base.atom.brackets.supported,
      incomplete_exact,interpret_exact,ih]
    rfl

def entries (image : Image mir) (policy : Policy) (s : String) (i : Nat) :
    Result (Bool × ClassWalk) := do
  let invert := ClassLoop.negated image.base.atom.brackets.cfg s i
  let scanned ← walk image policy s i (s.toList.length+1) false (i + if invert then 2 else 1)
  return (invert,scanned)

theorem entries_exact (image : Image mir) (policy : Policy) (s : String) (i : Nat) :
    entries image policy s i = MatchRelB2MirClassCaptured.captured.entries policy s i := by
  rw [← ClassLoop.entries_exact ClassLoop.control rfl]
  simp only [entries,ClassLoop.entries,image.base.atom.brackets.supported,walk_exact]

open MatchRelA3Charset (pinnedUnion pinnedSubtract pinnedIntersect prepareCapturedClass)
open MatchRelB2MirEndpoint (confirmed confirmed_ok entries_trace scan_ranges)

/-- Decode the same shorthand table for the interval constructor and
for the earlier choice of ExprKind. -/
def lower (image : Image mir) (address : Address) (policy : Policy)
    (entry : ClassItem × CharClass) :
    Except (MatchRelA3Charset.Fault ⊕ MatchRelA3Charset.SetFault) (List Interval) := do
  let regular := RustCharsetAlphabet.encodeClass policy.alphabet entry.2
  match entry.1 with
  | .unit (.escaped c) =>
    let v ← Atom.Escape.ranges image.base.atom.escapes policy address c
    return v.getD regular
  | _ => return regular

theorem lower_exact (image : Image mir) (address : Address) (policy : Policy) :
    lower image address policy = MatchRelB2MirEndpoint.itemRanges address policy := by
  funext item
  rcases item with ⟨a,v⟩
  cases a with
  | range => rfl
  | unit t =>
    cases t with
    | raw => rfl
    | escaped =>
      simp only [lower,MatchRelB2MirEndpoint.itemRanges, escape_program image,Atom.Escape.ranges_exact]

theorem lower_all (image : Image mir) (address : Address) (policy : Policy)
    (s : String) (i : Nat) (invert : Bool) (scanned : ClassWalk)
    (ok : entries image policy s i = .ok (invert,scanned)) :
    scanned.entries.mapM (lower image address policy) =
      .ok (scanned.entries.map fun e => RustCharsetAlphabet.encodeClass policy.alphabet e.2) := by
  rw [lower_exact]
  rw [entries_exact] at ok
  exact scan_ranges address (entries_trace policy s i invert scanned ok)

def finish (image : Image mir) (address : Address) (policy : Policy)
    (s : String) (i : Nat) (invert : Bool) (scanned : ClassWalk)
    (ok : entries image policy s i = .ok (invert,scanned)) : List Interval :=
  let encoded := scanned.entries.mapM (lower image address policy)
  let success := lower_all image address policy s i invert scanned ok
  let intervals := confirmed encoded ⟨_,success⟩
  let result := prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect
    policy.alphabet invert intervals
  let valid : result = .ok (RustParserClass.finish policy invert scanned.entries) := by
    dsimp only [result,intervals]
    rw [confirmed_ok encoded _ success _]
    exact MatchRelA3Charset.captured_class_exact policy invert scanned.entries
      (MatchRelB2MirClassRefine.captured_class_entries policy s i invert scanned
        ((entries_exact image policy s i).symm.trans ok)).2
  confirmed result ⟨_,valid⟩

theorem finish_exact (image : Image mir) (address : Address) (policy : Policy)
    (s : String) (i : Nat) (invert : Bool) (scanned : ClassWalk)
    (ok : entries image policy s i = .ok (invert,scanned)) :
    finish image address policy s i invert scanned ok = RustParserClass.finish policy invert scanned.entries := by
  unfold finish
  apply confirmed_ok
  rw [confirmed_ok _ _ (lower_all image address policy s i invert scanned ok) _]
  exact MatchRelA3Charset.captured_class_exact policy invert scanned.entries
    (MatchRelB2MirClassRefine.captured_class_entries policy s i invert scanned
      ((entries_exact image policy s i).symm.trans ok)).2

def ranges (image : Image mir) (a : Address) (policy : Policy) (s : String) (i : Nat) :
    Result (List Interval × Nat) :=
  match h : entries image policy s i with
  | .error fault => .error fault
  | .ok (invert,scanned) => .ok (finish image a policy s i invert scanned h,scanned.stop)

theorem ranges_exact (image : Image mir) (a : Address) (policy : Policy) (s : String) (i : Nat) :
    ranges image a policy s i = MatchRelB2MirEndpoint.classResult a policy s i := by
  unfold ranges MatchRelB2MirEndpoint.classResult
  split
  · rename_i f read
    have same := (entries_exact image policy s i).symm.trans read
    split <;> rename_i h <;> rw [h] at same <;> cases same
    rfl
  · rename_i invert scanned read
    have same := (entries_exact image policy s i).symm.trans read
    rw [finish_exact]
    split
    · rename_i h
      rw [h] at same
      contradiction
    · rename_i inv rest h
      rw [h] at same
      cases same
      rw [MatchRelB2MirEndpoint.class_finish_exact,
        MatchRelD2MirClassBridge.source_class_finish_exact policy s i _ _ h]

def classNode (image : Image mir) (a : Address) (policy : Policy) (s : String) (i : Nat) : Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s i (ranges image a policy s i)
    ((ranges_exact image a policy s i).trans (MatchRelB2MirEndpoint.class_result_exact a policy s i))

theorem class_exact (image : Image mir) (a : Address) (policy : Policy) (s : String) (i : Nat) :
    classNode image a policy s i = ClassLoop.run image.base.atom.brackets a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s i _ _).symm

/-- The caller still uses the outer selector even for an ordinary scalar
that is not an explicit switch arm. -/
def dispatch (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (ch : Char) : Result Parsed :=
  let p := image.base.atom
  let span := sourceSpan s i (i+1)
  match p.select.target ch with
  | 17 => Atom.group p s alt i
  | 16 => classNode image address policy s i
  | 15 => .ok ⟨RustParserRecursive.dotNode policy span,i+1⟩
  | 14 => Atom.Escape.node p.escapes address policy s i
  | 13 => .ok ⟨.anchorStart span,i+1⟩
  | 12 => .ok ⟨.anchorEnd span,i+1⟩
  | 11 => .error ⟨⟨.missingAtom,span⟩,.invalid ⟨MatchCLI.place span,
      "quantifier " ++ MatchCLI.showChar ch ++ " has no preceding atom",.general⟩⟩
  | 10 => .error ⟨⟨.unmatchedGroup,span⟩,.invalid ⟨MatchCLI.place span,"unmatched ')'",.general⟩⟩
  | 9 => ordinary image.routes p.escapes policy s i ch
  | _ => .error (ParserSites.abortAt s i)

theorem dispatch_exact (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (ch : Char) :
    dispatch image address policy s alt i ch =
      Atom.dispatch image.base.atom address policy s alt i ch := by
  simp only [dispatch,Atom.dispatch,image.expected,escape_program image,ordinary_exact,class_exact]
  rfl

def atom (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  match (bump s i).1 with
  | none =>
    if branchTarget image.base.atom.initial "1" = some 6 then .error (Atom.missing s i)
    else .error (ParserSites.abortAt s i)
  | some first =>
    if branchTarget image.base.atom.initial "0" = some 5 then dispatch image address policy s alt i first.character
    else .error (ParserSites.abortAt s i)

theorem atom_exact (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) :
    atom image address policy s alt = Atom.run image.base.atom address policy s alt := by
  funext i
  simp only [atom,Atom.run,dispatch_exact]
  rfl

def layer (image : Image mir) (address : Address) (policy : Policy) (input : String) :
    Nat → Layer
  | 0 => ⟨fun i => .error (ParserSites.abortAt input i),fun i => .error (ParserSites.abortAt input i),
    fun i => .error (ParserSites.abortAt input i),fun i => .error (ParserSites.abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer image address policy input fuel
    ⟨atom image address policy input prev.alt,
     RecursiveParser.sequenceStep image.base policy input prev.leaf prev.cat,
     Parser.Alternation.branches image.base.parser.alternation input prev.cat prev.branches,
     Parser.Alternation.alternate image.base.parser.alternation input prev.cat prev.branches⟩

theorem all_depths (image : Image mir) (address : Address) (policy : Policy) (input : String)
    (fuel : Nat) : layer image address policy input fuel =
      RecursiveParser.layer image.base address policy input fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [layer, RecursiveParser.layer, ih]
    simp only [atom_exact]

def recurse (image : Image mir) (address : Address) (policy : Policy)
    (s : Parser.Cursor.State) : Except FrontendError (Parsed × Nat) :=
  match (layer image address policy s.input (6 * (s.input.toList.length + 1))).alt s.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x,x.next)

theorem recurse_exact (image : Image mir) (address : Address) (policy : Policy) :
    recurse image address policy = RecursiveParser.recurse image.base address policy := by
  funext s
  simp only [recurse,RecursiveParser.recurse,all_depths]
  rfl

def run (image : Image mir) (address : Address) (policy : Policy) (text : String) :
    Option (Except FrontendError Parsed) :=
  Parser.run image.base.parser (recurse image address policy)
    (RecursiveParser.Anchors.run image.base.boundary) text

theorem run_exact (image : Image mir) (address : Address) (policy : Policy) (text : String) :
    run image address policy text = RecursiveParser.run image.base address policy text := by
  rw [run,recurse_exact]; rfl

def parse (image : Image mir) (cfg : NativeConfig) :=
  run image MatchRelB2MirEndpoint.defaultAddress cfg.policy

theorem substitute (image : Image mir) (cfg : NativeConfig) (text : String) :
    parse image cfg text = RecursiveParser.parse image.base cfg text :=
  run_exact image _ _ text

theorem parse_exact (image : Image mir) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    parse image cfg text = some (Parse.run cfg text) :=
  (substitute image cfg text).trans (RecursiveParser.parse_exact image.base cfg text width)

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

/-- Original strings are retained. The right parser is called only on
successful return from the left, before either NFA is constructed. -/
def read (image : Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty t => do
    match ← parse image cfg t with
    | .error e => return .error (frontendFailure .regex e)
    | .ok a => return .ok (.single (.source t a.expr))
  | .pair k l r => do
    match ← parse image cfg l with
    | .error e => return .error (frontendFailure .left e)
    | .ok a =>
      match ← parse image cfg r with
      | .error e => return .error (frontendFailure .right e)
      | .ok b => return .ok (.paired k (.source l a.expr) (.source r b.expr))

theorem read_exact (image : Image mir) (cfg : NativeConfig) (x : Request)
    (frontend : Frontend.Image mir) (same : image.base = frontend.grammar) :
    read image cfg x = Frontend.read frontend cfg x := by
  cases x <;> simp only [read,Frontend.read,substitute,same] <;> rfl

theorem left_failure (image : Image mir) (cfg : NativeConfig)
    (k : RustSearchMachine.ProductQuery) (l r : String)
    (width : l.utf8ByteSize < 2^64) {error} (failure : Parse.run cfg l = .error error) :
    read image cfg (.pair k l r) = some (.error (frontendFailure .left error)) := by
  simp [read,parse_exact image cfg l width,failure]

theorem right_failure (image : Image mir) (cfg : NativeConfig)
    (k : RustSearchMachine.ProductQuery) (l r : String)
    (width : l.utf8ByteSize < 2^64) (size : r.utf8ByteSize < 2^64) {tree error}
    (first : Parse.run cfg l = .ok tree) (failure : Parse.run cfg r = .error error) :
    read image cfg (.pair k l r) = some (.error (frontendFailure .right error)) := by
  simp [read,parse_exact image cfg l width,parse_exact image cfg r size,first,failure]

end RegexRel.SourceMatch.Trust.ClassEscape
