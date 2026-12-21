module
public import RegexRel.SourceMatch.Trust.Parser
public import RegexRel.SourceMatch.Trust.Repetition

/-!
# Atom selection and grouped subexpressions in the pinned parser

The parser resumes at the cursor returned by its alternation callback. The
decoded program directs the initial Result, the full character switch, the
group prefix guard, the inner Result, the closing bump and the closing test.
A malformed candidate can be inspected before checking its pin. Admission
requires the original blocks of both parse_atom and its missing-input closure.

This is a normal-return projection. Bump, peek and UTF-8 widths use the stream
semantics. Bracket syntax enters the checked ClassLoop program. Escapes
execute the two switches and class-sensitive guards below. Character set
primitives, formatting, AST allocation and drop retain endpoint contracts.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Atom

open _root_.RegexRel.SourceMatch.Trust.Parser (branchTarget branchPairs uniqueLine literalBetween)
open PublicPin (pin56131 pin56668)
open MatchRelB2MirEndpoint (Address)
open RustParserStream (Entry bump peek sourceSpan currentOffset)
open RustParserRecursive (Parsed nextChar)
open ParserSites (Result abortAt decline)
open RegexSourceLanguage (Policy)

abbrev Targets := List (String × Nat)

structure Table where
  arms : List (Char × Nat)
  fallback : Nat
  deriving DecidableEq, Repr

def lookup (ch : Char) (fallback : Nat) : List (Char × Nat) → Nat
  | [] => fallback
  | (key,label) :: rest => if ch = key then label else lookup ch fallback rest

def Table.target (t : Table) (ch : Char) : Nat := lookup ch t.fallback t.arms

def arm (s : String) : Option (Char × Nat) := do
  let [code,label] := s.splitOn ": bb" | none
  let k ← code.toNat?
  let c := Char.ofNat k
  if c.toNat = k then return (c,← label.toNat?) else none

def parseTable (lead line : String) : Option Table := do
  let text ← literalBetween line lead "];"
  let [keys,other] := text.splitOn ", otherwise: bb" | none
  return ⟨← (keys.splitOn ", ").mapM arm, ← other.toNat?⟩

def table (lines : List String) (operand : String) : Option Table := do
  let lead := "        switchInt(copy " ++ operand ++ ") -> ["
  parseTable lead (← uniqueLine lines lead)

namespace Escape

open PublicPin (pin56705 pin57145 pin57159 pin57271)
open RegexSourceLanguage (Diagnostic escapedPunctuation)
open RustParserLeaves (Failure ReadLeaf)
open MatchRelB2MirShorthand (ClassCall)

structure Program where
  bumpResult : Targets
  shorthand : Table
  setTest : Targets
  plain : Table
  lower : Targets
  upper : Targets
  inClass : List Targets
  alphabet : Targets
  cutoff : Nat
  width : Targets
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨[("1",10),("0",11),("otherwise",64)],
   ⟨[('d',21),('D',20),('w',19),('W',18),('s',17),('S',16)],15⟩,
   [("1",32),("0",34),("otherwise",64)],
   ⟨[('n',48),('r',47),('t',46),('0',45),('b',44),('A',43),('z',42),('Z',41),('G',40)] ++
     escapedPunctuation.map (fun c => (c,39)),36⟩,
   [("0",35),("otherwise",38)], [("0",35),("otherwise",37)],
   [ [("0",54),("otherwise",35)], [("0",54),("otherwise",35)],
     [("0",54),("otherwise",35)], [("0",54),("otherwise",35)],
     [("0",51),("otherwise",50)], [("0",52),("otherwise",35)] ],
   [("0",10),("otherwise",2)],127,[("0",10),("otherwise",3)]⟩

def candidateRows (image : List String) : Option Program := do
  let lines := Artifact.rows (pin56705.codeAt image)
  let literal := Artifact.rows (pin57159.codeAt image)
  let lead := "        switchInt(copy _14) -> ["
  let [short,plain] := lines.filter (·.startsWith lead) | none
  let contexts ← (lines.filter (·.startsWith "        switchInt(copy _2) -> [")).mapM
    (fun line => branchPairs [line.replace "copy _2" "move _2"] 2)
  let start := "        _7 = Gt(move _8, const "
  let cutoff ← literalBetween (← uniqueLine literal start) start "_u32);"
  return ⟨← branchPairs lines 16,← parseTable lead short,← branchPairs lines 37,
    ← parseTable lead plain,← branchPairs lines 42,← branchPairs lines 43,
    contexts,← branchPairs literal 4,← cutoff.toNat?,← branchPairs literal 7⟩

def sites := [pin56705,pin57145,pin57159,pin57271]

def select (p : Program) (ch : Char) : Option (ClassCall × Bool) :=
  match p.shorthand.target ch with
  | 21 => some (.digits,false)
  | 20 => some (.digits,true)
  | 19 => some (.word,false)
  | 18 => some (.word,true)
  | 17 => some (.space,false)
  | 16 => some (.space,true)
  | _ => none

theorem select_exact (ch : Char) :
    select canonical ch = MatchRelB2MirShorthandCaptured.captured.select ch := by
  rw [MatchRelB2MirShorthandCaptured.captured_operands]
  by_cases a : ch = 'd'
  · subst ch; rfl
  by_cases b : ch = 'D'
  · subst ch; rfl
  by_cases c : ch = 'w'
  · subst ch; rfl
  by_cases d : ch = 'W'
  · subst ch; rfl
  by_cases e : ch = 's'
  · subst ch; rfl
  by_cases f : ch = 'S'
  · subst ch; rfl
  simp [select,canonical,Table.target,lookup,MatchRelB2MirShorthand.Plan.select,
    MatchRelB2MirShorthand.standard,a,b,c,d,e,f]

def test (targets : Targets) (yes : Bool) : Option Nat :=
  branchTarget targets (if yes then "otherwise" else "0")

def context (p : Program) (idx : Nat) (inside : Bool) : Option Nat :=
  p.inClass[idx]?.bind (fun targets => test targets inside)

/-- bb36–38 distinguish a backreference from an unrecognized escape.
The guard cascade in bb40–44 and bb51 depends on the class context. -/
def plain (p : Program) (inside : Bool) (ch : Char) : Except Diagnostic RegexSourceLanguage.Escape :=
  let assertion : Except Diagnostic RegexSourceLanguage.Escape := .error .assertion
  let unknown : Except Diagnostic RegexSourceLanguage.Escape := .error .unknownEscape
  match p.plain.target ch with
  | 48 => .ok (.literal '\n')
  | 47 => .ok (.literal '\r')
  | 46 => .ok (.literal '\t')
  | 45 => .ok (.literal (Char.ofNat 0))
  | 44 =>
    match context p 4 inside with
    | some 50 => .ok (.literal (Char.ofNat 8))
    | some 51 => if context p 5 inside = some 52 then assertion else unknown
    | _ => unknown
  | 39 => .ok (.literal ch)
  | 36 =>
    if test p.lower (decide ('1' ≤ ch)) = some 38 ∧ test p.upper (decide (ch ≤ '9')) = some 37
    then .error .backreference else unknown
  | n => if context p (n - 40) inside = some 54 then assertion else unknown

def dispatch (p : Program) (inside : Bool) (ch : Char) : Except Diagnostic RegexSourceLanguage.Escape :=
  match select p ch with
  | some (call,negate) =>
    if branchTarget p.setTest "1" = some 32 then
      .ok (.charSet (if negate then .complement call.logical else call.logical))
    else .error .unknownEscape
  | none => if branchTarget p.setTest "0" = some 34 then plain p inside ch else .error .unknownEscape

theorem punctuation (xs : List Char) (ch : Char) :
    lookup ch 36 (xs.map (fun c => (c,39))) = if xs.contains ch then 39 else 36 := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    by_cases eq : ch = head <;> simp [lookup,ih,eq]

theorem ordinary_target (ch : Char) (h : ch ∉ ['n','r','t','0','b','A','z','Z','G']) :
    canonical.plain.target ch = if escapedPunctuation.contains ch then 39 else 36 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rcases h with ⟨a,b,c,d,e,f,g,h,i⟩
  simp [canonical,Table.target,List.cons_append,lookup,a,b,c,d,e,f,g,h,i,punctuation]

set_option maxHeartbeats 1000000 in
theorem dispatch_exact (inside : Bool) (ch : Char) :
    dispatch canonical inside ch = RegexSourceLanguage.escape inside ch := by
  have ordinary (letter : Char) (h : letter ∉ ['d','D','w','W','s','S','n','r','t','0','b']) :
      dispatch canonical inside letter =
        (if escapedPunctuation.contains letter then .ok (.literal letter)
        else if '1' ≤ letter ∧ letter ≤ '9' then .error .backreference
        else if !inside && ['A','z','Z','G'].contains letter then .error .assertion
        else .error .unknownEscape) := by
    by_cases a : letter = 'A'
    · subst letter; cases inside <;> rfl
    by_cases b : letter = 'z'
    · subst letter; cases inside <;> rfl
    by_cases c : letter = 'Z'
    · subst letter; cases inside <;> rfl
    by_cases d : letter = 'G'
    · subst letter; cases inside <;> rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    rcases h with ⟨hd,hD,hw,hW,hs,hS,hn,hr,ht,hz,hb⟩
    have plainTag := ordinary_target letter (by simp [hn,hr,ht,hz,hb,a,b,c,d])
    have noneTag : select canonical letter = none := by
      simp [select,canonical,Table.target,lookup,hd,hD,hw,hW,hs,hS]
    rw [dispatch,noneTag]
    change plain canonical inside letter = _
    rw [plain,plainTag]
    by_cases punct : escapedPunctuation.contains letter = true
    · rw [ite_eq_left punct,ite_eq_left punct]; rfl
    rw [ite_eq_right punct,ite_eq_right punct]
    by_cases lo : '1' ≤ letter <;> by_cases hi : letter ≤ '9' <;>
      simp [test,canonical,lo,hi,branchTarget,a,b,c,d]
  unfold RegexSourceLanguage.escape
  split
  all_goals try rfl
  · cases inside <;> rfl
  · apply ordinary
    simp_all

def literalAllowed (p : Program) (policy : Policy) (ch : Char) : Bool :=
  match test p.alphabet (decide (policy.alphabet = .ascii)) with
  | some 10 => true
  | some 2 => decide (test p.width (decide (p.cutoff < ch.toNat)) = some 10)
  | _ => false

theorem literal_exact (policy : Policy) (ch : Char) :
    literalAllowed canonical policy ch = RegexSourceLanguage.acceptsChar policy ch := by
  rw [← MatchRelB2MirLiteral.standard_accepts]
  by_cases ascii : policy.alphabet = .ascii <;> by_cases wide : 127 < ch.toNat <;>
    simp [literalAllowed,canonical,test,branchTarget,ascii,wide,MatchRelB2MirLiteral.standard,
      MatchRelB2MirLiteral.LiteralPlan.rejects]

/-- The caller has consumed the slash. This is also the leaf service for
a class-aware call at an arbitrary cursor. -/
def read (p : Program) (policy : Policy) (inside : Bool) (s : String) (cursor : Nat) :
    Except Failure ReadLeaf :=
  match peek s cursor with
  | none =>
    let reason := if branchTarget p.bumpResult "0" = some 11 then Diagnostic.trailingBackslash
      else .unknownEscape
    .error ⟨reason,sourceSpan s (cursor - 1) cursor⟩
  | some e =>
    let span := sourceSpan s (cursor - 1) (cursor + 1)
    if branchTarget p.bumpResult "1" = some 10 then
      match dispatch p inside e.character with
      | .error reason => .error ⟨reason,span⟩
      | .ok (.literal ch) =>
        if literalAllowed p policy ch then .ok ⟨.literal ch,span,cursor + 1⟩
        else .error ⟨.nonAlphabetLiteral,span⟩
      | .ok (.charSet set) => .ok ⟨.charSet set,span,cursor + 1⟩
    else .error ⟨.unknownEscape,span⟩

theorem read_exact (policy : Policy) (inside : Bool) (s : String) (cursor : Nat) :
    read canonical policy inside s cursor = RustParserLeaves.parseEscape policy inside s cursor := by
  unfold read RustParserLeaves.parseEscape
  cases peek s cursor with
  | none => rfl
  | some e =>
    simp only [show branchTarget canonical.bumpResult "1" = some 10 from rfl,
      ite_true,dispatch_exact,literal_exact,RustParserLeaves.literal]
    cases RegexSourceLanguage.escape inside e.character with
    | error => rfl
    | ok x => cases x <;> rfl

open MatchRelA3Charset (Fault SetFault complementCaptured pinnedSubtract)
open MatchRelB2MirShorthandRefine (NativeLeaf)
open MatchRelB2MirEndpoint (confirmed confirmed_ok native_shape makeParsed)

/-- The branches taking complements must use the alphabet from this
invocation, and the same allocator address as positive shorthands. -/
def ranges (p : Program) (policy : Policy) (address : Address) (ch : Char) :
    Except (Fault ⊕ SetFault) (Option (List Interval)) := do
  match select p ch with
  | none => pure none
  | some (call,negate) =>
    let values ← (call.construct (some address.value)).mapError Sum.inl
    if negate then some <$> (complementCaptured pinnedSubtract policy.alphabet values).mapError Sum.inr
    else pure (some values)

theorem ranges_exact (policy : Policy) (address : Address) (ch : Char) :
    ranges canonical policy address ch =
      MatchRelB2MirShorthandCaptured.captured.run policy (some address.value) ch := by
  rw [ranges,select_exact,MatchRelB2MirShorthand.Plan.run]
  cases MatchRelB2MirShorthandCaptured.captured.select ch <;> rfl

def nativeRead (p : Program) (address : Address) (policy : Policy) (inside : Bool)
    (s : String) (cursor : Nat) : Except (Fault ⊕ SetFault) (Except Failure NativeLeaf) := do
  match peek s cursor with
  | none => pure ((read p policy inside s cursor).map (NativeLeaf.encode policy))
  | some e =>
    let selected ← ranges p policy address e.character
    match selected with
    | none => pure ((read p policy inside s cursor).map (NativeLeaf.encode policy))
    | some values => pure (.ok ⟨.inr values,sourceSpan s (cursor - 1) (cursor + 1),cursor + 1⟩)

theorem native_exact {p : Program} (ok : p = canonical) (address : Address)
    (policy : Policy) (inside : Bool) (s : String) (cursor : Nat) :
    nativeRead p address policy inside s cursor =
      .ok ((RustParserLeaves.parseEscape policy inside s cursor).map (NativeLeaf.encode policy)) := by
  subst p
  rw [← MatchRelB2MirShorthandRefine.native_read_exact policy address.value address.aligned address.live]
  unfold nativeRead MatchRelB2MirShorthandRefine.read
  cases peek s cursor <;>
    simp only [read_exact,ranges_exact,MatchRelB2MirEscapeRefine.captured_read]
  congr 1

def leaf (p : Program) (ok : p = canonical) (address : Address)
    (policy : Policy) (s : String) (i : Nat) : Except Failure Parsed :=
  let result := nativeRead p address policy false s (i+1)
  let proof := native_exact ok address policy false s (i+1)
  let observed := confirmed result ⟨_,proof⟩
  makeParsed observed (fun x rs found eq =>
    native_shape policy s (i+1) x ((confirmed_ok result _ proof _).symm.trans found) rs eq)

theorem leaf_exact (address : Address) (policy : Policy) (s : String) (i : Nat) :
    leaf canonical rfl address policy s i = MatchRelB2MirEndpoint.escapeBody address policy s i := by
  have agree : nativeRead canonical address policy false s (i+1) =
      MatchRelB2MirShorthandRefine.read policy (some address.value) false s (i+1) :=
    (native_exact rfl ..).trans
      (MatchRelB2MirShorthandRefine.native_read_exact policy address.value address.aligned address.live
        false s (i+1)).symm
  simp only [leaf,MatchRelB2MirEndpoint.escapeBody,agree]

def node (p : Program) (address : Address) (policy : Policy) (s : String) (i : Nat) : Result Parsed :=
  if ok : p = canonical then
    ParserSites.annotate (fun e => ParserSites.lexical e.reason e.span ((nextChar s (i+1)).getD '\\'))
      (leaf p ok address policy s i)
  else .error (abortAt s i)

theorem node_exact (address : Address) (policy : Policy) (s : String) (i : Nat) :
    node canonical address policy s i = MatchRelB2MirEndpoint.escapeNode address policy s i := by
  rw [node,dite_eq_left rfl,leaf_exact]; rfl

end Escape

structure Program where
  initial : Targets
  select : Table
  look : Targets
  marker : Table
  guardBranch : Targets
  child : Targets
  lastBump : Targets
  closer : Char
  different : Targets
  escapes : Escape.Program
  brackets : ClassLoop.Program
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨[("0",5),("1",6),("otherwise",4)],
   ⟨[('(',17),('[',16),('.',15),('\\',14),('^',13),('$',12),('*',11),
      ('+',11),('?',11),('{',11),(')',10)],9⟩,
   [("1",20),("0",19),("otherwise",4)], ⟨[('?',21)],19⟩,
   [("0",30),("otherwise",23)], [("0",33),("1",34),("otherwise",4)],
   [("1",39),("0",40),("otherwise",4)], ')', [("0",50),("otherwise",41)],Escape.canonical,ClassLoop.canonical⟩

def candidateRows (image : List String) : Option Program := do
  let lines := Artifact.rows (pin56131.codeAt image)
  let lead := "        _41 = Ne(copy _38, const '"
  let token ← literalBetween (← uniqueLine lines lead) lead "');"
  let [close] := token.toList | none
  let cfg ← ClassLoop.candidate image
  let brackets ← if h : cfg = ClassLoop.control then some (ClassLoop.Program.mk cfg h) else none
  return ⟨← branchPairs lines 8, ← table lines "_3", ← branchPairs lines 17,
    ← table lines "(((_15 as Some).0: (usize, char)).1: char)", ← branchPairs lines 14,
    ← branchPairs lines 31, ← branchPairs lines 40, close, ← branchPairs lines 41, ← Escape.candidateRows image, brackets⟩

def sites := Escape.sites ++ ClassLoop.bodies

def candidate (mir : String) := candidateRows (Artifact.rows mir)

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let p ← candidateRows image
  if pin56131.check image && pin56668.check image && sites.all (·.check image) && decide (p = canonical)
    then some p else none

theorem decode_iff {mir : String} {p : Program} :
    decode mir = some p ↔ candidate mir = some p ∧
      PublicPin.Bound pin56131 (Artifact.rows mir) ∧ PublicPin.Bound pin56668 (Artifact.rows mir) ∧
      (∀ b ∈ sites, PublicPin.Bound b (Artifact.rows mir)) ∧ p = canonical := by
  unfold decode candidate
  simp only [Bind.bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,read,good⟩
    split at good
    · rename_i pin
      cases good
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,PublicPin.Body.check_iff] at pin
      exact ⟨read,pin.1.1.1,pin.1.1.2,pin.1.2,pin.2⟩
    · contradiction
  · rintro ⟨read,body,closure,extras,equal⟩
    refine ⟨p,read,?_⟩
    split
    · rfl
    · rename_i denied
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,PublicPin.Body.check_iff] at denied
      exact False.elim (denied ⟨⟨⟨body,closure⟩,extras⟩,equal⟩)

/-- bb18, bb20 and bb22 use the peek discriminant and payload. A missing
second scalar falls through to parse_alt, just like a non-question mark. -/
def groupTarget (p : Program) (next : Option Char) : Option Nat :=
  let test := match next with
    | none => branchTarget p.look "0"
    | some c => if branchTarget p.look "1" = some 20 then some (p.marker.target c) else none
  match test with
  | some 19 => branchTarget p.guardBranch "0"
  | some 21 => branchTarget p.guardBranch "otherwise"
  | _ => none

theorem group_target_exact (next : Option Char) :
    groupTarget canonical next = if next = some '?' then some 23 else some 30 := by
  cases next with
  | none => rfl
  | some ch =>
    by_cases same : ch = '?'
    · subst ch; rfl
    · simp [groupTarget,canonical,branchTarget,Table.target,lookup,same]

/-- bb38 branches on the second bump. bb39 compares the returned scalar
with the decoded closer. The accepted case takes the child's kind and gives
it the group's span, while a wrong closer is localized to that one scalar. -/
def groupEnd (p : Program) (s : String) (i : Nat) (x : Parsed) : Result Parsed :=
  let raw := RustParserLeaves.Failure.mk .unmatchedGroup (sourceSpan s i x.next)
  match bump s x.next with
  | (none,_) =>
    if branchTarget p.lastBump "0" = some 40 then
      .error ⟨raw, .invalid ⟨MatchCLI.place ⟨currentOffset s i,s.utf8ByteSize⟩,
        "unterminated group",.general⟩⟩
    else .error (abortAt s i)
  | (some last,cursor) =>
    if branchTarget p.lastBump "1" = some 39 then
      let tag := if last.character = p.closer then "0" else "otherwise"
      match branchTarget p.different tag with
      | some 50 => .ok ⟨x.expr.withSpan ⟨currentOffset s i,last.offset + 1⟩,cursor⟩
      | some 41 => .error ⟨raw, .invalid ⟨MatchCLI.place
          ⟨last.offset,last.offset + last.character.utf8Size⟩,
          "expected ')', found " ++ MatchCLI.showChar last.character,.general⟩⟩
      | _ => .error (abortAt s i)
    else .error (abortAt s i)

theorem group_end_exact (s : String) (i : Nat) (x : Parsed) :
    groupEnd canonical s i x = ParserSites.groupEnd s i x := by
  rw [← MatchRelB2MirGroup.close_exact]
  unfold groupEnd MatchRelB2MirGroup.EndPlan.run
  cases bump s x.next with
  | mk oc cursor =>
    cases oc with
    | none => rfl
    | some last =>
      by_cases close : last.character = ')' <;>
        simp [canonical,MatchRelB2MirGroup.standard,close,branchTarget]

def group (p : Program) (s : String) (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  match groupTarget p (nextChar s (i + 1)) with
  | some 23 => .error (decline .groupPrefix (sourceSpan s i (i+2))
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)
  | some 30 =>
    match alt (i+1) with
    | .error fault => if branchTarget p.child "1" = some 34 then .error fault else .error (abortAt s i)
    | .ok child => if branchTarget p.child "0" = some 33 then groupEnd p s i child else .error (abortAt s i)
  | _ => .error (abortAt s i)

theorem group_exact (s : String) (alt : Nat → Result Parsed) (i : Nat) :
    group canonical s alt i = ParserSites.groupAt s alt i := by
  rw [group,group_target_exact,ParserSites.groupAt]
  by_cases mark : nextChar s (i+1) = some '?'
  · rw [ite_eq_left mark,ite_eq_left mark]; rfl
  · rw [ite_eq_right mark,ite_eq_right mark]
    cases alt (i+1) with
    | error => rfl
    | ok x => exact group_end_exact s i x

/-- The same callback receives the cursor following the opening parenthesis.
A child failure takes bb34 directly, without trying the closing bump. -/
theorem child_failure {mir : String} {p : Program} (ok : decode mir = some p)
    {s : String} {alt : Nat → Result Parsed} {i : Nat} {fault : ParserSites.Fault}
    (plain : nextChar s (i + 1) ≠ some '?') (failed : alt (i + 1) = .error fault) :
    group p s alt i = .error fault := by
  rw [(decode_iff.mp ok).2.2.2.2,group_exact]
  exact ParserSites.group_bubble s alt i plain fault failed

def dispatch (p : Program) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (ch : Char) : Result Parsed :=
  let span := sourceSpan s i (i+1)
  match p.select.target ch with
  | 17 => group p s alt i
  | 16 => ClassLoop.run p.brackets address policy s i
  | 15 => .ok ⟨RustParserRecursive.dotNode policy span,i+1⟩
  | 14 => Escape.node p.escapes address policy s i
  | 13 => .ok ⟨.anchorStart span,i+1⟩
  | 12 => .ok ⟨.anchorEnd span,i+1⟩
  | 11 => .error ⟨⟨.missingAtom,span⟩,.invalid ⟨MatchCLI.place span,
      "quantifier " ++ MatchCLI.showChar ch ++ " has no preceding atom",.general⟩⟩
  | 10 => .error ⟨⟨.unmatchedGroup,span⟩,.invalid ⟨MatchCLI.place span,"unmatched ')'",.general⟩⟩
  | 9 => MatchRelB2MirFullParser.literalNode policy s i ch
  | _ => .error (abortAt s i)

/-- This law also covers a direct atom call on a vertical bar. The
concatenation loop normally exits before issuing such a call. -/
theorem dispatch_exact (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (ch : Char) :
    dispatch canonical address policy s alt i ch =
      if ch = '[' then MatchRelB2MirEndpoint.classNode address policy s i
      else if ch = '\\' then MatchRelB2MirEndpoint.escapeNode address policy s i
      else if ch = '(' then ParserSites.groupAt s alt i
      else ParserSites.leafAt policy s i ch := by
  by_cases ha : ch = '('
  · subst ch; exact group_exact s alt i
  by_cases hb : ch = '['
  · subst ch; exact ClassLoop.run_canonical address policy s i
  by_cases hc : ch = '.'
  · subst ch; rfl
  by_cases hd : ch = '\\'
  · subst ch; exact Escape.node_exact address policy s i
  by_cases he : ch = '^'
  · subst ch; rfl
  by_cases hf : ch = '$'
  · subst ch; rfl
  by_cases hg : ch = '*'
  · subst ch; rfl
  by_cases hh : ch = '+'
  · subst ch; rfl
  by_cases hi : ch = '?'
  · subst ch; rfl
  by_cases hj : ch = '{'
  · subst ch; rfl
  by_cases hk : ch = ')'
  · subst ch; rfl
  have target : canonical.select.target ch = 9 := by
    simp [Table.target,canonical,lookup,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk]
  rw [dispatch,target,ite_eq_right hb,ite_eq_right hd,ite_eq_right ha]
  change MatchRelB2MirFullParser.literalNode policy s i ch = _
  by_cases bar : ch = '|'
  · subst ch
    rw [MatchRelB2MirFullParser.literalNode,MatchRelB2MirLiteralRefine.captured_policy_literal]
    rcases policy with ⟨a,b,c,d⟩
    cases a <;> rfl
  apply MatchRelB2MirFullParser.ordinary_leaf
  simp [RegexSourceLanguage.ordinary,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,bar]

def missing (s : String) (i : Nat) : ParserSites.Fault :=
  ⟨RustParserRecursive.fuelRefusal s i,
    .invalid ⟨MatchCLI.place ⟨s.utf8ByteSize,s.utf8ByteSize⟩,"expected a regex atom",.general⟩⟩

theorem missing_at_end {s : String} {i : Nat} (eof : peek s i = none) :
    missing s i = abortAt s i := by
  have atEnd := (RustParserStream.bump_refuses_end s i ((RustParserStream.end_of_input ..).mp eof)).2
  simp [missing,abortAt,sourceSpan,atEnd]

def run (p : Program) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  match (bump s i).1 with
  | none =>
    if branchTarget p.initial "1" = some 6 then .error (missing s i)
    else .error (abortAt s i)
  | some first =>
    if branchTarget p.initial "0" = some 5 then dispatch p address policy s alt i first.character
    else .error (abortAt s i)

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (address : Address) (policy : Policy) (input : String) (alt : Nat → Result Parsed) (i : Nat) :
    run p address policy input alt i = MatchRelB2MirEndpoint.atom address policy input alt i := by
  rw [(decode_iff.mp ok).2.2.2.2,run,MatchRelB2MirEndpoint.atom,MatchRelB2MirGroupRefine.atom_exact,
    MatchRelB2MirFullParser.atom_exact,MatchRelB2MirClassRefine.atom_exact,
    MatchRelB2MirEscapeRefine.atom_exact,MatchRelB2MirAtomRefine.captured_atom_step,
    ParserSites.atomStep,nextChar,bump]
  cases read : peek input i with
  | none =>
    change Except.error (missing input i) = Except.error (abortAt input i)
    rw [missing_at_end read]
  | some entry =>
    change dispatch canonical address policy input alt i entry.character =
      (if some entry.character = some '[' then _ else if some entry.character = some '\\' then _ else
        match some entry.character with
        | none => _
        | some '(' => _
        | some c => ParserSites.leafAt policy input i c)
    rw [dispatch_exact]
    simp only [Option.some.injEq]
    by_cases groupChar : entry.character = '('
    · simp [groupChar]
    · simp only [ite_eq_right groupChar]

end RegexRel.SourceMatch.Trust.Atom
