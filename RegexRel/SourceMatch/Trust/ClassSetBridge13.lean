module

public import RegexRel.SourceMatch.Trust.ShorthandInputs13
public import RegexRel.SourceMatch.Trust.ClassCursorBridge13

/-! Connect reached class scanning to actual decoded union, intersection
and subtraction graphs, including shorthand lowering. These are
normal-return logical-vector refinements: native allocation, drop
execution and the remaining payload services are still conditional. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassSetBridge13

open RegexSourceLanguage (Policy ClassItem)
open MatchRelA3Charset (MergeFault SetFault ClassFault)
open MatchRelB2MirEndpoint (Address)
open RustParserClass (ClassWalk)
open ParserSites (Result abortAt)

def accumulate (p : ClassCompilation.Program) (code : CharsetAdmission12.Program) :
    List Interval → List (ClassItem × List Interval) → Option (Except MergeFault (List Interval))
  | acc,[] => some (.ok acc)
  | acc,(item,values)::rest => do
    let (callee,range) := ClassCompilation.frame p item
    guard (callee.owned range)
    match ← code.union.val.run acc values with
    | .error e => return .error e
    | .ok next => accumulate p code next rest

theorem accumulate_exact {mir : String} (p : ClassCompilation.Image mir)
    (code : CharsetAdmission12.Program) (acc : List Interval) (items : List (ClassItem × List Interval)) :
    accumulate p.program code acc items = ClassCompilation.accumulate p.program acc items := by
  rw [p.expected]
  induction items generalizing acc with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨item,values⟩
    rw [accumulate,ClassCompilation.accumulate,code.union_exact]
    have eq : ClassCompilation.canonical.union = MatchRelA3Charset.pinnedUnion := rfl
    rw [eq]
    cases item <;> cases MatchRelA3Charset.pinnedUnion.run acc values <;> simp [ih,ClassCompilation.frame]

def publish {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (invert : Bool) (accum : List Interval) : Option (Except SetFault (List Interval)) := do
  let p := sets.norm.classes.program
  let sh := sets.norm.classes.sh.program
  let target ← Parser.branchTarget p.finishTest (if invert then "otherwise" else "0")
  let (_,op) ← p.publish.find? (·.1 == target)
  guard op.live
  match op.action with
  | .complement => EscapeValue13.linkedComplement sets code alphabet accum
  | .clip =>
    let domain ← ClassMatch.domain sets.norm.program sh alphabet
    if p.clipSwapped then code.intersect.val.run domain accum
    else code.intersect.val.run accum domain

theorem publish_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (invert : Bool) (accum : List Interval) :
    publish sets code alphabet invert accum =
      CharsetMatch.publish sets.ops.program sets.norm.program sets.norm.classes.program sets.norm.classes.sh.program alphabet invert accum := by
  simp only [publish,CharsetMatch.publish,EscapeValue13.linked_complement_exact,code.intersect_exact,SetPrimitive.intersect_exact]
  cases ClassMatch.domain sets.norm.program sets.norm.classes.sh.program alphabet <;>
    cases sets.norm.classes.program.clipSwapped <;> rfl

def execute {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (invert : Bool) (items : List (ClassItem × List Interval)) :
    Option (Except ClassFault (List Interval)) := do
  let p := sets.norm.classes.program
  guard (p.init == 9 && p.initEdge == 10)
  match ← accumulate p code [] items with
  | .error e => return .error (.merge e)
  | .ok accum => (publish sets code alphabet invert accum).map (Except.mapError .finish)

theorem execute_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (invert : Bool) (items : List (ClassItem × List Interval)) :
    execute sets code alphabet invert items =
      CharsetMatch.executeClass sets.ops.program sets.norm.program sets.norm.classes.program
        sets.norm.classes.sh.program alphabet invert items := by
  simp only [execute,CharsetMatch.executeClass,accumulate_exact sets.norm.classes,publish_exact]
  rfl

def lower {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (p : Policy) (entry : ClassItem × CharClass) :
    Except ShorthandRoute.CallFault (ClassItem × List Interval) :=
  match entry.1 with
  | .unit (.escaped c) =>
    let regular := RustCharsetAlphabet.encodeClass p.alphabet entry.2
    let result := (EscapeValue13.linkedShorthand sets code p.alphabet (some a.value) c).map
      (Except.map (fun ranges => ranges.getD regular))
    (result.getD (.error (.inl .allocation))).map (entry.1, ·)
  | _ => ClassMatch.lower sets.norm a p entry

theorem lower_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (p : Policy) :
    lower sets code a p = CharsetMatch.lower sets a p := by
  funext entry
  rcases entry with ⟨item,value⟩
  cases item with
  | range => rfl
  | unit token =>
    cases token with
    | raw => rfl
    | escaped c => simp only [lower,CharsetMatch.lower,EscapeValue13.linked_shorthand_exact]

def finish {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (p : Policy) (invert : Bool) (walked : ClassWalk) :
    Option (Except ClassFault (List Interval)) := do
  let .ok prepared := walked.entries.mapM (lower sets code a p) | none
  execute sets code p.alphabet invert prepared

theorem finish_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (p : Policy) (invert : Bool) (walked : ClassWalk) :
    finish sets code a p invert walked = CharsetMatch.finish sets a p invert walked := by
  simp only [finish,CharsetMatch.finish,lower_exact,execute_exact]
  rfl

theorem scanned_exact {mir : String} (classes : ClassAdmission12.Image (Artifact.rows mir))
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (start : Nat) :
    ClassCursorBridge13.entries classes sets.norm.classes.sh.esc.cls esc p s start =
      EscapeRoute.entries sets.norm.classes.sh.esc p s start := by
  rw [ClassCursorBridge13.entries_exact,classes.entries_exact,
    EscapeRoute.entries_exact,ClassRoute.entries_exact,ClassEscape.entries_exact]

def ranges {mir : String} (classes : ClassAdmission12.Image (Artifact.rows mir))
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir)
    (code : CharsetAdmission12.Program) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (start : Nat) : Result (List Interval × Nat) :=
  match ClassCursorBridge13.entries classes sets.norm.classes.sh.esc.cls esc p s start with
  | .error e => .error e
  | .ok (invert,walked) =>
    match finish sets code a p invert walked with
    | some (.ok result) => .ok (result,walked.stop)
    | _ => .error (abortAt s.state.input start)

theorem ranges_exact {mir : String} (classes : ClassAdmission12.Image (Artifact.rows mir))
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir)
    (code : CharsetAdmission12.Program) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (start : Nat) :
    ranges classes esc sets code a p s start = CharsetMatch.ranges sets a p s start := by
  simp only [ranges,CharsetMatch.ranges,scanned_exact,finish_exact]
  cases EscapeRoute.entries sets.norm.classes.sh.esc p s start with
  | error e => rfl
  | ok result => cases result; rfl

end RegexRel.SourceMatch.Trust.ClassSetBridge13
