module

public import RegexRel.SourceMatch.Trust.ClassEntrySpans
public import RegexRel.SourceMatch.Trust.ParserReleases

/-! The left endpoint is inspected before the right endpoint. The caller
keeps precisely the class atom locals initialized by successful calls. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassEntry

open ParserReleases (ClassAtom)
open ParserSites (Fault Hit)
open RegexSourceLanguage (Policy ClassItem ClassToken Escape)

inductive Owned where
  | empty
  | left (value : ClassAtom)
  | both (left right : ClassAtom)

def Owned.owners : Owned → List RecursiveCleanup.Owner
  | .empty => []
  | .left _ => [ClassCleanup.left]
  | .both _ _ => [ClassCleanup.right,ClassCleanup.left]

structure Issue where
  source : Fault

def observed (fault : Fault) : Issue := ⟨fault⟩

structure Member where
  entry : ClassItem × CharClass
  next : Nat
  left : ClassAtom
  right : Option ClassAtom

inductive Read where
  | error (pc : Nat) (issue : Issue) (owned : Owned)
  | commit (member : Member)

def Read.observe : Read → Except Fault ((ClassItem × CharClass) × Nat)
  | .error _ issue _ => .error issue.source
  | .commit m => .ok (m.entry,m.next)

def Read.owners : Read → List RecursiveCleanup.Owner
  | .error _ _ owned => owned.owners
  | .commit m => match m.right with
    | none => [ClassCleanup.left]
    | some _ => [ClassCleanup.right,ClassCleanup.left]

def atom (loc : RustAstAdapter.Span) : Escape → ClassAtom
  | .literal c => ⟨RegexRel.literal c.toNat,some c,loc⟩
  | .charSet set => ⟨set,none,loc⟩

def memberFault (loc : RustAstAdapter.Span) (hit : Hit) : Issue :=
  observed ⟨⟨hit.why,loc⟩,hit.output⟩

def complete (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i k : Nat) : ClassItem → Read
  | tok@(.unit t) =>
    let loc := ClassEntrySpans.span s i k
    match ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first t loc) with
    | .error hit => .error 32 (memberFault loc hit) .empty
    | .ok value =>
      let left := atom loc value
      .commit ⟨(tok,left.set),k,left,none⟩
  | tok@(.range a b) =>
    let cfg := ClassRoute.controls im.cls
    let j := i + a.spelling.length
    let loc := ClassEntrySpans.span s i k
    let locLeft := ClassEntrySpans.span s i j
    let locRight := ClassEntrySpans.span s (j + 1) k
    match ClassLoop.resume cfg.left 31 32 (EscapeRoute.inspect im policy first a locLeft) with
    | .error hit => .error 32 (memberFault loc hit) .empty
    | .ok x =>
      let left := atom locLeft x
      match ClassLoop.resume cfg.right 49 50 (EscapeRoute.inspect im policy false b locRight) with
      | .error hit => .error 50 (memberFault loc hit) (.left left)
      | .ok y =>
        let right := atom locRight y
        match ClassEntrySpans.combine cfg s i j k x y with
        | .ok value => .commit ⟨(tok,value),k,left,some right⟩
        | .error hit =>
          let pc := match hit.why with
            | .reversedRange => 64
            | _ => 55
          .error pc (memberFault loc hit) (.both left right)

def incomplete (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) : Read :=
  let failure := RustParserLeaves.Failure.mk .trailingBackslash (ClassEntrySpans.eofSpan s i)
  let ending := fun j => (ClassRoute.trailing im.cls.program im.cls.cursor.program s.state j).getD
    (ClassEntrySpans.abortAt s j).report
  match ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => .error 32 (observed ⟨failure,ending i⟩) .empty
  | some (tok,j) =>
    let loc := ClassEntrySpans.span s i j
    match EscapeRoute.inspect im policy first tok loc with
    | .error hit => .error 32 (observed ⟨failure,hit.output⟩) .empty
    | .ok value => .error 50 (observed ⟨failure,ending (j+1)⟩) (.left (atom loc value))

def select (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : Read :=
  match ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
  | none => incomplete im policy s (!seen) i
  | some (tok,k) => complete im policy s (!seen) i k tok

def reference (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : Except Fault ((ClassItem × CharClass) × Nat) :=
  match ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
  | none => .error (ClassCleanup.incomplete im policy s (!seen) i).1
  | some (tok,k) =>
    match (ClassCleanup.member im policy s.state.input (!seen) i k tok).output with
    | .error hit => .error ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩
    | .ok value => .ok ((tok,value),k)

theorem incomplete_exact (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) :
    (incomplete im policy s first i).observe = .error (ClassCleanup.incomplete im policy s first i).1 ∧
    (incomplete im policy s first i).owners = (ClassCleanup.incomplete im policy s first i).2 := by
  simp only [incomplete,ClassCleanup.incomplete,ClassEntrySpans.span_exact,ClassEntrySpans.abort_at,
    ClassEntrySpans.eof_span]
  cases read : ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => exact ⟨rfl,rfl⟩
  | some pair =>
    obtain ⟨tok,j⟩ := pair
    dsimp only
    cases EscapeRoute.inspect im policy first tok (RustParserStream.sourceSpan s.state.input i j) <;>
      exact ⟨rfl,rfl⟩

theorem complete_exact (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i k : Nat) (tok : ClassItem) :
    let called := ClassCleanup.member im policy s.state.input first i k tok
    (complete im policy s first i k tok).observe = (match called.output with
      | .error hit => .error ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩
      | .ok value => .ok ((tok,value),k)) ∧
    (complete im policy s first i k tok).owners = called.temporary := by
  cases tok with
  | unit tok =>
    simp only [complete,ClassCleanup.member,ClassEntrySpans.span_exact]
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
      (EscapeRoute.inspect im policy first tok (RustParserStream.sourceSpan s.state.input i k)) with
    | error hit => exact ⟨rfl,rfl⟩
    | ok value => cases value <;> exact ⟨rfl,rfl⟩
  | range a b =>
    simp only [complete,ClassCleanup.member,ClassEntrySpans.span_exact,ClassEntrySpans.combine_exact]
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
      (EscapeRoute.inspect im policy first a (RustParserStream.sourceSpan s.state.input i (i + a.spelling.length))) with
    | error hit => exact ⟨rfl,rfl⟩
    | ok l =>
      cases ClassLoop.resume (ClassRoute.controls im.cls).right 49 50
        (EscapeRoute.inspect im policy false b (RustParserStream.sourceSpan s.state.input (i + a.spelling.length + 1) k)) with
      | error hit => exact ⟨rfl,rfl⟩
      | ok r =>
        dsimp only
        cases ClassLoop.combine (ClassRoute.controls im.cls) s.state.input i (i + a.spelling.length) k l r with
        | ok rows => exact ⟨rfl,rfl⟩
        | error hit => exact ⟨rfl,rfl⟩

theorem select_observe (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) : (select im policy s seen i).observe = reference im policy s seen i := by
  unfold select reference
  split
  · exact (incomplete_exact im policy s (!seen) i).1
  · exact (complete_exact im policy s (!seen) i _ _).1

end RegexRel.SourceMatch.Trust.ClassEntry
