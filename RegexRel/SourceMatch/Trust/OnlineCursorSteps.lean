module

public import RegexRel.SourceMatch.Trust.ClassEntrySpans

/-! Read the reached scalar and byte offsets from the decoded cursor.
The collected entries already carry the byte offsets needed by grammar
nodes and diagnostics. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineCursorSteps

open ClassEntrySpans (span eofSpan)
open ParserSites (Result)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustParserStream (Entry)

def read (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) : Option Char :=
  CursorRoute.nextChar im.program s.state i

@[simp] theorem read_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    read im s i = RustParserRecursive.nextChar s.state.input i :=
  CursorRoute.character_exact im s.state s.entries i

def stopsConcat (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) : Bool :=
  match read im s i with
  | none | some ')' | some '|' => true
  | _ => false

@[simp] theorem stop_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    stopsConcat im s i = RustParserRecursive.stopsConcat s.state.input i := by
  simp only [stopsConcat,read_exact,RustParserRecursive.stopsConcat]
  cases RustParserRecursive.nextChar s.state.input i <;> rfl

def concatNode (s : ClassRoute.Ready) (start stop : Nat) : List Expr → Expr
  | [] => .empty (span s start start)
  | [single] => single
  | pieces => .concat pieces (span s start stop)

@[simp] theorem concat_exact (s : ClassRoute.Ready) (i j : Nat) (nodes : List Expr) :
    concatNode s i j nodes = RustParserRecursive.concatNode s.state.input i j nodes := by
  rcases nodes with _|⟨_,_|⟨_,_⟩⟩ <;>
    simp only [concatNode,ClassEntrySpans.span_exact,RustParserRecursive.concatNode]

def altNode (s : ClassRoute.Ready) (start stop : Nat) (first : Expr) : List Expr → Expr
  | [] => first
  | later => .alt (first::later) (span s start stop)

@[simp] theorem alt_exact (s : ClassRoute.Ready) (i j : Nat) (first : Expr) (nodes : List Expr) :
    altNode s i j first nodes = RustParserRecursive.altNode s.state.input i j first nodes := by
  cases nodes <;> simp only [altNode,ClassEntrySpans.span_exact,RustParserRecursive.altNode]

def groupEnd (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) (x : Parsed) : Result Parsed :=
  let ch := read im s x.next
  if ch = some ')' then
    .ok ⟨x.expr.withSpan (span s i (x.next+1)),x.next+1⟩
  else
    let old := RustParserLeaves.Failure.mk .unmatchedGroup (span s i x.next)
    let report := match ch with
      | none => MatchCLI.Rejection.invalid ⟨MatchCLI.place (eofSpan s i),"unterminated group",.general⟩
      | some c => .invalid ⟨MatchCLI.place (span s x.next (x.next+1)),
          "expected ')', found " ++ MatchCLI.showChar c,.general⟩
    .error ⟨old,report⟩

@[simp] theorem group_end_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) (x : Parsed) :
    groupEnd im s i x = ParserSites.groupEnd s.state.input i x := by
  simp only [groupEnd,ParserSites.groupEnd,read_exact,ClassEntrySpans.span_exact,ClassEntrySpans.eof_span]
  cases RustParserRecursive.nextChar s.state.input x.next <;> rfl

def groupPrefix (s : ClassRoute.Ready) (i : Nat) : Result Parsed :=
  .error (ParserSites.decline .groupPrefix (span s i (i+2))
    "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)

@[simp] theorem group_prefix_exact (s : ClassRoute.Ready) (i : Nat) (inner : Nat → Result Parsed)
    (marked : RustParserRecursive.nextChar s.state.input (i+1) = some '?') :
    groupPrefix s i = ParserSites.groupAt s.state.input inner i := by
  simp only [groupPrefix,ParserSites.groupAt,marked,ite_true,ClassEntrySpans.span_exact]

def complete (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (x : Parsed) : Result Parsed :=
  match read im s x.next with
  | none => .ok x
  | some c => .error (ParserSites.bad .unmatchedGroup (span s x.next (x.next+1))
      ("unexpected character " ++ MatchCLI.showChar c))

@[simp] theorem complete_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (x : Parsed) :
    complete im s x = ParserSites.complete s.state.input x := by
  simp only [complete,ParserSites.complete,read_exact,ClassEntrySpans.span_exact]
  cases RustParserRecursive.nextChar s.state.input x.next <;> rfl

theorem indexed_characters (skip : Nat) (scalars : List Char) :
    (RustParserStream.charIndicesFrom skip scalars).map Entry.character = scalars := by
  induction scalars generalizing skip with
  | nil => rfl
  | cons ch more ih =>
    rw [RustParserStream.charIndicesFrom,List.map_cons,ih]

theorem collected (s : ClassRoute.Ready) :
    s.state.entries.map Entry.character = s.state.input.toList := by
  rw [s.entries,RustParserStream.charIndices,indexed_characters]

theorem collected_length (s : ClassRoute.Ready) : s.state.entries.length = s.state.input.toList.length := by
  simpa only [List.length_map] using congrArg List.length (collected s)

end RegexRel.SourceMatch.Trust.OnlineCursorSteps
