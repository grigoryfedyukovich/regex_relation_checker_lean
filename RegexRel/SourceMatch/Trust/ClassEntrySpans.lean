module

public import RegexRel.SourceMatch.Trust.ClassRoute

/-! Spans reread only the offsets at the reached cursor indices. The
collected cursor already contains every scalar's byte offset. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassEntrySpans

open RustAstAdapter (Span)
open RustParserStream (Entry)
open RegexSourceLanguage (Escape)
open ParserSites (Fault Hit)

def offset (s : ClassRoute.Ready) (i : Nat) : Nat :=
  (s.state.entries[i]?.map Entry.offset).getD s.state.input.utf8ByteSize

def span (s : ClassRoute.Ready) (i j : Nat) : Span :=
  ⟨offset s i,offset s j⟩

def eofSpan (s : ClassRoute.Ready) (i : Nat) : Span :=
  ⟨offset s i,s.state.input.utf8ByteSize⟩

theorem offset_exact (s : ClassRoute.Ready) (i : Nat) :
    offset s i = RustParserStream.currentOffset s.state.input i := by
  unfold offset
  rw [s.entries]
  rfl

@[simp] theorem span_exact (s : ClassRoute.Ready) (i j : Nat) :
    span s i j = RustParserStream.sourceSpan s.state.input i j := by
  simp only [span,offset_exact,RustParserStream.sourceSpan]

@[simp] theorem eof_span (s : ClassRoute.Ready) (i : Nat) :
    eofSpan s i = RustParserStream.sourceSpan s.state.input i s.state.input.toList.length := by
  have ended := (RustParserStream.end_of_input s.state.input _).mpr (Nat.le_refl _)
  simp only [eofSpan,offset_exact,RustParserStream.sourceSpan,RustParserStream.currentOffset,ended,Option.map_none,
    Option.getD_none]

def combine (cfg : ClassLoop.Control) (s : ClassRoute.Ready) (i j k : Nat) (a b : Escape) :
    Except Hit CharClass :=
  let unsupported := fun () => Except.error ⟨.nonLiteralRange,.declined
    ⟨"character-class ranges require literal endpoints",MatchCLI.place (span s j k),.general⟩⟩
  let left := match a with
    | .literal _ => cfg.leftLit.one
    | .charSet _ => cfg.leftLit.zero
  let right := match b with
    | .literal _ => cfg.rightLit.one
    | .charSet _ => cfg.rightLit.zero
  if left = 52 ∧ right = 53 then
    match a,b with
    | .literal x,.literal y =>
      let target := if x > y then cfg.order.one else cfg.order.zero
      if target = 57 then .ok (.interval ⟨x.toNat,y.toNat⟩)
      else .error ⟨.reversedRange,.invalid ⟨MatchCLI.place (span s i k),MatchCLI.reversed x y,.general⟩⟩
    | _,_ => unsupported ()
  else unsupported ()

@[simp] theorem combine_exact (cfg : ClassLoop.Control) (s : ClassRoute.Ready)
    (i j k : Nat) (a b : Escape) : combine cfg s i j k a b = ClassLoop.combine cfg s.state.input i j k a b := by
  cases a <;> cases b <;> simp only [combine,ClassLoop.combine,span_exact]

def abortAt (s : ClassRoute.Ready) (i : Nat) : Fault :=
  let pos := span s i i
  ⟨⟨.missingAtom,pos⟩,.invalid ⟨MatchCLI.place pos,"expected a regex atom",.general⟩⟩

@[simp] theorem abort_at (s : ClassRoute.Ready) (i : Nat) : abortAt s i = ParserSites.abortAt s.state.input i := by
  simp only [abortAt,ParserSites.abortAt,RustParserRecursive.fuelRefusal,span_exact]

end RegexRel.SourceMatch.Trust.ClassEntrySpans
