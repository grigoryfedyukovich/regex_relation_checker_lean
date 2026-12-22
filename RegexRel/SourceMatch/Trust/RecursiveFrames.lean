module

public import RegexRel.SourceMatch.Trust.VectorFrames
public import RegexRel.SourceMatch.Trust.HintOwnership
public import RegexRel.SourceMatch.Trust.ParserLimits

/-! A single path from the UTF-8 input through the alternate call, the
decoded outer return and the owned default-hint callback. The family
witness occurs only in proofs. Execution receives no character list,
chosen failure, supplied child result, initial frame or return address. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RecursiveFrames

open ParserFrames (Image raw)
open ParserReleases (Program identityResidual)
open RustParserRecursive (Parsed concatNode)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open VectorFrames (suffix history expected pieces)
open RegexSourceLanguage (Policy)

variable {mir : String}

def Lower (cs : List Char) : Prop :=
  ∀ c ∈ cs, c ∈ "abcdefghijklmnopqrstuvwxyz".toList

def Family (text : String) : Prop :=
  ∃ cs bad, text.toList = cs ++ suffix bad ∧ cs ≠ [] ∧ Lower cs

theorem examples : Family "a" ∧ Family "a{2" ∧ Family "az" ∧ Family "az{2" := by
  have one : Lower ['a'] := by
    intro c h
    have e : c = 'a' := by simpa using h
    subst c
    decide
  have two : Lower ['a','z'] := by
    intro c h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide
  exact ⟨⟨['a'],false,rfl,by decide,one⟩,⟨['a'],true,rfl,by decide,one⟩,
    ⟨['a','z'],false,rfl,by decide,two⟩,⟨['a','z'],true,rfl,by decide,two⟩⟩

theorem lower_admitted (p : Policy) {cs : List Char} (low : Lower cs) :
    VectorFrames.Admitted p cs := by
  have table : "abcdefghijklmnopqrstuvwxyz".toList.all
      (fun ch => RegexSourceLanguage.ordinary ch && decide (ch.toNat ≤ 127)) = true := by decide
  intro c m
  have both := List.all_eq_true.mp table c (low c m)
  simp only [Bool.and_eq_true] at both
  refine ⟨both.1, ?_⟩
  unfold RegexSourceLanguage.acceptsChar
  cases p.alphabet with
  | unicode => rfl
  | ascii => exact both.2

theorem fits (cfg : NativeConfig) : 2 ≤ cfg.policy.wordMax := by
  change 2 ≤ 2^64 - 1
  decide

def fuel (text : String) := 6 * (text.toList.length + 1)

theorem room (text : String) (cs : List Char) (bad : Bool)
    (eq : text.toList = cs ++ suffix bad) : cs.length + 2 ≤ fuel text := by
  rw [fuel,eq,List.length_append]
  omega

structure Receipt where
  outer : ParserCleanup.Result Parsed
  nested : List ParserFrames.Event
  hints : List (Option String)

def atExit (p : Program) (pc : Nat) (locals : List (Nat × ParserReleases.Value)) :
    Option (ParserCleanup.Result Parsed) :=
  (ParserReleases.close p identityResidual .inner pc locals).map fun r => ⟨r.output,r.drops⟩

def finish (p : Program) (sh : ShorthandRoute.Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) : Option (ParserCleanup.Result Parsed) := do
  let parser := sh.esc.cls.cursor.lexical.parser.base
  match child with
  | .error e =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    atExit p 6 [(3,.cursor s),(5,.broken e)]
  | .ok tree =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let trailing ← CursorRoute.peek sh.esc.cls.cursor.program {s.state with pos := tree.next}
    match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
    | some 8 =>
      let entry ← trailing
      let error ← Parser.trailingError entry
      atExit p 16 [(3,.cursor s),(4,.tree tree),(16,.error error)]
    | some 17 =>
      match RecursiveParser.Anchors.run parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        atExit p 20 [(3,.cursor s),(4,.tree tree)]
      | .error e =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        atExit p 21 [(3,.cursor s),(4,.tree tree),(30,.broken e)]
    | _ => none

def attach (hint : HintOwnership.Certificate mir) (events : List ParserFrames.Event)
    (root : ParserCleanup.Result Parsed) : Option Receipt := do
  match root.output with
  | .ok _ => return ⟨root,events,[]⟩
  | .error e =>
    let (error,released) ← HintOwnership.apply hint.program e
    return ⟨{root with output := .error error},events,released⟩

def fromCursor (p : Program) (im : Image mir) (hint : HintOwnership.Certificate mir)
    (cfg : NativeConfig) (s : ClassRoute.Ready) : Option Receipt := do
  let (child,events) ← VectorFrames.run p im cfg.policy s (fuel s.state.input) s.state.pos
  let root ← finish p im.base.charset.norm.classes.sh s child
  attach hint events root

def entry (p : Program) (im : Image mir) (hint : HintOwnership.Certificate mir)
    (cfg : NativeConfig) (text : String) : Option Receipt :=
  if w : text.utf8ByteSize < 2^64 then
    fromCursor p im hint cfg (ClassRoute.boot im.base.charset.norm.classes.sh.esc.cls text w)
  else none

theorem checked_prefix (p : Program) (im : Image mir) (hint : HintOwnership.Certificate mir)
    (cfg : NativeConfig) (text : String) (limits : ParserAllocation.Site → Nat)
    (width : text.utf8ByteSize < 2^64) (index : text.toList.length ≤ limits .cursorCollect)
    (one : 1 ≤ limits .alternateSeed) :
    ParserLimits.beginCalls im.base.charset.norm.classes.sh.esc.cls limits text
      (fromCursor p im hint cfg) = (entry p im hint cfg text).map Except.ok := by
  rw [ParserLimits.entered _ limits text width index one,entry,dite_eq_left width]

theorem reached {p : Program} (checked : ParserReleases.decode mir = some p)
    (im : Image mir) (cfg : NativeConfig) (s : ClassRoute.Ready)
    (cs : List Char) (bad : Bool) (start : s.state.pos = 0)
    (text : s.state.input.toList = cs ++ suffix bad) (live : cs ≠ []) (low : Lower cs) :
    VectorFrames.run p im cfg.policy s (fuel s.state.input) s.state.pos =
      some (raw (expected s.state.input 0 cs bad),history s.state.input 0 cs bad) := by
  rw [start]
  exact VectorFrames.run_shape checked im cfg.policy s _ _ cs bad (by simpa using text)
    live (lower_admitted _ low) (fits cfg) (room _ _ _ text)


/- Compare the actual decoded release program with the older outer cleanup
semantics. Nested register numbers are scoped to the callee, so no nested
events are appended to the caller's list of drops. -/
set_option maxHeartbeats 1200000 in
theorem outer_steps (sh : ShorthandRoute.Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) :
    finish ParserReleases.canonical sh s child =
      RecursiveCleanup.finish ParserCleanup.canonical sh s (child.map fun t => (t,t.next)) := by
  cases child with
  | error e => rfl
  | ok tree =>
    unfold finish RecursiveCleanup.finish
    simp only [Except.map,atExit,ParserReleases.inner_trailing_failure,
      ParserReleases.inner_success,ParserReleases.inner_anchor_failure,Option.map_some,
      ParserCleanup.parsed_failure,ParserCleanup.success]
    rfl

def tree (text : String) (cs : List Char) : Parsed :=
  ⟨concatNode text 0 cs.length (pieces text 0 cs),cs.length⟩

private theorem parts_clear (text : String) (cs : List Char) (i size start : Nat) :
    ((pieces text i cs).zipIdx start).findSome?
      (RecursiveParser.Anchors.part RecursiveParser.Anchors.canonical size) = none := by
  induction cs generalizing i start with
  | nil => rfl
  | cons c rest ih =>
    change ((pieces text (i+1) rest).zipIdx (start+1)).findSome?
      (RecursiveParser.Anchors.part RecursiveParser.Anchors.canonical size) = none
    exact ih (i+1) (start+1)

theorem anchors_clear (text : String) (cs : List Char) :
    RecursiveParser.Anchors.run RecursiveParser.Anchors.canonical (tree text cs) = .ok () := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | nil => rfl
    | cons d tail =>
      let xs := pieces text 0 (c :: d :: tail)
      have clear : RecursiveParser.Anchors.validate RecursiveParser.Anchors.canonical
          (tree text (c :: d :: tail)).expr = none :=
        parts_clear text (c :: d :: tail) 0 xs.length 0
      rw [RecursiveParser.Anchors.run,clear]

theorem finish_literal {p : Program} (checked : ParserReleases.decode mir = some p)
    (sh : ShorthandRoute.Image mir) (s : ClassRoute.Ready) (cs : List Char)
    (text : s.state.input.toList = cs) :
    finish p sh s (.ok (tree s.state.input cs)) =
      some ⟨.ok (tree s.state.input cs),[(20,3)]⟩ := by
  let cur := sh.esc.cls.cursor
  have eof := (RustParserStream.end_of_input s.state.input cs.length).mpr (by rw [text])
  have last := CursorRoute.peek_exact cur s.state s.entries cs.length
  rw [eof] at last
  unfold cur at last
  have next : (tree s.state.input cs).next = cs.length := rfl
  rw [(ParserReleases.decode_exact checked).1]
  simp only [finish, Parser.decode_exact sh.esc.cls.cursor.lexical.parser.base.parsed, next, last,
    RecursiveParser.Anchors.admitted sh.esc.cls.cursor.lexical.parser.base.anchored, anchors_clear]
  rfl

theorem success {p : Program} (checked : ParserReleases.decode mir = some p)
    (im : Image mir) (hint : HintOwnership.Certificate mir) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (cs : List Char)
    (eq : text.toList = cs) (live : cs ≠ []) (low : Lower cs) :
    entry p im hint cfg text =
      some ⟨⟨.ok (tree text cs),[(20,3)]⟩,history text 0 cs false,[]⟩ := by
  let cls := im.base.charset.norm.classes.sh.esc.cls
  let s := ClassRoute.boot cls text width
  have first : s.state.pos = 0 := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have input : s.state.input = text := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have chars : s.state.input.toList = cs := input ▸ eq
  have h := reached checked im cfg s cs false first (by simpa [suffix] using chars) live low
  have parsed : raw (expected s.state.input 0 cs false) = .ok (tree s.state.input cs) := by
    simp [raw,expected,tree,Except.mapError]
  rw [parsed] at h
  rw [entry,dite_eq_left width,fromCursor,h]
  simp only [Bind.bind, Option.bind_some]
  rw [finish_literal checked _ s cs chars,input]
  rfl

def diagnostic (text : String) : FrontendError :=
  ⟨.syntax,"unterminated repetition",MatchCLI.place ⟨text.utf8ByteSize - 2,text.utf8ByteSize⟩,
    some MatchCLI.fallback⟩

theorem failure {p : Program} (checked : ParserReleases.decode mir = some p)
    (im : Image mir) (hint : HintOwnership.Certificate mir) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (cs : List Char)
    (eq : text.toList = cs ++ ['{','2']) (live : cs ≠ []) (low : Lower cs) :
    entry p im hint cfg text =
      some ⟨⟨.error (diagnostic text),[(23,3)]⟩,history text 0 cs true,[none]⟩ := by
  let cls := im.base.charset.norm.classes.sh.esc.cls
  let s := ClassRoute.boot cls text width
  have first : s.state.pos = 0 := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have input : s.state.input = text := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have h := reached checked im cfg s cs true first (by rw [input]; exact eq) live low
  have left : cs.length - 1 + 1 = cs.length :=
    Nat.sub_add_cancel (List.length_pos_iff.mpr live)
  have tail : text.toList.drop (cs.length - 1 + 1) = ['{','2'] := by
    rw [left,eq,List.drop_left]
  have err := (RepeatFrames.diagnostic im text (cs.length - 1) tail).2.1
  have exit (e : FrontendError) :
      finish p im.base.charset.norm.classes.sh s (.error e) = some ⟨.error e,[(23,3)]⟩ := by
    rw [(ParserReleases.decode_exact checked).1]
    simp only [finish,Parser.decode_exact im.base.charset.norm.classes.sh.esc.cls.cursor.lexical.parser.base.parsed]
    rfl
  rw [entry,dite_eq_left width,fromCursor,h]
  simp only [Bind.bind,Option.bind_some,expected,ite_true,raw,Except.mapError,Nat.zero_add,
    input,err]
  rw [exit,Option.bind_some]
  rw [attach,Option.some.inj (hint.decoded.symm.trans HintOwnership.pinned_read)]
  rfl

end RegexRel.SourceMatch.Trust.RecursiveFrames
