module

public import RegexRel.SourceRelation.Checked.RelationParser
public import RegexRel.SourceMatch.Trust.LiveForward

/-! Each operand uses one live traversal. The right frame retains the
left tree across its scan and parser allocations, including on errors. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)

structure OperandJournal where
  retainedLeft : Option Parsed
  cuts : List ParserClassTimeline.Cut
  classReads : List Nat

/-- The caller's left tree remains live at the right scan and at each
subsequent allocation, including allocations within a character class. -/
def OperandJournal.owners (j : OperandJournal) :
    List (Option ParserClassTimeline.Cut × Option Parsed) :=
  (none,j.retainedLeft) :: j.cuts.map fun cut => (some cut,j.retainedLeft)

theorem OperandJournal.retained (j : OperandJournal) (site : Option ParserClassTimeline.Cut)
    (left : Option Parsed) (live : (site,left) ∈ j.owners) :
    left = j.retainedLeft := by
  rcases List.mem_cons.mp live with boundary | parser
  · exact congrArg Prod.snd boundary
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp parser
    exact (congrArg Prod.snd eq).symm

structure OperandRead where
  parsed : Except FrontendError Parsed
  journal : OperandJournal

def parseOperand (c : Live.Certificate files) (cfg : NativeConfig)
    (left : Option Parsed) (text : String) : Option OperandRead :=
  match c.guards.scan.run text with
  | .error e => some ⟨.error e,⟨left,[],[]⟩⟩
  | .ok () =>
    let run := Live.enter c.parser (parserSlots text) classBytes cfg text
    match run.journal.output with
    | .ok (some out) =>
      some ⟨out.visible.result.output,⟨left,run.journal.admitted,run.reads⟩⟩
    | _ => none

theorem parse_operand_exact (c : Live.Certificate files) (cfg : NativeConfig)
    (left : Option Parsed) (text : String) (width : text.utf8ByteSize < 2^64) :
    ∃ out, parseOperand c cfg left text = some out ∧ out.parsed = Guarded.parse cfg text ∧
      out.journal.retainedLeft = left := by
  rw [← c.guards.parse_eq cfg text]
  rw [GuardProgram.parse_split]
  unfold parseOperand
  cases scan : c.guards.scan.run text with
  | error e => exact ⟨_,rfl,rfl,rfl⟩
  | ok u =>
    cases u
    obtain ⟨out,returned,same⟩ := parser_returned c.parser cfg text width
    simp only [returned]
    exact ⟨_,rfl,same,rfl⟩

theorem operand_class_once (c : Live.Certificate files) (cfg : NativeConfig)
    (left : Option Parsed) (text : String) {out : OperandRead}
    (returned : parseOperand c cfg left text = some out) : out.journal.classReads.Nodup := by
  unfold parseOperand at returned
  split at returned
  · cases Option.some.inj returned
    exact List.nodup_nil
  · dsimp only at returned
    split at returned
    · cases Option.some.inj returned
      exact Live.class_once c.parser (parserSlots text) classBytes cfg text
    · contradiction

structure OperandResult where
  result : Except Guarded.Issue QueryInput
  first : OperandJournal
  right : Option OperandJournal

def read (c : Live.Certificate files) (cfg : NativeConfig) : Request → Option OperandResult
  | .empty text => do
    let a ← parseOperand c cfg none text
    let result := match a.parsed with
      | .error e => .error (.parse .regex e)
      | .ok tree => .ok (.single (.source text tree.expr))
    return ⟨result,a.journal,none⟩
  | .pair kind left right => do
    let a ← parseOperand c cfg none left
    match a.parsed with
    | .error e => return ⟨.error (.parse .left e),a.journal,none⟩
    | .ok tree =>
      let b ← parseOperand c cfg (some tree) right
      let result := match b.parsed with
        | .error e => .error (.parse .right e)
        | .ok other => .ok (.paired kind (.source left tree.expr) (.source right other.expr))
      return ⟨result,a.journal,some b.journal⟩

private theorem byte_width {cfg : NativeConfig} {texts : List String}
    (scope : Scope.Canonical cfg texts) (text : String) (reached : text ∈ texts) :
    text.utf8ByteSize < 2^64 :=
  (scope.bytes text reached).trans_lt (by decide)

theorem read_exact (c : Live.Certificate files) {cfg : NativeConfig} {x : Request}
    (scope : Scope.Canonical cfg (Guarded.texts x)) :
    ∃ r, read c cfg x = some r ∧ r.result = Guarded.read cfg x := by
  cases x with
  | empty text =>
    obtain ⟨a,parsed,same,_⟩ := parse_operand_exact c cfg none text (byte_width scope text (by simp [Guarded.texts]))
    simp only [read,parsed,Bind.bind,Option.bind_some]
    refine ⟨_,rfl,?_⟩
    rw [Guarded.read,← same]
    rfl
  | pair kind left right =>
    obtain ⟨a,parsed,same,_⟩ := parse_operand_exact c cfg none left (byte_width scope left (by simp [Guarded.texts]))
    rw [read,parsed]
    simp only [Bind.bind,Option.bind_some,Guarded.read,← same]
    cases a.parsed with
    | error e => exact ⟨_,rfl,rfl⟩
    | ok tree =>
      obtain ⟨b,returned,exactRight,_⟩ :=
        parse_operand_exact c cfg (some tree) right (byte_width scope right (by simp [Guarded.texts]))
      dsimp only
      rw [returned]
      simp only [Option.bind_some]
      exact ⟨_,rfl,by rw [exactRight]; rfl⟩

theorem left_refusal (c : Live.Certificate files) {cfg : NativeConfig}
    {kind : RustSearchMachine.ProductQuery} {left : String}
    (width : left.utf8ByteSize < 2^64) {e : FrontendError}
    (failed : Guarded.parse cfg left = .error e) (right : String) :
    ∃ result, read c cfg (.pair kind left right) = some result ∧
      result.result = .error (.parse .left e) ∧ result.right = none := by
  obtain ⟨a,returned,same,_⟩ := parse_operand_exact c cfg none left width
  rw [failed] at same
  simp only [read,returned,Bind.bind,Option.bind_some,same]
  exact ⟨_,rfl,rfl,rfl⟩

theorem right_retains_left (c : Live.Certificate files) {cfg : NativeConfig}
    {kind : RustSearchMachine.ProductQuery} {left right : String}
    (scope : Scope.Canonical cfg (Guarded.texts (.pair kind left right))) {tree : Parsed}
    (parsed : Guarded.parse cfg left = .ok tree) :
    ∃ result journal, read c cfg (.pair kind left right) = some result ∧
      result.right = some journal ∧ journal.retainedLeft = some tree ∧
      ∀ site owner, (site,owner) ∈ journal.owners → owner = some tree := by
  obtain ⟨a,first,eq,_⟩ := parse_operand_exact c cfg none left (byte_width scope left (by simp [Guarded.texts]))
  obtain ⟨b,second,_,held⟩ :=
    parse_operand_exact c cfg (some tree) right (byte_width scope right (by simp [Guarded.texts]))
  simp only [read,first,Bind.bind,Option.bind_some,eq,parsed,second]
  exact ⟨_,b.journal,rfl,rfl,held,fun site owner mem => (b.journal.retained site owner mem).trans held⟩

theorem right_refusal (c : Live.Certificate files) {cfg : NativeConfig}
    {kind : RustSearchMachine.ProductQuery} {left right : String}
    (scope : Scope.Canonical cfg (Guarded.texts (.pair kind left right))) {tree : Parsed}
    (parsed : Guarded.parse cfg left = .ok tree) {e : FrontendError}
    (failed : Guarded.parse cfg right = .error e) :
    ∃ result rightJournal, read c cfg (.pair kind left right) = some result ∧
      result.result = .error (.parse .right e) ∧ result.right = some rightJournal ∧
      rightJournal.retainedLeft = some tree := by
  obtain ⟨result,journal,returned,present,held,_⟩ := right_retains_left c scope parsed
  obtain ⟨other,agreed,projected⟩ := read_exact c scope
  cases Option.some.inj (returned.symm.trans agreed)
  rw [Guarded.read,parsed,failed] at projected
  exact ⟨result,journal,returned,projected,present,held⟩

end RegexRel.SourceRelation.Checked.Relation42
