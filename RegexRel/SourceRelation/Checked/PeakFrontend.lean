module

public import RegexRel.SourceRelation.Checked.FrontendStorage
public import RegexRel.SourceRelation.Checked.PeakParser

/-! Byte bounds for parser allocations and for the syntax trees that
remain live through the following frontend phases. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open SourceMatch.Resource (scalarSlots retainedAstBytes retainedNodeAllowance retainedPatternBytes
  parserBytes)
open MatchRelC1NfaResource (requestCeiling)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)

/-- Slots for the cursor index, pending vectors, tree vectors, labels and boxes.
Each moving allocation charges the old and new buffers. -/
def parserPayloadBound (bytes : Nat) : Nat :=
  2 * (16 * requestCeiling 4 bytes) +
    (4 * (bytes + 1) + (bytes + 2)) * (2 * (48 * requestCeiling 4 (bytes + 2))) +
    (bytes + 2) * (2 * (8 * requestCeiling 4 0x110000)) + 48 * (bytes + 2)

def astBound (bytes : Nat) : Nat := retainedNodeAllowance * (bytes + 2)

def parserBound (bytes : Nat) : Nat :=
  parserPayloadBound bytes + max (parserRequestBound bytes) classScratchBound

def frontendBound (bytes : Nat) : Nat := astBound bytes + parserBound bytes

def retainedBound (bytes : Nat) : Nat := 2 * astBound bytes

theorem request_ceiling_monotone (minimum : Nat) : Monotone (requestCeiling minimum) := by
  intro a b le
  exact max_le_max le_rfl (max_le_max le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le _)))

theorem parserPayloadBound_mono : Monotone parserPayloadBound := by
  intro a b le
  unfold parserPayloadBound
  gcongr <;> apply request_ceiling_monotone <;> omega

theorem astBound_mono : Monotone astBound := by
  intro a b le
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)

theorem parserRequestBound_mono : Monotone parserRequestBound := by
  intro a b le
  unfold parserRequestBound
  gcongr
  exact request_ceiling_monotone 4 (by omega)

theorem parserBound_mono : Monotone parserBound := by
  intro a b le
  exact Nat.add_le_add (parserPayloadBound_mono le) (max_le_max (parserRequestBound_mono le) le_rfl)

theorem frontendBound_mono : Monotone frontendBound := by
  intro a b le
  exact Nat.add_le_add (astBound_mono le) (parserBound_mono le)

theorem retainedBound_mono : Monotone retainedBound := by
  intro a b le
  exact Nat.mul_le_mul_left _ (astBound_mono le)

theorem frontendBound_width {bytes : Nat} (input : bytes ≤ 2 * 2^20) :
    frontendBound bytes < 2^63 / 8 :=
  (frontendBound_mono input).trans_lt (by decide)

theorem retainedBound_width {bytes : Nat} (input : bytes ≤ 2 * 2^20) :
    retainedBound bytes < 2^63 / 8 :=
  (retainedBound_mono input).trans_lt (by decide)

theorem parser_payload_le_input (text : String) :
    parserBytes text ≤ parserPayloadBound text.utf8ByteSize :=
  parserPayloadBound_mono (MatchRelB2MirSafety.scalar_count_input text)

theorem retained_pattern_le_input (text : String) :
    retainedPatternBytes text ≤ astBound text.utf8ByteSize :=
  astBound_mono (MatchRelB2MirSafety.scalar_count_input text)

theorem parser_payload_le {cfg : NativeConfig} {text : String} {tree : Parsed}
    {frame : FrontendStorage.ParserFrame}
    (parsed : Parse.run cfg text = .ok tree)
    (owned : FrontendStorage.Disciplined text tree.expr frame) :
    frame.payload.bytes ≤ parserPayloadBound text.utf8ByteSize :=
  (FrontendStorage.parser_peak parsed owned).trans (parser_payload_le_input text)

theorem retained_ast_le {cfg : NativeConfig} {text : String} {tree : Parsed}
    (parsed : Parse.run cfg text = .ok tree) :
    retainedAstBytes tree.expr ≤ astBound text.utf8ByteSize :=
  (FrontendStorage.retained_ast parsed).trans (retained_pattern_le_input text)

theorem guarded_ast_le {cfg : NativeConfig} {text : String} {tree : Parsed}
    (parsed : Guarded.parse cfg text = .ok tree) :
    retainedAstBytes tree.expr ≤ astBound text.utf8ByteSize :=
  retained_ast_le ((Parse.run_ok ..).mpr (Guarded.parse_ok parsed))

theorem scalarSlots_le {text : String} {bytes : Nat} (bound : text.utf8ByteSize ≤ bytes) :
    scalarSlots text ≤ bytes :=
  (MatchRelB2MirSafety.scalar_count_input text).trans bound

theorem read_ast_le {cfg : NativeConfig} {x : Request} {q : QueryInput}
    (read : Guarded.read cfg x = .ok q) {bytes : Nat}
    (bound : ∀ text ∈ Guarded.texts x, text.utf8ByteSize ≤ bytes) :
    FrontendStorage.ast q ≤ retainedBound bytes := by
  cases x with
  | empty text =>
    unfold Guarded.read at read
    cases parsed : Guarded.parse cfg text with
    | error e => simp [parsed] at read
    | ok tree =>
      simp only [parsed, Except.ok.injEq] at read
      subst q
      have size := astBound_mono (bound text (by simp [Guarded.texts]))
      exact ((guarded_ast_le parsed).trans size).trans (Nat.le_mul_of_pos_left _ (by decide))
  | pair kind left right =>
    unfold Guarded.read at read
    cases l : Guarded.parse cfg left with
    | error e => simp [l] at read
    | ok first =>
      cases r : Guarded.parse cfg right with
      | error e => simp [l,r] at read
      | ok second =>
        simp only [l,r,Except.ok.injEq] at read
        subst q
        have lSize := astBound_mono (bound left (by simp [Guarded.texts]))
        have rSize := astBound_mono (bound right (by simp [Guarded.texts]))
        rw [retainedBound,Nat.two_mul]
        exact Nat.add_le_add ((guarded_ast_le l).trans lSize) ((guarded_ast_le r).trans rSize)


def retainedOperandBytes : Option Parsed → Nat
  | none => 0
  | some tree => retainedAstBytes tree.expr

/-- An allocation site is charged together with the surrounding parser.
The journal entry at the caller boundary has no parser buffer yet. -/
def parserMomentLive (text : String) : Option ParserClassTimeline.Cut → Nat
  | none => 0
  | some cut => parserPayloadBound text.utf8ByteSize + parserCutBytes cut

def operandMomentLive (text : String) (entry : Option ParserClassTimeline.Cut × Option Parsed) : Nat :=
  retainedOperandBytes entry.2 + parserMomentLive text entry.1

theorem liveParserMoment_le (c : SiteMatch.Certificate files) (limits : ParserAllocation.Site → Nat)
    (budget : Nat) (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (cut : ParserClassTimeline.Cut)
    (actual : cut ∈ (Live.enter c limits budget cfg text).journal.admitted) :
    parserMomentLive text (some cut) ≤ parserBound text.utf8ByteSize :=
  Nat.add_le_add_left (liveParserCutBytes_le c limits budget cfg text width cut actual) _

theorem liveParserPayload_le (c : SiteMatch.Certificate files) (limits : ParserAllocation.Site → Nat)
    (budget : Nat) (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    {tree : Parsed} {frame : FrontendStorage.ParserFrame} (parsed : Parse.run cfg text = .ok tree)
    (owned : FrontendStorage.Disciplined text tree.expr frame) (cut : ParserClassTimeline.Cut)
    (actual : cut ∈ (Live.enter c limits budget cfg text).journal.admitted) :
    frame.payload.bytes + parserCutBytes cut ≤ parserBound text.utf8ByteSize :=
  Nat.add_le_add (parser_payload_le parsed owned) (liveParserCutBytes_le c limits budget cfg text width cut actual)

theorem parseOperand_journal (c : Live.Certificate files) (cfg : NativeConfig) (left : Option Parsed)
    (text : String) {out : Relation42.OperandRead}
    (returned : Relation42.parseOperand c cfg left text = some out) :
    out.journal.retainedLeft = left ∧
    out.journal.cuts ⊆ (Live.enter c.parser (Relation42.parserSlots text)
      Relation42.classBytes cfg text).journal.admitted := by
  unfold Relation42.parseOperand at returned
  split at returned
  · cases Option.some.inj returned
    exact ⟨rfl,List.nil_subset _⟩
  · dsimp only at returned
    split at returned
    · cases Option.some.inj returned
      exact ⟨rfl,fun _ h => h⟩
    · contradiction

theorem operandJournal_le (c : Live.Certificate files) (cfg : NativeConfig) (left : Option Parsed)
    (text : String) (width : text.utf8ByteSize < 2^64) {out : Relation42.OperandRead}
    (returned : Relation42.parseOperand c cfg left text = some out)
    {bytes : Nat} (size : text.utf8ByteSize ≤ bytes)
    (held : retainedOperandBytes left ≤ astBound bytes)
    (entry : Option ParserClassTimeline.Cut × Option Parsed) (visit : entry ∈ out.journal.owners) :
    operandMomentLive text entry ≤ frontendBound bytes := by
  obtain ⟨same,paid⟩ := parseOperand_journal c cfg left text returned
  rcases entry with ⟨site,owner⟩
  have keep : retainedOperandBytes owner ≤ astBound bytes := by
    rw [(out.journal.retained site owner visit).trans same]
    exact held
  have parser : parserMomentLive text site ≤ parserBound text.utf8ByteSize := by
    rcases List.mem_cons.mp visit with head | later
    · have start : site = none := congrArg Prod.fst head
      rw [start]
      exact Nat.zero_le _
    · obtain ⟨cut,mem,entry⟩ := List.mem_map.mp later
      have actual : site = some cut := (congrArg Prod.fst entry).symm
      rw [actual]
      exact liveParserMoment_le c.parser (Relation42.parserSlots text) Relation42.classBytes cfg text
        width cut (paid mem)
  exact Nat.add_le_add keep (parser.trans (parserBound_mono size))

def operandMoments (text : String) (journal : Relation42.OperandJournal) : List Nat :=
  journal.owners.map (operandMomentLive text)

theorem operandMoments_le (c : Live.Certificate files) (cfg : NativeConfig) (left : Option Parsed)
    (text : String) (width : text.utf8ByteSize < 2^64) {out : Relation42.OperandRead}
    (returned : Relation42.parseOperand c cfg left text = some out)
    {bytes : Nat} (size : text.utf8ByteSize ≤ bytes)
    (held : retainedOperandBytes left ≤ astBound bytes)
    (moment : Nat) (visit : moment ∈ operandMoments text out.journal) :
    moment ≤ frontendBound bytes := by
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp visit
  exact operandJournal_le c cfg left text width returned size held entry mem

/-- Both sides are obtained from the source caller's parser execution.
Every right-side allocation includes the already-retained left tree. -/
def relationParserMoments (x : Request) (out : Relation42.OperandResult) : List Nat :=
  match x with
  | .empty text => operandMoments text out.first
  | .pair _ left right =>
    operandMoments left out.first ++ (out.right.map (operandMoments right)).getD []

theorem read_parser_moments_le (c : Live.Certificate files) {cfg : NativeConfig} {x : Request}
    {out : Relation42.OperandResult} (returned : Relation42.read c cfg x = some out)
    (scope : Scope.Canonical cfg (Guarded.texts x))
    {bytes : Nat} (size : ∀ text ∈ Guarded.texts x, text.utf8ByteSize ≤ bytes)
    (moment : Nat) (visit : moment ∈ relationParserMoments x out) :
    moment ≤ frontendBound bytes := by
  have width (text : String) (mem : text ∈ Guarded.texts x) : text.utf8ByteSize < 2^64 :=
    (scope.bytes text mem).trans_lt (by decide)
  cases x with
  | empty text =>
    have mem : text ∈ Guarded.texts (.empty text) := by simp [Guarded.texts]
    obtain ⟨a,read,_,_⟩ := Relation42.parse_operand_exact c cfg none text (width text mem)
    simp only [Relation42.read,read,Bind.bind,Option.bind_some] at returned
    cases Option.some.inj returned
    exact operandMoments_le c cfg none text (width text mem) read (size text mem) (Nat.zero_le _) moment visit
  | pair kind left right =>
    have lMem : left ∈ Guarded.texts (.pair kind left right) := by simp [Guarded.texts]
    have rMem : right ∈ Guarded.texts (.pair kind left right) := by simp [Guarded.texts]
    obtain ⟨a,first,same,_⟩ := Relation42.parse_operand_exact c cfg none left (width left lMem)
    have leftBound := operandMoments_le c cfg none left (width left lMem) first
      (size left lMem) (Nat.zero_le (astBound bytes))
    simp only [Relation42.read,first,Bind.bind,Option.bind_some] at returned
    cases result : a.parsed with
    | error fault =>
      rw [result] at returned
      cases Option.some.inj returned
      simpa [relationParserMoments] using leftBound moment (by simpa [relationParserMoments] using visit)
    | ok tree =>
      obtain ⟨b,second,_,_⟩ :=
        Relation42.parse_operand_exact c cfg (some tree) right (width right rMem)
      simp only [result,second,Option.bind_some] at returned
      cases Option.some.inj returned
      rw [result] at same
      have keep : retainedOperandBytes (some tree) ≤ astBound bytes :=
        (guarded_ast_le same.symm).trans (astBound_mono (size left lMem))
      have bounds : moment ∈ operandMoments left a.journal ∨ moment ∈ operandMoments right b.journal :=
        List.mem_append.mp visit
      exact bounds.elim (leftBound moment)
        (operandMoments_le c cfg (some tree) right (width right rMem) second (size right rMem) keep moment)

end RegexRel.SourceRelation.Checked.Peak
