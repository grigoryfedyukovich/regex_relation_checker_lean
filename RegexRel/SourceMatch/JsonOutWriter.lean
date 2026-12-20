module

public import RegexRel.SourceMatch.JsonOutEdit

/-! Serde writer instantiation for the typed Match invocation. Formatter
chunks are written incrementally as UTF-8. A writer can fail at any call.
The Vec-backed success interpretation models amortized allocation under
the external memory contract. -/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchJSON (Text lit sum)
open MatchCLI (Reply utf)
open MatchRelA4CliJson (SerdeInvocation capturedSerde)
open MatchRelA4PrettyFormatter (writeChunks pinnedPlan chunk_stream_append)
open MatchRelA4PrettyJson (report)
open MatchRelA4SerdeWriter (writerQuoted writer_quoted_exact)
open MatchRelF3 (jsonDraft)

abbrev Write := ByteArray → Text → Except String ByteArray

def collect : Write := fun buf chunk => .ok (buf ++ utf chunk)

theorem utf_nil : utf [] = ByteArray.empty := by
  rw [utf_eq, List.utf8Encode_nil]

theorem write_all (buf : ByteArray) (parts : List Text) :
    writeChunks collect buf parts = .ok (buf ++ utf parts.flatten) := by
  induction parts generalizing buf with
  | nil => simp [writeChunks, utf_nil]
  | cons part rest ih =>
    simp only [writeChunks, collect, Except.bind, List.flatten_cons, utf_append]
    rw [ih, ByteArray.append_assoc]

theorem write_fail (write : Write) (buf mid : ByteArray) (done pending : List Text)
    (part : Text) (msg : String) (before : writeChunks write buf done = .ok mid)
    (atPart : write mid part = .error msg) :
    writeChunks write buf (done ++ part :: pending) = .error msg := by
  rw [chunk_stream_append, before]
  exact MatchRelA4PrettyFormatter.indentation_error_short_circuits _ _ _ _ _ atPart

theorem error_prefix (write : Write) (buf : ByteArray) (parts : List Text) (msg : String) :
    writeChunks write buf parts = .error msg ↔
    ∃ done part pending mid, parts = done ++ part :: pending ∧
      writeChunks write buf done = .ok mid ∧ write mid part = .error msg := by
  constructor
  · intro failed
    induction parts generalizing buf with
    | nil => contradiction
    | cons part rest ih =>
      rw [writeChunks] at failed
      cases h : write buf part with
      | error e =>
        rw [h] at failed
        exact ⟨[],part,rest,buf,rfl,rfl,h.trans failed⟩
      | ok next =>
        rw [h] at failed
        obtain ⟨done,last,pending,mid,rfl,prev,err⟩ := ih next failed
        refine ⟨part :: done,last,pending,mid,rfl,?_,err⟩
        rw [writeChunks,h]
        exact prev
  · rintro ⟨done,part,pending,mid,rfl,prev,err⟩
    exact write_fail _ _ _ _ _ _ _ prev err

/-- An external writeAll implementation only needs the append law on
calls actually reached. Empty buffers need no successful call. -/
def Writes : Write → ByteArray → List Text → Prop
  | _, _, [] => True
  | w, buf, part :: rest =>
      w buf part = .ok (buf ++ utf part) ∧ Writes w (buf ++ utf part) rest

theorem writes_collect (buf : ByteArray) (parts : List Text) : Writes collect buf parts := by
  induction parts generalizing buf with
  | nil => trivial
  | cons part rest ih => exact ⟨rfl, ih _⟩

theorem writes_result (write : Write) (buf : ByteArray) (parts : List Text)
    (h : Writes write buf parts) : writeChunks write buf parts = .ok (buf ++ utf parts.flatten) := by
  induction parts generalizing buf with
  | nil => exact write_all _ []
  | cons part rest ih =>
    obtain ⟨prev,next⟩ := h
    rw [writeChunks, prev, List.flatten_cons, utf_append, ← ByteArray.append_assoc]
    exact ih _ next

def invocation (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :=
  capturedSerde b m r old (sum (MatchText.metrics r).2.1 old)

def chunks (call : SerdeInvocation) : Option (List Text) :=
  (MatchRelA4Numeric.render pinnedPlan 8 ⟨0,false⟩ (report call)).map Prod.snd

theorem chunks_exact (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    ∃ parts, chunks (invocation b m r old) = some parts ∧ parts.flatten = jsonDraft b m r old := by
  obtain ⟨_,parts,computed,eq,_⟩ := MatchRelA4JsonCapacity.captured_chunk_capacity
    b m r old _ (Nat.le_refl _)
  exact ⟨parts, congrArg (Option.map Prod.snd) computed, eq⟩

def serialize (write : Write) (call : SerdeInvocation) : Except String ByteArray :=
  match chunks call with
  | none => .error "formatter depth overflow"
  | some parts => writeChunks write ByteArray.empty parts

def WriterOk (write : Write) (call : SerdeInvocation) : Prop :=
  ∀ parts, chunks call = some parts → Writes write ByteArray.empty parts

theorem collect_ok (call : SerdeInvocation) : WriterOk collect call :=
  fun _ _ => writes_collect _ _

theorem serialize_exact (write : Write) (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (r : Reply) (old : Nat) (ok : WriterOk write (invocation b m r old)) :
    serialize write (invocation b m r old) = .ok (utf (jsonDraft b m r old)) := by
  obtain ⟨parts,computed,eq⟩ := chunks_exact b m r old
  rw [serialize, computed]
  simpa only [eq, ByteArray.empty_append] using writes_result write _ _ (ok _ computed)

theorem serialize_error_iff (write : Write) (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (r : Reply) (old : Nat) (msg : String) :
    serialize write (invocation b m r old) = .error msg ↔
      ∃ done part pending mid, chunks (invocation b m r old) = some (done ++ part :: pending) ∧
        writeChunks write ByteArray.empty done = .ok mid ∧ write mid part = .error msg := by
  obtain ⟨parts,computed,_⟩ := chunks_exact b m r old
  rw [serialize, computed]
  simpa only [Option.some.injEq] using error_prefix write ByteArray.empty parts msg

theorem string_bytes (s : String) (buf : ByteArray) (fuel : Nat)
    (state : MatchRelA4PrettyFormatter.State) :
    MatchRelA4Numeric.render pinnedPlan (fuel + 1) state (.string s) =
        some (state, [writerQuoted s]) ∧
    writeChunks collect buf [writerQuoted s] = .ok (buf ++ utf (MatchJSON.quoted s)) ∧
    ∀ tail, MatchJSON.readQuoted (writerQuoted s ++ tail) = some (s, tail) := by
  refine ⟨rfl,?_,?_⟩
  · rw [write_all,writer_quoted_exact]
    simp
  · intro tail
    rw [writer_quoted_exact, MatchJSON.quoted_inverse]

theorem assumptions_use_same_writer (cfg : MatchJSON.Settings) (xs : Text)
    (member : xs ∈ MatchRelA4BaseReport.assumptionTexts cfg)
    (fuel : Nat) (state : MatchRelA4PrettyFormatter.State) :
    MatchRelA4Numeric.render pinnedPlan (fuel + 1) state (.ascii xs) =
      MatchRelA4Numeric.render pinnedPlan (fuel + 1) state (.string (String.ofList xs)) := by
  simp only [MatchRelA4Numeric.render, writer_quoted_exact]
  have eq := MatchRelA4PrettyJson.pretty_assumption_uses_string cfg xs 0 0 member
  exact congrArg (fun ys => some (state,[ys])) eq

end RegexRel.SourceMatch.JsonOut
