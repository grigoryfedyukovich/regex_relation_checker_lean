module

public import RegexRel.SourceRelation.Checked.PeakTimeline
public import RegexRel.SourceRelation.Checked.PeakFunding

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open RustSearchMachine (stateCount)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {cfg : NativeConfig} {q : QueryInput} {x : Request} {ms cap : Nat}
  {b : Prepared} {pin : Canonical.Capture}


open BuilderDispatch (Memory)
open Relation42 (Certificate Caller Time Decision)
open SourceMatch.Trust.LiveBuild (Receipt)
open RustNfaBackend (BackendReport)

variable {m : Memory} {t : Time}

/-- A single request runs either the relation or the Match worker. Keep
the input strings in addition to the phase with the largest footprint.
For Match the input includes the subject and the right graph has width 0. -/
def bound (p : Resource.LiveStorage.Policy) (bytes left right cap : Nat) : Nat :=
  bytes + max (relationBound p bytes left right cap) (matchReserve bytes left cap)

theorem bound_width {bytes l r cap : Nat} (input : bytes ≤ 2 * 2^20)
    (left : l ≤ 2^20) (right : r ≤ 2^20) (small : cap ≤ 2^20) :
    bound NativeStorage.policy bytes l r cap < 2^63 := by
  have h := relationBound_width input left right small
  have k := matchReserve_width input left small
  unfold bound
  omega

theorem admitted_width (scope : Scope.Canonical cfg (Guarded.texts x))
    (adm : Guarded.Admitted cfg q ms) :
    bound NativeStorage.policy (inputBytes x) (leftStates q) (rightStates q) cfg.cap.toNat < 2^63 :=
  bound_width (input_width scope) ((state_widths adm).1.trans scope.cap.2)
    ((state_widths adm).2.trans scope.cap.2) scope.cap.2

/-- The accounting trace cannot be empty by failure of an auxiliary
budget check. Both callers return this outcome on the same FIFO run. -/
theorem execution (c : Certificate pin) (scope : Scope.Canonical cfg (Guarded.texts x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : t.valid = true)
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q t.buildMillis) :
    ∃ (o : Live.Observation) (ready : Guarded.Ready) (report : BackendReport),
      o.query = q ∧ ready.query = q ∧
      Decision c cfg x t ready o.built o.seen report ∧ Storage cfg x t ready o.built o.seen ∧
      ∀ caller, Relation42.run c m caller cfg x t = some o.outcome ∧
        Live.observe c m caller cfg x t = some o ∧
        Live.moments c m caller cfg x t ≠ [] ∧
        ∀ moment ∈ Live.moments c m caller cfg x t,
          moment.live ≤ bound NativeStorage.policy (inputBytes x) (leftStates q) (rightStates q)
            cfg.cap.toNat := by
  obtain ⟨ops,r,graph,s,report,out,parsed,rfl,decision,_,observations⟩ :=
    observed_run c scope ascii mem clock read adm
  refine ⟨⟨ops,r.query,graph,s,out⟩,r,report,rfl,rfl,decision,decision_storage scope clock decision,?_⟩
  intro caller
  obtain ⟨ran,recorded⟩ := observations caller
  refine ⟨ran,recorded,?_⟩
  simp only [Live.moments,recorded,Option.map_some,Option.getD_some]
  constructor
  · intro none
    have len := timeline_length cfg x ⟨ops,r.query,graph,s,out⟩
    rw [none,List.length_nil] at len
    exact Nat.noConfusion len
  · intro moment visit
    exact (timeline_le scope clock parsed decision out moment visit).trans
      (Nat.add_le_add_left (le_max_left _ _) _)

/-- M20.6. The source equality ties the admitted G2 counts to this
invocation. A different small query cannot price this request. -/
theorem complete (c : Certificate pin) (caller : Caller)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (ascii : cfg.alphabet = .ascii)
    (mem : m.Valid) (clock : t.valid = true)
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q t.buildMillis) :
    (∀ moment ∈ Live.moments c m caller cfg x t,
      moment.live ≤ bound NativeStorage.policy (inputBytes x) (leftStates q) (rightStates q)
        cfg.cap.toNat) ∧
    bound NativeStorage.policy (inputBytes x) (leftStates q) (rightStates q) cfg.cap.toNat < 2^63 := by
  obtain ⟨_,_,_,_,_,_,_,runs⟩ := execution c scope ascii mem clock read adm
  exact ⟨(runs caller).2.2.2,admitted_width scope adm⟩

theorem machine_bytes (c : Certificate pin) (caller : Caller)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (ascii : cfg.alphabet = .ascii)
    (mem : m.Valid) (clock : t.valid = true)
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q t.buildMillis) :
    ∀ moment (_visit : moment ∈ Live.moments c m caller cfg x t),
      (BitVec.ofNat 64 moment.live).toNat = moment.live ∧ moment.live < 2^63 := by
  intro moment visit
  have h := complete c caller scope ascii mem clock read adm
  have small := (h.1 moment visit).trans_lt h.2
  exact ⟨(BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (small.trans_le (by decide))),small⟩

/-- Include the denied cut itself, but never a hypothetical suffix. -/
def matchVisits (receipt : Receipt Match42.Cut Match42.Reply) : List Match42.Cut :=
  match receipt.output with
  | .error (.denied cut) => receipt.paid ++ [cut]
  | _ => receipt.paid

variable {files : PublicPin.Files} {time : Public.Time} {text input : String}
  {tree : Parsed} {count : Nat}

theorem match_visited (c : SourceMatch.Trust.Live.Certificate files) (limits : Match42.Site → Nat)
    (quota : Nat) (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length) :
    ∀ cut ∈ matchVisits (Match42.run c limits quota time cfg text input),
      cut ∈ Match42.reference c quota time cfg text input := by
  rcases Match42.execution c scope clock limits quota with
    ⟨paid,cut,ran,⟨⟨rest,full⟩,_⟩,_⟩ | ⟨reply,ran,_⟩
  · rw [ran,full]
    intro item visit
    simp only [matchVisits,List.mem_append,List.mem_singleton] at visit
    exact List.mem_append.mpr (visit.imp_right (fun h => List.mem_cons.mpr (Or.inl h)))
  · rw [ran]
    exact fun _ mem => mem

/-- Match uses the same envelope. This covers a paid execution and any
prefix stopped by a denied allocation, for arbitrary site limits. -/
theorem match_complete (c : SourceMatch.Trust.Live.Certificate files)
    (limits : Match42.Site → Nat) (quota : Nat)
    (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length)
    (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count) :
    (∀ cut ∈ matchVisits (Match42.run c limits quota time cfg text input),
      text.utf8ByteSize + input.utf8ByteSize + matchCutBytes text cut ≤
        bound NativeStorage.policy (text.utf8ByteSize + input.utf8ByteSize) count 0 cfg.cap.toNat) ∧
    bound NativeStorage.policy (text.utf8ByteSize + input.utf8ByteSize) count 0 cfg.cap.toNat < 2^63 := by
  have bytes := Nat.add_le_add (scope.bytes text (by simp)) (scope.bytes input (by simp))
  refine ⟨?_,bound_width (bytes.trans (by decide)) ((Size.required_sound counted).2.trans scope.cap.2)
    (Nat.zero_le _) scope.cap.2⟩
  intro cut seen
  exact Nat.add_le_add_left (le_max_of_le_right
    (match_reference c quota time scope parsed counted cut
      (match_visited c limits quota scope clock cut seen))) _

/-- With the formula as the byte budget and as the common site
allowance, a parsed and sized Match cannot encounter allocation denial.
Timeout and state-limit outcomes are still observable worker results. -/
theorem match_success (c : SourceMatch.Trust.Live.Certificate files)
    (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length)
    (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count) :
    let quota := bound NativeStorage.policy (text.utf8ByteSize + input.utf8ByteSize)
      count 0 cfg.cap.toNat
    quota < 2^63 ∧ ∃ reply,
      Match42.run c (fun _ => quota) quota time cfg text input =
        ⟨Match42.reference c quota time cfg text input,.ok reply⟩ ∧
      Match42.Decision cfg text input time reply := by
  intro quota
  have room : matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat ≤ quota :=
    (le_max_right _ _).trans (Nat.le_add_left _ _)
  have granted := match_funded c time scope parsed counted room
  refine ⟨(match_complete c (fun _ => quota) quota scope clock parsed counted).2,?_⟩
  rcases Match42.execution c scope clock (fun _ => quota) quota with
    ⟨_,cut,_,⟨⟨_,prefixEq⟩,_,denied⟩,_⟩ | ⟨reply,ran,_,meaning⟩
  · have seen : cut ∈ Match42.reference c quota time cfg text input := by
      rw [prefixEq]
      exact List.mem_append.mpr (.inr List.mem_cons_self)
    exact Bool.noConfusion ((granted cut seen).symm.trans denied)
  · exact ⟨reply,ran,meaning⟩

end RegexRel.SourceRelation.Checked.Peak
