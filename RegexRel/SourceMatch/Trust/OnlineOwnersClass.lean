module

public import RegexRel.SourceMatch.Trust.OnlineOwners
public import RegexRel.SourceMatch.Trust.ClassLive

/-! Union and publication requests preserve the enclosing scope.
The former include the old accumulator, operand, endpoints and new
accumulator. The latter charge whole interval slots up to the handoff. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineOwnersClass

open OnlineCuts OnlineOwners
open ParserSites (Result)
open RustParserRecursive (Parsed nextChar)
open RegexSourceLanguage (Policy)
open ClassUnionStorage (Buffer)

variable {scope : Scope}

def ClassCharge (r : Request) : Prop :=
  match r.site with
  | .classUnion frame => r.proposed = frame.liveBytes
  | .classPublish _ _ | .classEnd => 8 ∣ r.proposed
  | _ => False

def ClassRequest (scope : Scope) (r : Request) : Prop :=
  r.scope = scope ∧ ClassCharge r

theorem publication_request (i capacity : Nat)
    (stage : ClassPublicationTimeline.Stage) (slots : Nat) (next : Unit → Ledger α)
    (later : EveryRequest (ClassRequest scope) (next ())) :
    EveryRequest (ClassRequest scope) (OnlinePublication.request scope i capacity stage slots next) :=
  issued _ _ _ _ _ _ ⟨rfl,slots,rfl⟩ later

theorem publication_pushes (i raw domain : Nat)
    (next : Unit → Ledger α) (later : EveryRequest (ClassRequest scope) (next ()))
    (index count : Nat) :
    EveryRequest (ClassRequest scope) (OnlinePublication.pushes scope i raw domain next index count) := by
  induction count generalizing index with
  | zero => exact later
  | succ n ih =>
    rw [OnlinePublication.pushes]
    exact publication_request (scope := scope) _ _ _ _ _ (ih _)

theorem publication_owners (alphabet : Alphabet)
    (i raw count : Nat) (next : Unit → Ledger α)
    (later : EveryRequest (ClassRequest scope) (next ())) :
    EveryRequest (ClassRequest scope) (OnlinePublication.publish scope alphabet i raw count next) := by
  unfold OnlinePublication.publish
  dsimp only
  apply publication_request (scope := scope)
  apply publication_request (scope := scope)
  apply publication_request (scope := scope)
  apply publication_request (scope := scope)
  apply publication_pushes (scope := scope)
  apply publication_request (scope := scope)
  apply publication_request (scope := scope)
  exact publication_request (scope := scope) _ _ _ _ _ later

theorem end_owners (i bytes : Nat)
    (whole : 8 ∣ bytes) (next : Unit → Ledger α)
    (later : EveryRequest (ClassRequest scope) (next ())) :
    EveryRequest (ClassRequest scope) (issue scope .classEnd i bytes next) :=
  issued _ _ _ _ _ _ ⟨rfl,whole⟩ later

private theorem handoff_slots (out : Result (Buffer × Nat)) (parsed : Result Parsed) :
    8 ∣ (if (OnlinePublication.payment (.ok out) parsed).2
      then (OnlinePublication.payment (.ok out) parsed).1 else NestedParserStorage.ceiling) := by
  have ceiling : 8 ∣ NestedParserStorage.ceiling := by decide
  rcases out with _ | ⟨label,stop⟩
  · cases parsed <;> simp [OnlinePublication.payment,ceiling]
  · rcases parsed with _ | ⟨expr,next⟩
    · simp [OnlinePublication.payment,ceiling]
    · cases expr <;> simp only [OnlinePublication.payment]
      case charSet expected place =>
        change 8 ∣ (if (label.rows == expected.val && stop == next) = true
          then label.bytes else NestedParserStorage.ceiling)
        by_cases h : (label.rows == expected.val && stop == next) = true
        · rw [ite_eq_left h]
          exact ⟨label.capacity,rfl⟩
        · rw [ite_eq_right h]
          exact ceiling
      all_goals exact ceiling

theorem handoff_owners (i : Nat)
    (out : Result (Buffer × Nat)) (value : Unit → Result Parsed) :
    EveryRequest (ClassRequest scope) (OnlinePublication.handoff i out value scope) := by
  unfold OnlinePublication.handoff
  dsimp only
  exact end_owners (scope := scope) _ _ (handoff_slots out (value ())) _ (no_requests _ _)

theorem finish_owners (alphabet : Alphabet)
    (i : Nat) (raw : Buffer) (output : Result (List Interval × Nat))
    (value : Unit → Result Parsed) :
    EveryRequest (ClassRequest scope) (OnlinePublication.finish alphabet i raw output value scope) := by
  rcases output with _ | ⟨rows,stop⟩
  · exact handoff_owners (scope := scope) _ _ _
  · exact publication_owners (scope := scope) _ _ _ _ _ (handoff_owners (scope := scope) _ _ _)


theorem classCharge_ordinary (r : Request) (charge : ClassCharge r) :
    r.site ≠ .cutoff := by
  intro h
  unfold ClassCharge at charge
  rw [h] at charge
  exact charge

theorem classCharge_shape (cursor : Nat) (r : Request) (charge : ClassCharge r) :
    ChargeShape cursor r := by
  cases h : r.site <;> simp_all [ClassCharge,ChargeShape]

theorem export_owners {room held cursor : Nat} {scope : Scope} {o : Ledger α}
    (ctx : Context room held cursor scope) (classRun : EveryRequest (ClassRequest scope) o) :
    EveryRequest (RequestOK room held cursor) o := by
  apply weaken classRun
  rintro ⟨requestScope,site,pos,proposed⟩ ⟨rfl,amount⟩
  apply contextual ctx site pos proposed
  · intro eq
    cases eq
    exact amount
  · exact classCharge_shape cursor _ amount


open ClassFramesCore (Ending Resumption)
open MatchRelB2MirEndpoint (defaultAddress)

theorem receipts_owners (scope : Scope) (i : Nat) (history : List Resumption)
    (finish : Ending → Ledger α) (final : Ending)
    (tail : EveryRequest (ClassRequest scope) (finish final)) :
    EveryRequest (ClassRequest scope) (ClassLiveWalk.receipts scope finish i history final) := by
  induction history with
  | nil =>
    cases final with
    | error err source => exact tail
    | closed stop count accumulator => exact tail
    | refused proposal => exact refused _ _ ⟨rfl,rfl⟩
  | cons event rest ih =>
    rw [ClassLiveWalk.receipts]
    apply prepended _ _ _ _ ih
    intro r h
    rcases List.mem_singleton.mp h with rfl
    exact ⟨rfl,rfl⟩

theorem finish_requests (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (scope : Scope) (inverted : Bool) (final : Ending) :
    EveryRequest (ClassRequest scope) (ClassLive.finish im policy s i scope inverted final) := by
  cases final with
  | error native source => exact finish_owners _ _ _ _ _
  | closed stop count acc => exact finish_owners _ _ _ _ _
  | refused proposal => exact refused _ _ ⟨rfl,rfl⟩

theorem class_requests (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (scope : Scope) :
    EveryRequest (ClassRequest scope) (ClassLive.classPlan im policy s i scope) := by
  unfold ClassLive.classPlan
  split
  · exact receipts_owners scope _ _ _ _ (finish_requests im.base.base policy s i scope _ _)
  · exact end_owners _ _ (by decide) _ (no_requests _ _)

theorem class_owners (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (scope : Scope) {room held cursor : Nat} (ctx : Context room held cursor scope)
    (_opens : nextChar s.state.input i = some '[') :
    EveryRequest (RequestOK room held cursor) (ClassLive.classPlan im policy s i scope) :=
  export_owners ctx (class_requests im policy s i scope)

theorem class_sites (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (scope : Scope) :
    EveryRequest (fun r => r.site ≠ .cutoff) (ClassLive.classPlan im policy s i scope) :=
  weaken (class_requests im policy s i scope) (fun _ h => classCharge_ordinary _ h.2)

end RegexRel.SourceMatch.Trust.OnlineOwnersClass
