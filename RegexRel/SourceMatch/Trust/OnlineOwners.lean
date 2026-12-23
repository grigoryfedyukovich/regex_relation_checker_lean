module

public import RegexRel.SourceMatch.Trust.OnlineCuts

/-! Every reached request, including the first refusal, has its own
snapshot of the suspended allocations. The cursor is the outermost
parser-owned allocation, and the caller's resident bytes are separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineOwners

open OnlineCuts
open SourceMatch.Resource.FrontendLifetime.Grammar (Pending)

def EveryRequest (P : Request → Prop) (ledger : Ledger α) : Prop :=
  (∀ r ∈ ledger.paid, P r) ∧
  match ledger.result with
  | .ok _ => True
  | .error r => P r

theorem weaken {ledger : Ledger α} {P Q : Request → Prop}
    (ok : EveryRequest P ledger) (imp : ∀ r, P r → Q r) : EveryRequest Q ledger := by
  refine ⟨fun r mem => imp r (ok.1 r mem),?_⟩
  have verdict := ok.2
  cases h : ledger.result with
  | ok => trivial
  | error r => rw [h] at verdict; exact imp r verdict

theorem no_requests (P : Request → Prop) (result : α) :
    EveryRequest P (succeed result) := by simp [EveryRequest,succeed]

theorem refused (P : Request → Prop) (r : Request) (ok : P r) :
    EveryRequest P (⟨[],.error r⟩ : Ledger α) := by simp [EveryRequest,ok]

theorem prepended (P : Request → Prop) (prior : List Request) (later : Ledger α)
    (before : ∀ r ∈ prior, P r) (ok : EveryRequest P later) :
    EveryRequest P (prepend prior later) := by
  refine ⟨?_,ok.2⟩
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · exact before r h
  · exact ok.1 r h

theorem issued (P : Request → Prop) (scope : Scope) (site : Site) (pos proposed : Nat)
    (next : Unit → Ledger α) (ok : P ⟨scope,site,pos,proposed⟩)
    (later : EveryRequest P (next ())) : EveryRequest P (issue scope site pos proposed next) := by
  unfold issue
  dsimp only
  split
  · exact refused P _ ok
  · exact prepended P _ _ (by simpa using ok) later

theorem chained (P : Request → Prop) (ledger : Ledger α) (next : α → Ledger β)
    (ok : EveryRequest P ledger)
    (later : ∀ x, ledger.result = .ok x → EveryRequest P (next x)) :
    EveryRequest P (chain ledger next) := by
  unfold chain
  have verdict := ok.2
  split
  · rename_i r stopped
    rw [stopped] at verdict
    exact ⟨ok.1,verdict⟩
  · exact prepended P _ _ ok.1 (later _ ‹_›)

theorem after_requests (P : Request → Prop) (scope : Scope) (plan : Plan α) (next : α → Nat → Plan β)
    (known : EveryRequest P (plan scope))
    (later : ∀ x bytes, EveryRequest P (next x bytes scope)) :
    EveryRequest P (after plan next scope) := by
  apply chained _ _ _ known
  rintro (e|⟨x,bytes⟩) _
  · exact no_requests _ _
  · exact later _ _

def StackOwner : Owner → Prop
  | .cursor _ => False
  | _ => True

inductive ParserStack (cursorBytes : Nat) : List Owner → Prop where
  | cursor : ParserStack cursorBytes [.cursor cursorBytes]
  | suspend {owner : Owner} {rest : List Owner} :
      StackOwner owner → ParserStack cursorBytes rest → ParserStack cursorBytes (owner :: rest)

structure Context (room resident cursorBytes : Nat) (scope : Scope) : Prop where
  room_eq : scope.room = room
  held_eq : scope.held = resident + (scope.owners.map Owner.bytes).sum
  stack : ParserStack cursorBytes scope.owners

theorem cursor_enter (room resident cursorBytes : Nat) :
    Context room resident cursorBytes ((⟨room,resident,[]⟩ : Scope).push (.cursor cursorBytes)) :=
  ⟨rfl,by simp [Scope.push,Owner.bytes],.cursor⟩

theorem Context.extend {room resident cursorBytes : Nat} {scope : Scope} {owner : Owner}
    (ctx : Context room resident cursorBytes scope) (localOwner : StackOwner owner) :
    Context room resident cursorBytes (scope.push owner) := by
  refine ⟨ctx.room_eq,?_,.suspend localOwner ctx.stack⟩
  simp only [Scope.push,List.map_cons,List.sum_cons,ctx.held_eq]
  omega

def ChargeShape (cursorBytes : Nat) (r : Request) : Prop :=
  match r.site with
  | .collect => r.pos = 0 ∧ r.proposed = 2 * cursorBytes
  | .cutoff => r.proposed = 0
  | .concatPush pending incoming | .altPush pending incoming => r.proposed = pending.pushPeak incoming
  | .initialize incoming => r.proposed = (Pending.first incoming).live
  | .concatEnd | .branchesEnd =>
    ∃ pending tail, r.scope.owners = .finalizing r.pos pending :: tail ∧ r.proposed = pending.retained
  | .repeat => ∃ pending tail, r.scope.owners = .concat r.pos pending :: tail
  | .classUnion frame => r.proposed = frame.liveBytes
  | .classPublish _ _ => 8 ∣ r.proposed
  | .classEnd => 8 ∣ r.proposed
  | _ => True

structure RequestOK (room resident cursorBytes : Nat) (request : Request) : Prop where
  totals : request.scope.room = room ∧
    request.scope.held = resident + (request.scope.owners.map Owner.bytes).sum
  active : match request.site with
    | .collect => request.scope.owners = []
    | _ => ParserStack cursorBytes request.scope.owners
  charge : ChargeShape cursorBytes request

theorem contextual {room resident cursorBytes : Nat} {scope : Scope}
    (ctx : Context room resident cursorBytes scope)
    (site : Site) (pos proposed : Nat) (ordinary : site ≠ .collect)
    (amount : ChargeShape cursorBytes ⟨scope,site,pos,proposed⟩) :
    RequestOK room resident cursorBytes ⟨scope,site,pos,proposed⟩ := by
  refine ⟨⟨ctx.room_eq,ctx.held_eq⟩,?_,amount⟩
  cases site
  case collect => exact (ordinary rfl).elim
  all_goals exact ctx.stack

theorem context_charge {room resident cursorBytes : Nat} {scope : Scope} {α : Type}
    (ctx : Context room resident cursorBytes scope) (site : Site) (pos bytes : Nat)
    (value : Unit → ParserSites.Result α) (ordinary : site ≠ .collect)
    (amount : ChargeShape cursorBytes ⟨scope,site,pos,bytes⟩) :
    EveryRequest (RequestOK room resident cursorBytes) (charge site pos bytes value scope) :=
  issued _ _ _ _ _ _ (contextual ctx site pos bytes ordinary amount) (no_requests _ _)

theorem context_done {room resident cursorBytes : Nat} {scope : Scope} {α : Type}
    (ctx : Context room resident cursorBytes scope) (site : Site) (pos bytes : Nat)
    (value : Unit → α) (ordinary : site ≠ .collect)
    (amount : ChargeShape cursorBytes ⟨scope,site,pos,bytes⟩) :
    EveryRequest (RequestOK room resident cursorBytes) (done site pos bytes value scope) :=
  context_charge ctx site pos bytes (fun _ => .ok (value ())) ordinary amount

theorem context_observe {room resident cursorBytes : Nat} {scope : Scope} {α : Type}
    (ctx : Context room resident cursorBytes scope) (site : Site) (pos bytes : Nat)
    (next : Unit → Plan α) (ordinary : site ≠ .collect)
    (amount : ChargeShape cursorBytes ⟨scope,site,pos,bytes⟩)
    (later : EveryRequest (RequestOK room resident cursorBytes) (next () scope)) :
    EveryRequest (RequestOK room resident cursorBytes) (observe site pos bytes next scope) :=
  issued _ _ _ _ _ _ (contextual ctx site pos bytes ordinary amount) later

end RegexRel.SourceMatch.Trust.OnlineOwners
