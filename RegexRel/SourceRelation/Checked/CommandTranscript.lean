module

public import RegexRel.SourceRelation.Checked.CommandReceipt

/-! Recover the application observation from the recorded input, the evidence
and a write service. No exit code, claim, header mode or parsed command is
supplied to the local replay. The final native check uses a separate runtime
profile for a failure of stderr itself. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandTranscript

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open CommandReceipt (Answer)
open DiagnosticRoute (BinaryReads)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open InterruptedProcess (Native)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
variable {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray} {claim : Delivery.Seen}
  {target : String} {a : Limit} {lim : Schema.Limits} {ans : Pair} {answer : Answer}
  {early : Bool} {ordinary : List String} {wire : ByteArray}

def predict (program : CharsetRelation.Program pg) (target : String) (io : Emit.Service)
    (early : Bool) (a : Limit) (lim : Schema.Limits) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (raw : List ClockSites.Reading) (wire : ByteArray) : Option (Delivery.Seen × Pair) := do
  let (l,p) ← CharsetRelation.preflight program target early a InlineFlags.reference argv fs fmt
  guard (early = true → (io .header l.header).fault = none)
  guard (JoinedBlocks.permits pin early a l p)
  let s ← PinTransport.replay pg lim l p raw wire
  let old := WritePair.previousIO io pin lim l p s
  let next := WritePair.guardedIO io pin lim l p s
  return (IntegratedRoute.result early l io old,
    ⟨next.file,IntegratedRoute.result early l io next,ReceiptDetail.summary l p s⟩)

theorem predict_iff (program : CharsetRelation.Program pg) :
    predict program target io early a lim ordinary fs fmt raw wire = some (claim,ans) ↔
    InterruptedProcess.withDevice program target io early a lim InlineFlags.reference ordinary
      fs fmt raw wire claim = some ans := by
  unfold predict InterruptedProcess.withDevice
  cases start : CharsetRelation.preflight program target early a InlineFlags.reference ordinary fs fmt with
  | none => simp
  | some price =>
    obtain ⟨l,p⟩ := price
    by_cases ok : early = true → (io .header l.header).fault = none
    · cases paid : JoinedBlocks.permits pin early a l p
      · simp [guard,paid]
      · cases atSite : PinTransport.replay pg lim l p raw wire with
        | none => simp [guard,ite_eq_left ok,paid,atSite]
        | some s =>
          by_cases same : IntegratedRoute.result early l io (WritePair.previousIO io pin lim l p s) = claim <;>
            simp [guard,ite_eq_left ok,paid,atSite,same]
    · simp [guard,ok]

def recover (program : CharsetRelation.Program pg) (target : String) (a : Limit)
    (lim : Schema.Limits) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (opt : Option ByteArray) :
    Option (Delivery.Seen × Answer) := do
  guard (NativeTarget.admitted target)
  let step ← CommandStart.run program.base.base.route svc files args fs fmt io
  match step with
  | .stop why obs =>
    guard (raw = [] ∧ opt = none)
    return (obs,.stopped why)
  | .proceed ordinary print =>
    let data ← opt
    let (obs,pair) ← predict program target io print a lim ordinary fs fmt raw data
    return (obs,.report pair)

theorem recover_iff (program : CharsetRelation.Program pg) :
    recover program target a lim svc files args fs fmt io raw opt = some (claim,answer) ↔
    CommandReceipt.check program target a lim svc files args fs fmt io raw opt claim = some answer := by
  unfold recover CommandReceipt.check
  by_cases admitted : NativeTarget.admitted target = true
  · cases start : CommandStart.run program.base.base.route svc files args fs fmt io with
    | none => simp [guard,admitted]
    | some step =>
      cases step with
      | stop why seen =>
        by_cases empty : raw = [] ∧ opt = none
        · obtain ⟨rfl,rfl⟩ := empty
          by_cases equal : seen = claim <;> simp [guard,admitted,equal]
        · by_cases noClock : raw = []
          · have file : opt ≠ none := fun h => empty ⟨noClock,h⟩
            simp [guard,admitted,file]
          · simp [guard,admitted,noClock]
      | proceed ordinary print =>
        cases opt with
        | none => simp [guard,admitted]
        | some file =>
          simp only [guard,admitted,↓reduceIte,pure,Bind.bind,Option.bind_some]
          constructor
          · intro h
            obtain ⟨⟨obs,pair⟩,result,eq⟩ := Option.bind_eq_some_iff.mp h
            cases eq
            rw [(predict_iff program).mp result]
            rfl
          · intro h
            obtain ⟨pair,result,eq⟩ := Option.bind_eq_some_iff.mp h
            cases eq
            rw [(predict_iff program).mpr result]
            rfl
  · simp [guard,admitted]

/-- At fixed inputs a checked observation, including any stopped prefix, is unique. -/
theorem unique (program : CharsetRelation.Program pg) {other : Delivery.Seen} {res : Answer}
    (one : CommandReceipt.check program target a lim svc files args fs fmt io raw opt claim = some answer)
    (two : CommandReceipt.check program target a lim svc files args fs fmt io raw opt other = some res) :
    claim = other ∧ answer = res :=
  Prod.mk.inj (Option.some.inj (((recover_iff program).mpr one).symm.trans
    ((recover_iff program).mpr two)))

/-- Linux profile for a permanently closed pipe or a full device. When
stderr itself is the failed sink, the hook cannot append a diagnostic.
Use this branch only under that sink contract. -/
def observe (answer : Answer) (thread : Nat) (obs : Delivery.Seen) : Option Native :=
  match answer,obs.stop with
  | .stopped .benchmark, .abort .brokenPipe | .stopped .benchmark, .abort .otherWrite
  | .stopped .config, .abort .brokenPipe | .stopped .config, .abort .otherWrite =>
    some ⟨-6,obs.out,obs.err⟩
  | _,_ => InterruptedProcess.observe thread obs

def verify (program : CharsetRelation.Program pg) (target : String) (a : Limit)
    (lim : Schema.Limits) (svc : Startup.Services) (files : BinaryReads J) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (opt : Option ByteArray) (thread : Nat) (native : Native) :
    Option Answer := do
  let (obs,result) ← recover program target a lim svc files args fs fmt io raw opt
  guard (observe result thread obs = some native)
  return result

variable {thread : Nat} {native : Native}

theorem verify_iff (program : CharsetRelation.Program pg) :
    verify program target a lim svc files args fs fmt io raw opt thread native = some answer ↔
    ∃ obs, CommandReceipt.check program target a lim svc files args fs fmt io raw opt obs = some answer ∧
      observe answer thread obs = some native := by
  unfold verify
  constructor
  · intro h
    obtain ⟨⟨obs,result⟩,found,ok⟩ := Option.bind_eq_some_iff.mp h
    by_cases valid : observe result thread obs = some native
    · simp [valid] at ok
      subst result
      exact ⟨obs,(recover_iff program).mp found,valid⟩
    · simp [valid] at ok
  · rintro ⟨obs,accepted,ok⟩
    rw [(recover_iff program).mpr accepted]
    simp [ok]

theorem transcript_unique (program : CharsetRelation.Program pg) {second : Native} {res : Answer}
    (h : verify program target a lim svc files args fs fmt io raw opt thread native = some answer)
    (k : verify program target a lim svc files args fs fmt io raw opt thread second = some res) :
    native = second ∧ answer = res := by
  obtain ⟨x,left,first⟩ := (verify_iff program).mp h
  obtain ⟨y,right,last⟩ := (verify_iff program).mp k
  obtain ⟨rfl,rfl⟩ := unique program left right
  exact ⟨Option.some.inj (first.symm.trans last),rfl⟩

theorem process_stop (program : CharsetRelation.Program pg) {why : CommandStart.Cause}
    (h : verify program target a lim svc files args fs fmt io raw opt thread native = some (.stopped why)) :
    raw = [] ∧ opt = none ∧ ∃ obs, observe (.stopped why) thread obs = some native ∧
      ∀ left right, CommandStart.original program.base.base.route svc files args fs fmt io left = obs ∧
        CommandStart.guarded program.base.base.route svc files args fs fmt io right = obs := by
  obtain ⟨obs,accepted,got⟩ := (verify_iff program).mp h
  obtain ⟨empty,absent,both,_⟩ := CommandReceipt.no_report program accepted
  exact ⟨empty,absent,obs,got,both⟩

theorem process_report (program : CharsetRelation.Program pg) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : KeyRoute.Feed → σ)
    (h : verify program target a lim svc files args fs fmt io raw opt thread native = some (.report ans)) :
    ∃ obs file l p s, opt = some file ∧ InterruptedProcess.observe thread obs = some native ∧
      PinTransport.replay pg lim l p raw file = some s ∧
      CommandReceipt.Both program.base.base.route svc files args fs fmt io lim obs ans l p s ∧
      ans.guardedFile.size = file.size + 78 ∧ ReportLanguages.Returned program.base lim ans l p s := by
  obtain ⟨obs,accepted,got⟩ := (verify_iff program).mp h
  obtain ⟨_,_,file,l,p,s,present,_,replayed,_,both,_,size,languages,_⟩ :=
    CommandReceipt.report_sound program digest accepted
  exact ⟨obs,file,l,p,s,present,got,replayed,both,size,languages⟩

end RegexRel.SourceRelation.Checked.CommandTranscript
