module

public import RegexRel.SourceRelation.Checked.ExpandedReceipt
public import RegexRel.SourceRelation.Checked.StartupEvidence

/-! Normalize the supported global option spellings on the selected
argument vector. Preserve the command suffix, including option-looking
operands. The actual Clap projection is checked on the original vector. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.InlineFlags

open SourceMatch RelationEvidence
open RelationModel (Request)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open DiagnosticRoute (BinaryReads reads)

def inline (token : String) : Option Flags.Block :=
  match token.splitOn "=" with
  | key :: value :: rest => some (key,some (String.intercalate "=" (value :: rest)))
  | _ => none

def scan : List String → Option (List Flags.Block)
  | [] => some []
  | token :: tail =>
    match inline token with
    | some (key,value) =>
      if key ∈ Flags.switches then none
      else (scan tail).map ((key,value) :: ·)
    | none =>
      if token ∈ Flags.switches then (scan tail).map ((token,none) :: ·)
      else match tail with
      | [] => none
      | value :: next => (scan next).map ((token,some value) :: ·)

def normalize (argv : List String) : Option (List String) := do
  let (exe :: raw,request) ← Startup.split argv.reverse | none
  let flags ← scan raw
  let sorted ← Flags.canonical flags
  return (exe :: sorted) ++ Startup.suffix request

theorem normalize_suffix (exe : String) (raw : List String) (request : Request) :
    normalize ((exe :: raw) ++ Startup.suffix request) =
      ((scan raw).bind Flags.canonical).map (fun sorted => (exe :: sorted) ++ Startup.suffix request) := by
  unfold normalize
  rw [Startup.split_suffix]
  simp only [Bind.bind,Option.bind_some]
  cases scan raw with
  | none => rfl
  | some blocks =>
    simp only [Option.bind_some]
    cases Flags.canonical blocks <;> rfl

def admit (svc : Startup.Services) (argv : List String) : Option (List String) := do
  let ordinary ← normalize argv
  let typed ← Flags.recognize ordinary
  guard (decide (svc.parseFrom argv = some typed))
  return ordinary

theorem admit_iff (svc : Startup.Services) (argv ordinary : List String) :
    admit svc argv = some ordinary ↔ normalize argv = some ordinary ∧
      ∃ typed, Flags.recognize ordinary = some typed ∧ svc.parseFrom argv = some typed := by
  unfold admit
  cases normalized : normalize argv with
  | none => simp
  | some v =>
    cases parsed : Flags.recognize v with
    | none =>
      simp only [Bind.bind,Option.bind_some,parsed,Option.bind_none,reduceCtorEq,Option.some.injEq]
      apply Iff.symm
      apply iff_false_intro
      rintro ⟨h,typed,eq,_⟩
      subst v
      rw [parsed] at eq
      contradiction
    | some typed =>
      by_cases actual : svc.parseFrom argv = some typed
      · simp [guard,parsed,actual]
        intro eq
        subst v
        simp [parsed]
      · simp [guard,parsed,actual]
        intro eq fields h clap
        subst v
        exact actual (clap.trans (congrArg some (Option.some.inj (h.symm.trans parsed))))

/-- The canonical vector is internal to the checker. Only the supplied
Clap observation on the selected vector is used for process delivery. -/
def reference : Startup.Services := ⟨fun _ => false,Flags.recognize⟩

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def check (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (origin : ExpandedReceipt.Origin)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (raw : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) : Option PairedReceipt.Pair := do
  guard (Entry.native args && Entry.native origin.argv)
  let reached ← ExpandedReceipt.select program.base.route.candidate svc files args
  guard (reached = origin)
  let ordinary ← admit svc origin.argv
  VerifiedRoute.check program target early a lim reference ordinary fs fmt raw wire claim

variable {target : String} {early : Bool} {a : Limit} {lim : Schema.Limits}
    {svc : Startup.Services} {files : BinaryReads J} {args : List String} {origin : ExpandedReceipt.Origin}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {raw : List ClockSites.Reading}
    {wire : ByteArray} {claim : Delivery.Seen} {ans : PairedReceipt.Pair}

theorem check_iff (program : VerifiedRoute.Program pg) :
    check program target early a lim svc files args origin fs fmt raw wire claim = some ans ↔
      Argv.Native args ∧ Argv.Native origin.argv ∧
      ExpandedReceipt.Selected program.base.route.candidate svc files args origin ∧
      ∃ ordinary, admit svc origin.argv = some ordinary ∧
        VerifiedRoute.check program target early a lim reference ordinary fs fmt raw wire claim = some ans := by
  unfold check
  by_cases native : Entry.native args && Entry.native origin.argv
  · obtain ⟨bounds,selectedBounds⟩ := Bool.and_eq_true_iff.mp native
    simp only [guard,native,↓reduceIte,Bind.bind,pure,Option.bind_some,
      (Entry.native_iff _).mp bounds,(Entry.native_iff _).mp selectedBounds,true_and]
    constructor
    · intro ok
      obtain ⟨found,foundEq,rest⟩ := Option.bind_eq_some_iff.mp ok
      by_cases eq : found = origin
      · subst found
        exact ⟨(ExpandedReceipt.select_iff ..).mp foundEq,Option.bind_eq_some_iff.mp (by simpa using rest)⟩
      · simp [eq] at rest
    · rintro ⟨selection,ordinary,admitted,out⟩
      rw [(ExpandedReceipt.select_iff ..).mpr selection]
      simp [admitted,out]
  · have h (first : Argv.Native args) (second : Argv.Native origin.argv) : False :=
      native (Bool.and_eq_true_iff.mpr ⟨(Entry.native_iff _).mpr first,(Entry.native_iff _).mpr second⟩)
    simp [guard,native]
    intro left right
    exact (h left right).elim

/-- The raw selected argv drives both captured launch scripts. The
canonical vector supplies only the already checked worker continuation. -/
theorem delivered (program : VerifiedRoute.Program pg) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : KeyRoute.Feed → σ)
    (accepted : check program target early a lim svc files args origin fs fmt raw wire claim = some ans) :
    ∃ ordinary l p r, ExpandedReceipt.Selected program.base.route.candidate svc files args origin ∧
      normalize origin.argv = some ordinary ∧
      VerifiedRoute.Agreement program digest target early a lim reference ordinary fs fmt raw wire claim ans l p r ∧
      Delivery.seen (Emit.play Emit.good (DiagnosticRoute.launch program.base.route.original
        pg.guarded.image.delivery svc files args fs fmt
        (fun _ _ => ExpandedReceipt.originalBody pin l (PinTransport.oldPacket pin lim l p r)))) = claim ∧
      Delivery.seen (Emit.play Emit.good (FailureRoute.guarded pg.guarded program.base.route.candidate
        svc (reads files) args fs fmt
        (fun _ _ => PublicationRoute.body pg l (ReceiptDetail.packet pin (PinTransport.extend lim) l p r)))) =
        ans.guardedSeen := by
  obtain ⟨_,_,source,ordinary,admitted,verified⟩ := (check_iff program).mp accepted
  obtain ⟨normalized,fields,recognized,clap⟩ := (admit_iff ..).mp admitted
  obtain ⟨l,p,r,agree⟩ := (VerifiedRoute.complete program digest).mp verified
  have ⟨preflight,_,_,oldSeen,_,_,_,_,_,_,_,_,_,guardedAgreement,_,_⟩ := agree
  have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
  have ⟨_,_,selected,ready,printed⟩ :=
    PublicationRoute.start_projection program.base.route (svc := reference) (fun _ h => h) started
  have actual : svc.parseFrom origin.argv = some l.route.val.fields :=
    clap.trans (recognized.symm.trans selected)
  let oldBody := ExpandedReceipt.originalBody pin l (PinTransport.oldPacket pin lim l p r)
  let freshBody := PublicationRoute.body pg l (ReceiptDetail.packet pin (PinTransport.extend lim) l p r)
  have original : DiagnosticRoute.expand program.base.route.original svc.isFile files args =
      .ok (some origin.argv) := by
    rw [DiagnosticRoute.expand,FailureRoute.paired_expansion program.base.route.original program.base.route.candidate]
    exact source.2.2.2
  have originalLaunch := Delivery.launch_expanded pg.guarded.image.delivery _ svc args origin.argv fs fmt
    (fun _ _ => oldBody) original
  have guardedLaunch := Delivery.launch_expanded pg.guarded.image.delivery _ svc args origin.argv fs fmt
    (fun _ _ => freshBody) source.2.2.2
  refine ⟨ordinary,l,p,r,source,normalized,agree,?_,?_⟩
  · rw [DiagnosticRoute.launch,FailureRoute.launch,originalLaunch,actual]
    simp only [Delivery.startup_exact,ready,Except.mapError,printed]
    exact (ExpandedReceipt.original_body _ _ _ _ _ _).trans oldSeen
  · rw [FailureRoute.guarded,guardedLaunch,actual]
    simp only [Delivery.startup_exact,ready,Except.mapError,printed]
    have seen := guardedAgreement.2.2.2.2.2.1
    rw [← seen]
    cases early
    · simp only [IntegratedRoute.delivered,IntegratedRoute.result,Delivery.withHeader,Bool.false_eq_true,
        ↓reduceIte,freshBody,PublicationRoute.body,GuardSites.script_exact pg.guarded.decoded]
      rfl
    · exact (congrArg Delivery.seen (HeaderRoute.continued_trace pg.guarded l
        (RouteEnvelope.erase (ReceiptDetail.packet pin (PinTransport.extend lim) l p r))
        Emit.good rfl)).symm

/-- An ordinary invocation retains its original argv through the rewrite
and file probe. Only the subsequent verification uses the canonical flags. -/
def direct (svc : Startup.Services) (args : List String) : Option (List String) := do
  guard (Entry.native args)
  guard (Argv.rewrite args = args)
  guard (!(Argv.pathToProbe args).any svc.isFile)
  admit svc args

theorem direct_iff (svc : Startup.Services) (args ordinary : List String) :
    direct svc args = some ordinary ↔
      Argv.Native args ∧ Argv.rewrite args = args ∧
      (Argv.pathToProbe args).any svc.isFile = false ∧ admit svc args = some ordinary := by
  unfold direct
  rw [← Entry.native_iff]
  by_cases bounds : Entry.native args = true <;> by_cases rewrite : Argv.rewrite args = args <;>
    cases (Argv.pathToProbe args).any svc.isFile <;>
    simp [guard,bounds,rewrite]

def checkOrdinary (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (raw : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) : Option PairedReceipt.Pair := do
  let ordinary ← direct svc args
  VerifiedRoute.check program target early a lim reference ordinary fs fmt raw wire claim

theorem ordinary_iff (program : VerifiedRoute.Program pg) :
    checkOrdinary program target early a lim svc args fs fmt raw wire claim = some ans ↔
      ∃ ordinary, direct svc args = some ordinary ∧
        VerifiedRoute.check program target early a lim reference ordinary fs fmt raw wire claim = some ans := by
  exact Option.bind_eq_some_iff

theorem direct_start (program : IntegratedRoute.Program pg) {ordinary : List String}
    {l : HeaderRoute.Launch}
    (checked : direct svc args = some ordinary)
    (started : IntegratedRoute.start program early reference ordinary fs fmt = some l) :
    Startup.start svc args fs fmt = some (.ok (l.route.val.fields,l.route.val.cfg,l.header)) ∧
      l.route.val.fields.options.printConfig = early := by
  obtain ⟨_,rewrite,absent,admitted⟩ := (direct_iff ..).mp checked
  obtain ⟨_,_,recognized,parsed⟩ := (admit_iff ..).mp admitted
  have ⟨_,_,selected,ready,printed⟩ :=
    PublicationRoute.start_projection program (svc := reference) (fun _ h => h) started
  have actual : svc.parseFrom args = some l.route.val.fields :=
    parsed.trans (recognized.symm.trans selected)
  exact ⟨by simp [Startup.start,Startup.decode,rewrite,absent,actual,ready,Except.map],printed⟩

/-- Both callers consume the very same unexpanded argv and effective
configuration that entered the canonical verification. -/
theorem ordinary_delivered (program : VerifiedRoute.Program pg) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : KeyRoute.Feed → σ) (files : BinaryReads J)
    (accepted : checkOrdinary program target early a lim svc args fs fmt raw wire claim = some ans) :
    ∃ ordinary l p r, direct svc args = some ordinary ∧
      VerifiedRoute.Agreement program digest target early a lim reference ordinary fs fmt raw wire claim ans l p r ∧
      Delivery.seen (Emit.play Emit.good (DiagnosticRoute.launch program.base.route.original
        pg.guarded.image.delivery svc files args fs fmt
        (fun _ _ => ExpandedReceipt.originalBody pin l (PinTransport.oldPacket pin lim l p r)))) = claim ∧
      Delivery.seen (Emit.play Emit.good (FailureRoute.guarded pg.guarded program.base.route.candidate
        svc (reads files) args fs fmt
        (fun _ _ => PublicationRoute.body pg l (ReceiptDetail.packet pin (PinTransport.extend lim) l p r)))) =
        ans.guardedSeen := by
  obtain ⟨ordinary,admitted,verified⟩ := (ordinary_iff program).mp accepted
  obtain ⟨_,rewrite,noFile,_⟩ := (direct_iff ..).mp admitted
  have absent : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false := by rwa [rewrite]
  obtain ⟨l,p,r,agree⟩ := (VerifiedRoute.complete program digest).mp verified
  have ⟨preflight,_,_,oldSeen,_,_,_,_,_,_,_,_,_,guardedAgreement,_,_⟩ := agree
  have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
  have ⟨actual,printed⟩ := direct_start program.base.route admitted started
  refine ⟨ordinary,l,p,r,admitted,agree,?_,?_⟩
  · rw [DiagnosticRoute.launch,FailureRoute.launch_unexpanded _ _ _ _ _ _ _ _ absent,actual]
    simp only [printed]
    exact (ExpandedReceipt.original_body _ _ _ _ _ _).trans oldSeen
  · rw [FailureRoute.guarded_exact pg.guarded program.base.route.original,
      FailureRoute.launch_unexpanded _ _ _ _ _ _ _ _ absent,actual]
    simp only [printed]
    rw [← guardedAgreement.2.2.2.2.2.1]
    cases early
    · simp only [IntegratedRoute.delivered,IntegratedRoute.result,Delivery.withHeader,Bool.false_eq_true,
        ↓reduceIte,PublicationRoute.body,GuardSites.script_exact pg.guarded.decoded]
      rfl
    · exact (congrArg Delivery.seen (HeaderRoute.continued_trace pg.guarded l
        (RouteEnvelope.erase (ReceiptDetail.packet pin (PinTransport.extend lim) l p r))
        Emit.good rfl)).symm

/-- A configuration refusal on the original vector reaches the same
single diagnostic write on each image and excludes an ordinary receipt. -/
theorem ordinary_config_refusal (program : VerifiedRoute.Program pg) (files : BinaryReads J)
    (io : Emit.Service) (next : Delivery.Continue)
    (rewrite : Argv.rewrite args = args) (absent : (Argv.pathToProbe args).any svc.isFile = false)
    {fields : Startup.Parsed} (parsed : svc.parseFrom args = some fields)
    {error : MatchCLI.Process}
    (failed : Config.startup (Startup.configInput fields.options) fs fmt = .error error) :
    checkOrdinary program target early a lim svc args fs fmt raw wire claim = none ∧
      Delivery.seen (Emit.play io (DiagnosticRoute.launch program.base.route.original
        pg.guarded.image.delivery svc files args fs fmt next)) =
        Delivery.commit false error.code error.err (io .diagnostic error.err) ∧
      Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded program.base.route.candidate
        svc (reads files) args fs fmt next)) =
        Delivery.commit false error.code error.err (io .diagnostic error.err) := by
  have noFile : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false := by rw [rewrite,absent]
  have refusal : Startup.start svc args fs fmt = some (.error error) := by
    simp [Startup.start,Startup.decode,rewrite,absent,parsed,failed,Except.map]
  have same := DiagnosticRoute.paired_launch pg.guarded program.base.route.original
    program.base.route.candidate svc files args fs fmt next
  have seen : Delivery.seen (Emit.play io (DiagnosticRoute.launch program.base.route.original
      pg.guarded.image.delivery svc files args fs fmt next)) =
        Delivery.commit false error.code error.err (io .diagnostic error.err) := by
    rw [DiagnosticRoute.launch,FailureRoute.launch_unexpanded _ _ _ _ _ _ _ _ noFile,refusal]
    exact Delivery.rejection _ _ _
  refine ⟨?_,seen,(congrArg (fun script => Delivery.seen (Emit.play io script)) same).trans seen⟩
  cases checked : checkOrdinary program target early a lim svc args fs fmt raw wire claim with
  | none => rfl
  | some pair =>
    obtain ⟨ordinary,admitted,verified⟩ := (ordinary_iff program).mp checked
    obtain ⟨l,p,preflight,_⟩ := (VerifiedRoute.check_iff program).mp verified
    have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
    have success := (direct_start program.base.route admitted started).1
    rw [refusal] at success
    cases Option.some.inj success

end RegexRel.SourceRelation.Checked.InlineFlags
