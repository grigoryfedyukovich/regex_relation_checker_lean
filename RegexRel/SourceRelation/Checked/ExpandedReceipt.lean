module

public import RegexRel.SourceRelation.Checked.VerifiedRoute
public import RegexRel.SourceRelation.Checked.DiagnosticRoute

/-! Bind the paired evidence reader to the selected benchmark path,
its raw bytes and precisely the replacement vector given to Clap. The
filesystem, Clap, configuration and clock observations are inputs. The
paired verifier uses complete write receipts on both command images. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ExpandedReceipt

open SourceMatch RelationEvidence
open DiagnosticRoute (BinaryReads reads expand)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)

structure Origin where
  path : String
  bytes : ByteArray
  argv : List String
  deriving DecidableEq

def select (p : FailureRoute.Program cli) (svc : Startup.Services)
    (fs : BinaryReads J) (args : List String) : Option Origin := do
  let rewritten := Argv.rewrite args
  let path ← FailureRoute.path p.code rewritten
  guard (svc.isFile path)
  let .ok bytes := fs.readBytes path | none
  let .ok (some argv) := FailureRoute.selectedFile p.code
    (reads {fs with readBytes := fun _ => .ok bytes}) rewritten path | none
  return ⟨path,bytes,argv⟩

def Selected (p : FailureRoute.Program cli) (svc : Startup.Services)
    (fs : BinaryReads J) (args : List String) (origin : Origin) : Prop :=
  Argv.pathToProbe (Argv.rewrite args) = some origin.path ∧
  svc.isFile origin.path = true ∧
  fs.readBytes origin.path = .ok origin.bytes ∧
  expand p svc.isFile fs args = .ok (some origin.argv)

theorem select_iff (p : FailureRoute.Program cli) (svc : Startup.Services)
    (fs : BinaryReads J) (args : List String) (origin : Origin) :
    select p svc fs args = some origin ↔ Selected p svc fs args origin := by
  obtain ⟨file,data,argv⟩ := origin
  unfold select Selected expand FailureRoute.expand
  simp only [FailureRoute.path_exact p]
  cases chosen : Argv.pathToProbe (Argv.rewrite args) with
  | none => simp
  | some path =>
    cases present : svc.isFile path with
    | false => simp [guard,present]
    | true =>
      cases load : fs.readBytes path with
      | error e =>
        simp [guard,present,load,FailureRoute.selectedFile,reads,DiagnosticRoute.text]
      | ok bytes =>
        let constant : BinaryReads J := {fs with readBytes := fun _ => .ok bytes}
        have same : FailureRoute.selectedFile p.code (reads constant) (Argv.rewrite args) path =
            FailureRoute.selectedFile p.code (reads fs) (Argv.rewrite args) path := by
          simp only [FailureRoute.selectedFile,reads,constant,load]
        change ((do
          guard (svc.isFile path)
          let .ok data := fs.readBytes path | none
          let .ok (some argv) := FailureRoute.selectedFile p.code
            (reads {fs with readBytes := fun _ => .ok data}) (Argv.rewrite args) path | none
          return Origin.mk path data argv) = some (Origin.mk file data argv)) ↔ _
        simp only [guard,present,↓reduceIte,Bind.bind,load]
        change (match FailureRoute.selectedFile p.code (reads constant) (Argv.rewrite args) path with
          | .ok (some argv) => some (Origin.mk path bytes argv)
          | _ => none) = some (Origin.mk file data argv) ↔ _
        rw [same]
        cases out : FailureRoute.selectedFile p.code (reads fs) (Argv.rewrite args) path with
        | error e => simp
        | ok value =>
          cases value with
          | none => simp
          | some reached =>
            simp [Origin.mk.injEq]
            intro samePath
            subst file
            simp [present,load]

theorem raw_tokens {p : FailureRoute.Program cli} {svc : Startup.Services}
    {fs : BinaryReads J} {args : List String} {origin : Origin}
    (h : Selected p svc fs args origin) :
    ∃ contents tokens, origin.bytes = contents.toUTF8 ∧
      FailureRoute.tokenize p.code (FailureRoute.strip p.code contents) = .ok tokens ∧
      tokens ≠ [] ∧ origin.argv = (Argv.rewrite args).dropLast ++ tokens := by
  obtain ⟨path,contents,tokens,chosen,_,read,tok,nonempty,argv⟩ :=
    (DiagnosticRoute.replaced p svc.isFile fs args origin.argv).mp h.2.2.2
  have replace := Option.some.inj (chosen.symm.trans h.1)
  subst path
  exact ⟨contents,tokens,Except.ok.inj (h.2.2.1.symm.trans read),tok,nonempty,argv⟩

theorem paired_selection (before : FailureRoute.Program cli) (after : FailureRoute.Program guarded)
    (svc : Startup.Services) (fs : BinaryReads J) (args : List String) :
    select before svc fs args = select after svc fs args := by
  simp only [select,before.exactCode,after.exactCode]

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def check (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (origin : Origin) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (wire : ByteArray)
    (claim : Delivery.Seen) : Option PairedReceipt.Pair := do
  guard (Entry.native args)
  let reached ← select program.base.route.candidate svc files args
  guard (reached = origin)
  VerifiedRoute.check program target early a lim (PublicationRoute.afterExpansion svc)
    reached.argv fs fmt raw wire claim

variable {target : String} {early : Bool} {a : Limit} {lim : Schema.Limits}
    {svc : Startup.Services} {files : BinaryReads J} {args : List String} {origin : Origin}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {raw : List ClockSites.Reading}
    {wire : ByteArray} {claim : Delivery.Seen} {ans : PairedReceipt.Pair}

theorem check_iff (program : VerifiedRoute.Program pg) :
    check program target early a lim svc files args origin fs fmt raw wire claim = some ans ↔
      Argv.Native args ∧ Selected program.base.route.candidate svc files args origin ∧
      VerifiedRoute.check program target early a lim (PublicationRoute.afterExpansion svc)
        origin.argv fs fmt raw wire claim = some ans := by
  unfold check
  by_cases h : Argv.Native args
  · have native := (Entry.native_iff _).mpr h
    simp only [guard,native,↓reduceIte,pure,Bind.bind,Option.bind_some,h,true_and]
    constructor
    · intro ok
      obtain ⟨found,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
      by_cases equal : found = origin
      · subst found
        have result : VerifiedRoute.check program target early a lim (PublicationRoute.afterExpansion svc)
            origin.argv fs fmt raw wire claim = some ans := by simpa using ok
        exact ⟨(select_iff ..).mp selected,result⟩
      · simp [equal] at ok
    · rintro ⟨source,verified⟩
      rw [(select_iff ..).mpr source]
      simp [verified]
  · have no : Entry.native args = false := Bool.eq_false_iff.mpr fun y => h ((Entry.native_iff _).mp y)
    simp [guard,no,h]

variable {σ : Type} [BEq σ] [LawfulBEq σ]

theorem complete (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a lim svc files args origin fs fmt raw wire claim = some ans ↔
      Argv.Native args ∧ Selected program.base.route.candidate svc files args origin ∧
      ∃ l p r, VerifiedRoute.Agreement program digest target early a lim
        (PublicationRoute.afterExpansion svc) origin.argv fs fmt raw wire claim ans l p r := by
  rw [check_iff,VerifiedRoute.complete program digest]

theorem expansion_excludes_receipt (program : VerifiedRoute.Program pg)
    (bad : ∀ argv, expand program.base.route.candidate svc.isFile files args ≠ .ok (some argv)) :
    check program target early a lim svc files args origin fs fmt raw wire claim = none := by
  cases h : check program target early a lim svc files args origin fs fmt raw wire claim with
  | none => rfl
  | some other => exact (bad origin.argv ((check_iff program).mp h).2.1.2.2.2).elim

theorem different_origin (program : VerifiedRoute.Program pg)
    (different : select program.base.route.candidate svc files args ≠ some origin) :
    check program target early a lim svc files args origin fs fmt raw wire claim = none := by
  cases h : check program target early a lim svc files args origin fs fmt raw wire claim with
  | none => rfl
  | some other => exact (different ((select_iff ..).mpr ((check_iff program).mp h).2.1)).elim

theorem config_excludes_receipt (program : VerifiedRoute.Program pg)
    (clap : HeaderRoute.Clap svc origin.argv) {fields : Startup.Parsed}
    (actual : svc.parseFrom origin.argv = some fields) {error : MatchCLI.Process}
    (refused : Config.startup (Startup.configInput fields.options) fs fmt = .error error) :
    check program target early a lim svc files args origin fs fmt raw wire claim = none := by
  cases seen : check program target early a lim svc files args origin fs fmt raw wire claim with
  | none => rfl
  | some result =>
    obtain ⟨_,_,verified⟩ := (check_iff program).mp seen
    obtain ⟨l,p,preflight,_⟩ := (VerifiedRoute.check_iff program).mp verified
    have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
    obtain ⟨_,_,selected,ready,_⟩ := PublicationRoute.start_projection program.base.route clap started
    cases Option.some.inj (selected.symm.trans actual)
    rw [refused] at ready
    contradiction

def originalBody (pin : Canonical.Capture) (l : HeaderRoute.Launch) (packet : CommandTrace.Packet) :
    Emit.Script :=
  let ctx := GuardedProcess.config pin l.route (RouteEnvelope.erase packet)
  Publication.script ctx.options packet.result.reply packet.frame

theorem original_body (delivery : Delivery.Program cli) (early : Bool) (l : HeaderRoute.Launch)
    (p : MeteredRoute.Price) (s : Observed.Run p.graphs) (lim : Schema.Limits) :
    let packet := PinTransport.oldPacket pin lim l p s
    Delivery.seen (Emit.play Emit.good (Delivery.withHeader delivery early l.header
      (fun _ => originalBody pin l packet))) = IntegratedRoute.result early l Emit.good packet := by
  dsimp only
  cases early
  · rfl
  · rw [Delivery.header_return _ _ _ _ rfl]
    rfl

theorem original_publication (program : IntegratedRoute.Program pg)
    (source : Selected program.candidate svc files args origin)
    (clap : HeaderRoute.Clap svc origin.argv) {l : HeaderRoute.Launch} (p : MeteredRoute.Price)
    (s : Observed.Run p.graphs)
    (started : IntegratedRoute.start program early (PublicationRoute.afterExpansion svc) origin.argv fs fmt =
      some l) :
    let packet := PinTransport.oldPacket pin lim l p s
    Delivery.seen (Emit.play Emit.good (DiagnosticRoute.launch program.original pg.guarded.image.delivery
      svc files args fs fmt (fun _ _ => originalBody pin l packet))) =
      IntegratedRoute.result early l Emit.good packet := by
  obtain ⟨_,_,selected,ready,printed⟩ := PublicationRoute.start_projection program clap started
  have exp : expand program.original svc.isFile files args = .ok (some origin.argv) := by
    rw [expand,FailureRoute.paired_expansion program.original program.candidate]
    exact source.2.2.2
  dsimp only
  rw [DiagnosticRoute.launch,FailureRoute.launch,Delivery.launch_expanded _ _ _ _ _ _ _ _ exp,selected]
  simp only [Delivery.startup_exact,ready,Except.mapError,printed]
  exact original_body _ _ _ _ _ _

/-- One selected file and one local replay determine both observable CLI
results. The same expanded vector is also the input to the verified
command and direct dispatch in the paired agreement. -/
theorem delivered (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    (clap : HeaderRoute.Clap svc origin.argv)
    (accepted : check program target early a lim svc files args origin fs fmt raw wire claim = some ans) :
    ∃ l p r, Selected program.base.route.candidate svc files args origin ∧
      VerifiedRoute.Agreement program digest target early a lim
        (PublicationRoute.afterExpansion svc) origin.argv fs fmt raw wire claim ans l p r ∧
      Delivery.seen (Emit.play Emit.good (DiagnosticRoute.launch program.base.route.original
        pg.guarded.image.delivery svc files args fs fmt
        (fun _ _ => originalBody pin l (PinTransport.oldPacket pin lim l p r)))) = claim ∧
      Delivery.seen (Emit.play Emit.good (FailureRoute.guarded pg.guarded program.base.route.candidate
        svc (reads files) args fs fmt
        (fun _ _ => PublicationRoute.body pg l (ReceiptDetail.packet pin (PinTransport.extend lim) l p r)))) =
        ans.guardedSeen := by
  obtain ⟨_,source,l,p,r,agree⟩ := (complete program digest).mp accepted
  have ⟨preflight,_,_,oldSeen,_,_,_,_,_,_,_,_,_,guardedAgreement,_,_⟩ := agree
  have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
  have replacement := (PublicationRoute.expanded_args_iff ..).mpr source.2.2.2
  have originalSeen := original_publication (lim := lim) program.base.route source clap p r started
  have guardedSeen := PublicationRoute.publication program.base.route replacement clap started
    (io := Emit.good) (pk := ReceiptDetail.packet pin (PinTransport.extend lim) l p r) (fun _ => rfl)
  exact ⟨l,p,r,source,agree,originalSeen.trans oldSeen,guardedSeen.trans guardedAgreement.2.2.2.2.2.1⟩

end RegexRel.SourceRelation.Checked.ExpandedReceipt
