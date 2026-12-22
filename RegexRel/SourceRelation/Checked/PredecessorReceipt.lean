module

public import RegexRel.SourceRelation.Checked.PredecessorArray

/-! A successful process record certifies every slot touched by the
array walk. Parent order, word order and replay on the original graphs
are derived from the same search run, including after output failure. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PredecessorArray

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store)
open RustSearchWitness (encode ParentWF)
open ReconstructionRoute (Program foundHead)
open RustSearchDriver (Report DriverTrace)
open RustSearchExpand (ObservationSupply)
open RegexAbsenceCertificate (Prepared)
open PairedReceipt (Pair)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {out : Report q}
    {word : List Scalar} {mir : String} {p : Program}

theorem terminal_store (run : DriverTrace profile cap deadline clock before next out)
    (found : out.reason = .found word) :
    ParentWF out.after.store ∧ out.after.store.nodes.length ≤ cap := by
  induction run with
  | found ready _ _ _ => exact ⟨ready.ready.parents,ready.ready.store.nodesFit⟩
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

def Precise (p : Program) (cap : Nat) (out : Report q) : Prop :=
  ∀ w, out.reason = .found w →
    let store := out.after.store
    ∃ z, trace p.reconstruct store = some z ∧
      z.slots.head? = some (foundHead store) ∧ z.slots.getLast? = some 0 ∧
      z.slots.Pairwise (· > ·) ∧
      (∀ i ∈ z.slots, i < store.nodes.length ∧ i < cap) ∧
      z.letters.toList = w ∧ z.slots.length = w.length + 1 ∧ z.slots.length ≤ cap ∧
      ∀ room, extract p store room =
        if (encode w).utf8ByteSize ≤ room then some (some (encode w).toUTF8) else none

theorem precise (decoded : ReconstructionRoute.decode mir = some p)
    (run : DriverTrace profile cap deadline clock before next out) : Precise p cap out := by
  intro w found
  obtain ⟨parents,capacity⟩ := terminal_store run found
  let store := out.after.store
  have reached := (ReconstructionRoute.found_at run found).2.2.2
  have eq : (trace p.reconstruct store).map (·.letters.toList) = some w := by
    rw [(ReconstructionRoute.decode_iff.mp decoded).2]
    exact (exact_word Reconstruct.canonical store _ _ #[]).trans reached
  obtain ⟨z,ran,same⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨first,valid,length,fit⟩ := trace_size _ _ ran
  obtain ⟨desc,_,last⟩ := ordered _ store parents _ _ _ ran
  dsimp only
  refine ⟨z,ran,first,last,desc,fun i member => ⟨valid i member,(valid i member).trans_le capacity⟩,
    same,?_,?_,fun room => ?_⟩
  · rw [← same,Array.length_toList,length]
  · exact length ▸ Nat.succ_le_of_lt (fit.trans_le capacity)
  · rw [extract_exact]
    exact WitnessBytes.found_bytes_iff decoded run found room

theorem observed {image : Image} {b : Prepared} {events : List Clock.Event} {r : Observed.Run b}
    (worker : decode mir = some image) (decoded : ReconstructionRoute.decode mir = some p)
    (inspected : Observed.inspect image b cap deadline events = some r) :
    Precise p cap r.timed.worker := by
  obtain ⟨_,_,_,_,executed,checked⟩ := Observed.inspect_exact worker inspected
  have positive : 0 < cap := (RelationEvidence.check_sound checked).1
  obtain ⟨reply,_,ran,_,_,_,_,run⟩ :=
    Worker.terminates (worker_refines worker b.query) b.profile cap deadline
      (cap * RustSearchResources.fanout b.query) r.timed.trace.clock positive (Nat.le_refl _)
  have same : reply = r.timed.worker := Option.some.inj (ran.symm.trans executed)
  exact same ▸ precise decoded run

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : RecordCommand.Input} {a : BudgetedHeaders.Limit} {obs : Delivery.Seen} {ans : Pair}

def Backed (x : RecordCommand.Input) (ans : Pair) : Prop :=
  ∃ file rows l plan s, x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
    PinTransport.replay pg x.lim l plan rows file = some s ∧
    let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l plan s
    let cap := l.route.val.cfg.cap.toNat
    Precise program.base.base.path cap s.timed.worker ∧
    validate program.base.base.original program.base.base.path plan.graphs cap s.timed.worker =
      some (.ok pk.result.reply) ∧
    (∀ w tag, (pk.result.reply.witness = some (encode w) ∧ pk.result.reply.relation = some tag) ↔
      ans.detail.phase = .found w (some tag)) ∧
    ReportLanguages.Returned program.base x.lim ans l plan s

theorem healthy (ok : StreamRecord.healthy program x a = some (obs,ans)) :
    Backed program x ans := by
  obtain ⟨rows,clock,valid⟩ := (StreamEmission.healthy_iff program).mp ok
  obtain ⟨_,_,file,l,plan,s,present,_,src,_,_,_,_,languages,proof⟩ :=
    CommandReceipt.report_sound program (fun _ => (0 : Nat)) valid
  have price := ((IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp proof.agreement.start)).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price src
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have seen := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  have exactPath := observed pg.guarded.image.pipeline.base.worker program.base.base.reconstruction seen
  refine ⟨file,rows,l,plan,s,((ClockWire.read_iff ..).mp clock).2.1,present,src,exactPath,
    ?_,?_,languages⟩
  · rw [validate_exact]
    exact languages.witnessBytes.2
  · intro w t
    exact (languages.findings.witness w t).trans
      (((languages.findings.decision (.found w t)).symm).trans Decisions.classify_iff)

theorem restore {n : InterruptedProcess.Native}
    (ok : StreamEmission.expand program help x a = some (n,ans)) :
    Backed program x ans ∧ ∃ partialReport, StreamRecord.check program help x a =
      some (.main partialReport (.report (StreamEmission.clip x.native.out.size ans))) := by
  obtain ⟨k,t,s,o,d,complete,made⟩ := (StreamEmission.expand_iff program help).mp ok
  obtain ⟨_,size,_,_,_,other,_,eq⟩ := StreamEmission.identifies program help made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (complete.symm.trans other))
  have whole : StreamRecord.healthy program x a = some (s,ans) :=
    ((StreamEmission.full_iff program help).mp complete).2.1
  have actual := StreamEmission.accepted program help made
  rw [eq,size] at actual
  exact ⟨healthy program whole,o,actual⟩

end RegexRel.SourceRelation.Checked.PredecessorArray
