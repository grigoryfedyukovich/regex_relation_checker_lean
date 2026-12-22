module

public import RegexRel.SourceRelation.Checked.StreamProjection

/-! Recover both header lengths from the same checked parser and snapshot.
The selection vector may have been expanded from a benchmark and need not
equal the canonical argument list used by analysis. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamEmission

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open CommandDispatch (service)
open InterruptedProcess (Native)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open WritePair (previousIO guardedIO)
open StreamRecord (healthy gate header check)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}
  {es : List Reading} {k t : Nat}

abbrev start (x : Input) (io : Emit.Service) :=
  CommandStart.run program.base.base.route (service x.probe projection) x.files x.args
    x.config.files.service (x.config.files.format ConfigSnapshot.display) io

abbrev receipt (x : Input) (a : Limit) (es : List Reading) (io : Emit.Service) :=
  CommandReceipt.check program x.target a x.lim (service x.probe projection) x.files x.args
    x.config.files.service (x.config.files.format ConfigSnapshot.display) io es x.wire

abbrev preflight (x : Input) (a : Limit) (early : Bool) (ordinary : List String) :=
  CharsetRelation.preflight program x.target early a InlineFlags.reference ordinary
    x.config.files.service (x.config.files.format ConfigSnapshot.display)

def limited (x : Input) (k : Nat) : Emit.Service :=
  StreamLimit.service k (header program x).size

variable {ordinary : List String} {early : Bool} {l : Launch} {p : Price}

theorem split_start (ok : start program x Emit.good = some (.proceed ordinary early)) :
    (∀ j, (header program x).size ≤ j →
      start program x (limited program x j) = some (.proceed ordinary early)) ∧
    (∀ j, j < (header program x).size →
      start program x (limited program x j) =
        some (.stop .header ⟨.abort .otherWrite,(header program x).extract 0 j,.empty⟩)) := by
  obtain ⟨na,v,f,cfg,h,sel,bounds,norm,typed,actual,config,print,_⟩ :=
    (CommandStart.proceed_iff program.base.base.route).mp ok
  obtain ⟨parsed,rq,read,_,_,same⟩ := (CommandStart.normalize_iff ..).mp norm
  obtain rfl := Option.some.inj (same.symm.trans typed)
  have hh := StreamRecord.selected_header program x v parsed sel read
  simp only [config] at hh
  constructor
  · intro j le
    refine (CommandStart.proceed_iff program.base.base.route).mpr
      ⟨na,v,_,cfg,h,sel,bounds,norm,typed,actual,config,print,fun on => ?_⟩
    change parsed.options.printConfig = early at print
    simp only [print,on,↓reduceIte] at hh
    rw [hh] at le
    change (StreamLimit.send j h).fault = none
    rw [(StreamLimit.delivered ..).mpr le]
    rfl
  · intro j lt
    refine (CommandStart.run_iff program.base.base.route).mpr
      ⟨na,.inr ⟨v,sel,(CommandStart.selected_iff _).mpr
        ⟨bounds,ordinary,_,norm,typed,actual,?_⟩⟩⟩
    cases flag : parsed.options.printConfig with
    | false => simp [hh,flag] at lt
    | true =>
      simp only [flag,↓reduceIte] at hh
      rw [hh] at lt
      have fault := (StreamLimit.failed (b := h) (room := j) (why := .otherWrite) (n := j)).mpr
        ⟨lt,rfl,rfl⟩
      simp only [CommandStart.afterConfig,config,↓reduceIte,limited,StreamLimit.service,
        fault,hh]

theorem launch_header (ok : start program x Emit.good = some (.proceed ordinary early))
    (made : preflight program x a early ordinary = some (l,p)) :
    header program x = head early l := by
  obtain ⟨_,v,f,cfg,h,sel,_,norm,typed,_,config,print,_⟩ :=
    (CommandStart.proceed_iff program.base.base.route).mp ok
  obtain ⟨parsed,rq,read,_,_,same⟩ := (CommandStart.normalize_iff ..).mp norm
  obtain rfl := Option.some.inj (same.symm.trans typed)
  have hh := StreamRecord.selected_header program x v parsed sel read
  change parsed.options.printConfig = early at print
  simp only [config,print] at hh
  cases early with
  | false => exact hh
  | true =>
    have ready := (VerifiedRoute.preflight_iff program.base).mp
      ((CharsetRelation.preflight_exact program).symm.trans made)
    have started := ((IntegratedRoute.preflight_iff program.base.base.route).mp ready).2.1
    obtain ⟨_,entry,_,loaded,_⟩ := HeaderRoute.start_iff.mp
      ((IntegratedRoute.header_start program.base.base.route).mp started)
    have recognized := ((Entry.read_iff pg.guarded.image.loaded _ _ _).mp entry).2.2.2
    have eq := Option.some.inj (typed.symm.trans recognized)
    rw [← eq] at loaded
    have e := (Prod.mk.inj (Except.ok.inj (config.symm.trans loaded))).2
    exact hh.trans e

theorem healthy_iff :
    healthy program x a = some (obs,ans) ↔
      ∃ rows, ClockWire.read x.clock = some rows ∧
        receipt program x a rows Emit.good obs = some (.report ans) := by
  constructor
  · intro run
    unfold healthy at run
    obtain ⟨rows,clock,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨s,out⟩,read,ok⟩ := Option.bind_eq_some_iff.mp run
    cases out with
    | stopped => contradiction
    | report b =>
      change some (s,b) = some (obs,ans) at ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨rows,clock,(CommandTranscript.recover_iff program).mp read⟩
  · rintro ⟨rows,clock,run⟩
    have actual := (CommandTranscript.recover_iff program).mpr run
    simp only [healthy,clock,Bind.bind,Option.bind_some,actual]
    rfl

theorem healthy_shape (ok : healthy program x a = some (obs,ans)) :
    ∃ code b c, obs = ⟨.exit code,header program x ++ b,.empty⟩ ∧
      ans.guardedSeen = ⟨.exit code,header program x ++ c,.empty⟩ := by
  obtain ⟨_,_,recvd⟩ := (healthy_iff program).mp ok
  obtain ⟨_,_,flag,_,started,_,device⟩ := (CommandReceipt.report_iff program).mp recvd
  obtain ⟨u,q,prep,_,_,s,_,orig,guarded⟩ := (InterruptedProcess.device_iff program).mp device
  rw [launch_header program started prep,← orig,← guarded]
  obtain ⟨first,second⟩ := frames pin x.lim flag u q s Emit.good
  exact ⟨_,_,_,first.trans (uninterrupted ..),second.trans (uninterrupted ..)⟩

theorem paid_report (ok : receipt program x a es Emit.good obs = some (.report ans))
    (paid : (header program x).size ≤ k) :
    receipt program x a es (limited program x k) (truncate k obs) = some (.report (clip k ans)) := by
  obtain ⟨abi,v,flag,file,started,wire,device⟩ := (CommandReceipt.report_iff program).mp ok
  obtain ⟨u,q,prep,_,cost,s,replay,orig,guarded⟩ := (InterruptedProcess.device_iff program).mp device
  have hh := launch_header program started prep
  have yes := (split_start program started).1 k paid
  rw [hh] at paid
  obtain ⟨one,two⟩ := pair_projection pin x.lim flag u q s k paid
  refine (CommandReceipt.report_iff program).mpr ⟨abi,v,flag,file,yes,wire,
    (InterruptedProcess.device_iff program).mpr ⟨u,q,prep,?_,cost,s,replay,?_,?_⟩⟩
  · intro flagOn
    rw [flagOn] at paid
    change u.header.size ≤ k at paid
    change (StreamLimit.send k u.header).fault = none
    rw [(StreamLimit.delivered ..).mpr paid]
    rfl
  · rw [limited,hh,← orig]
    exact one
  · rw [limited,hh,← guarded]
    exact two

end RegexRel.SourceRelation.Checked.StreamEmission
