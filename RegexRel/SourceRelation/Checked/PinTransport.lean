module

public import RegexRel.SourceRelation.Checked.CheckedExecution
public import RegexRel.RelationEvidence.WireBoundary

/-! Portable evidence across the two recorded command images. The source identifier
changes length and the decimal encoding of the CLI identifier changes too.
The reader checks the old file before forming a new header. The body, clock
and observations of the FIFO prefix are unchanged. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PinTransport

open SourceMatch RelationEvidence
open MeteredRoute (Price)
open HeaderRoute (Launch)
open RouteEnvelope (env)
open BudgetedHeaders (Ran)
open CommandTrace (Packet)

set_option maxHeartbeats 900000
set_option maxRecDepth 16384

/-- Width of decimal tokens used to encode individual header bytes. -/
def width (n : Nat) := if n < 10 then 2 else if n < 100 then 3 else 4

theorem digit_width (n : Nat) (h : n < 10) : (Wire.text n.repr).length = 1 := by
  rw [Nat.repr_of_lt h]
  have digit : n.digitChar.val.toNat = 48 + n := Nat.toNat_digitChar_of_lt_ten h
  have single : n.digitChar.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (by
    change n.digitChar.val.toNat ≤ 127
    omega)
  rw [Wire.text,String.toUTF8_eq_toByteArray,String.toByteArray_singleton,
    List.utf8Encode_singleton,String.utf8EncodeChar_eq_singleton single]
  rfl

theorem token_width (n : Nat) (h : n < 1000) : (Wire.nat n).length = width n := by
  have core := congrArg List.length (WireBoundary.nat_bytes n [])
  simp only [List.append_nil,List.length_append,List.length_cons,List.length_nil] at core
  rw [core]
  by_cases d : n < 10
  · rw [digit_width n d, width, ite_eq_left d]
  rw [Nat.repr_eq_repr_append_repr (by omega),WireBoundary.text_append,List.length_append,
    digit_width (n % 10) (by omega),width,ite_eq_right d]
  by_cases e : n < 100
  · rw [digit_width (n / 10) (by omega),ite_eq_left e]
  rw [Nat.repr_eq_repr_append_repr (by omega),WireBoundary.text_append,List.length_append,
    digit_width (n / 10 / 10) (by omega),digit_width (n / 10 % 10) (by omega),ite_eq_right e]

def stringCost (s : String) :=
  width (Wire.text s).length + ((Wire.text s).map (fun b => width b.toNat)).sum

theorem string_cost (s : String) (h : (Wire.text s).length < 1000) :
    (Wire.string s).length = stringCost s := by
  unfold stringCost Wire.string Wire.many
  rw [List.length_append,token_width _ h]
  congr 1
  generalize Wire.text s = bs
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have bound : x.toNat < 1000 := Nat.lt_trans x.toNat_lt (by decide)
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,token_width _ bound,ih]

/-- The original source and CLI identifiers cost 128 and 204 bytes.
The candidate identifiers cost 205 and 205 bytes. The library is shared. -/
theorem identifiers :
    (Wire.string PinDelta.pins.source).length + (Wire.string PinDelta.pins.cliMir).length =
    (Wire.string PinDelta.previous.source).length + (Wire.string PinDelta.previous.cliMir).length + 78 := by
  rw [string_cost _ (by decide +kernel),string_cost _ (by decide +kernel),
    string_cost _ (by decide +kernel),string_cost _ (by decide +kernel)]
  decide +kernel

def extend (lim : Schema.Limits) : Schema.Limits := {lim with bytes := lim.bytes + 78}

def prior (lim : Schema.Limits) : SourceDelivery.Authority :=
  ⟨1,PinDelta.previous,lim⟩

abbrev earlier (lim : Schema.Limits) (l : Launch) :=
  SourceDelivery.evidence (prior lim) l.route.val

abbrev later (lim : Schema.Limits) (l : Launch) :=
  SourceDelivery.evidence (PinDelta.authority (extend lim)) l.route.val

theorem header (h : Schema.Header) :
    (Wire.header {h with pins := PinDelta.pins}).length =
    (Wire.header {h with pins := PinDelta.previous}).length + 78 := by
  have hpin := identifiers
  have lib : PinDelta.pins.libraryMir = PinDelta.previous.libraryMir := rfl
  simp only [Wire.header,List.length_append,lib]
  omega

theorem encoding {q : RustSearchMachine.Query} (i : Input q) (l : Launch)
    (lim : Schema.Limits) (rows : List Row) :
    (Wire.encode (expected (later lim l) i).header rows).length =
    (Wire.encode (expected (earlier lim l) i).header rows).length + 78 := by
  have step := header (expected (earlier lim l) i).header
  change (Wire.header (expected (later lim l) i).header).length =
    (Wire.header (expected (earlier lim l) i).header).length + 78 at step
  simp only [Wire.encode,List.length_append,step]
  omega

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {l : Launch} {p : Price} {lim : Schema.Limits} {raw : List ClockSites.Reading}
  {file : ByteArray} {fee : OutputStorage.Fees}

abbrev oldFile (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :=
  BudgetedOutput.bytes (env pin l.route) (earlier lim l) p.graphs s

abbrev newFile (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :=
  BudgetedOutput.bytes (env pin l.route) (later lim l) p.graphs s

theorem size (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :
    (newFile pin lim l p s).size = (oldFile pin lim l p s).size + 78 := by
  simp only [BudgetedOutput.bytes,ByteArray.size,List.size_toArray]
  apply encoding

theorem distinct (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :
    newFile pin lim l p s ≠ oldFile pin lim l p s := by
  intro eq
  have h := size pin lim l p s
  rw [eq] at h
  omega

theorem fits_iff (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :
    BudgetedOutput.Fits (env pin l.route) (later lim l) p.graphs s ↔
    BudgetedOutput.Fits (env pin l.route) (earlier lim l) p.graphs s := by
  change (s.rows.length ≤ lim.records ∧ (newFile pin lim l p s).size ≤ lim.bytes + 78) ↔
    s.rows.length ≤ lim.records ∧ (oldFile pin lim l p s).size ≤ lim.bytes
  rw [size,Nat.add_le_add_iff_right]

def replay (pg : CheckedReceipts.Program pin) (lim : Schema.Limits) (l : Launch) (p : Price)
    (raw : List ClockSites.Reading) (file : ByteArray) : Option (Observed.Run p.graphs) := do
  let base := env pin l.route
  let c := earlier lim l
  let ev ← ClockSites.decodeEvents pg.guarded.image.clock c.request base.options.json raw
  RouteEnvelope.recover base c p.graphs ev file


set_option maxHeartbeats 105000
variable {s : Observed.Run p.graphs}

abbrev oldPacket (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch) (p : Price)
    (s : Observed.Run p.graphs) :=
  CommandTrace.packet (env pin l.route) (earlier lim l) p.graphs s

theorem forward (plan : MeteredRoute.quote pg l fee = some p)
    (ok : replay pg lim l p raw file = some s) :
    file = oldFile pin lim l p s ∧
    ReceiptDetail.replay pg (extend lim) l p raw (newFile pin lim l p s) = some s ∧
    CommandTrace.run (env pin l.route) pg.guarded.image NativeStorage.policy (earlier lim l)
      raw = some (oldPacket pin lim l p s) := by
  obtain ⟨events,clock,got⟩ := Option.bind_eq_some_iff.mp ok
  change RouteEnvelope.recover (env pin l.route) (earlier lim l) p.graphs events file = some s at got
  obtain ⟨ran,done,fit,wire⟩ := RouteEnvelope.recover_sound pg.guarded.image got
  have planned := (MeteredRoute.quote_iff.mp plan).1
  refine ⟨wire,?_,?_⟩
  · apply Option.bind_eq_some_iff.mpr
    refine ⟨events,clock,?_⟩
    unfold newFile later
    have pay := (fits_iff pin lim l p s).mpr fit
    exact RouteEnvelope.recover_complete (ctx := env pin l.route)
      (pg := pg.guarded.image) (p := NativeStorage.policy) (c := later lim l)
      (s := s) (q := p.input) (b := p.graphs) (events := events) rfl planned ran done pay
  · apply Option.bind_eq_some_iff.mpr
    refine ⟨events,clock,?_⟩
    apply CommandTrace.produce_iff.mpr
    exact ⟨p.input,p.graphs,s,planned,ran,done,fit,rfl⟩

theorem backward (plan : MeteredRoute.quote pg l fee = some p)
    (ok : ReceiptDetail.replay pg (extend lim) l p raw file = some s) :
    file = newFile pin lim l p s ∧ replay pg lim l p raw (oldFile pin lim l p s) = some s := by
  obtain ⟨events,clock,got⟩ := Option.bind_eq_some_iff.mp ok
  change RouteEnvelope.recover (env pin l.route) (later lim l) p.graphs events file = some s at got
  obtain ⟨ran,done,fit,wire⟩ := RouteEnvelope.recover_sound pg.guarded.image got
  refine ⟨wire,?_⟩
  apply Option.bind_eq_some_iff.mpr
  refine ⟨events,clock,?_⟩
  exact RouteEnvelope.recover_complete (ctx := env pin l.route) (p := NativeStorage.policy)
    (q := p.input) (s := s) (b := p.graphs) (events := events)
    (pg := pg.guarded.image) (c := earlier lim l)
    rfl (MeteredRoute.quote_iff.mp plan).1 ran done ((fits_iff pin lim l p s).mp fit)

theorem replay_iff (plan : MeteredRoute.quote pg l fee = some p) :
    replay pg lim l p raw file = some s ↔ file = oldFile pin lim l p s ∧
    ReceiptDetail.replay pg (extend lim) l p raw (newFile pin lim l p s) = some s := by
  constructor
  · intro ok
    obtain ⟨bytes,accepted,_⟩ := forward plan ok
    exact ⟨bytes,accepted⟩
  · rintro ⟨rfl,ok⟩
    exact (backward plan ok).2

theorem guarded_iff (plan : MeteredRoute.quote pg l fee = some p) :
    ReceiptDetail.replay pg (extend lim) l p raw file = some s ↔
    file = newFile pin lim l p s ∧ replay pg lim l p raw (oldFile pin lim l p s) = some s := by
  refine ⟨backward plan,?_⟩
  rintro ⟨rfl,ok⟩
  exact (forward plan ok).2.1

/-- Both operations parse the local transcript. They never invoke a producer. -/
def upgrade (pg : CheckedReceipts.Program pin) (lim : Schema.Limits) (l : Launch) (p : Price)
    (raw : List ClockSites.Reading) (file : ByteArray) :=
  (replay pg lim l p raw file).map (newFile pin lim l p)

def restore (pg : CheckedReceipts.Program pin) (lim : Schema.Limits) (l : Launch) (p : Price)
    (raw : List ClockSites.Reading) (file : ByteArray) :=
  (ReceiptDetail.replay pg (extend lim) l p raw file).map (oldFile pin lim l p)

theorem roundtrip (plan : MeteredRoute.quote pg l fee = some p) {other : ByteArray} :
    upgrade pg lim l p raw file = some other ↔ restore pg lim l p raw other = some file := by
  constructor
  · intro ok
    obtain ⟨s,src,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨same,moved⟩ := (replay_iff plan).mp src
    exact Option.map_eq_some_iff.mpr ⟨s,moved,same.symm⟩
  · intro ok
    obtain ⟨s,src,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨same,moved⟩ := backward plan src
    exact Option.map_eq_some_iff.mpr ⟨s,moved,same.symm⟩

theorem exact_growth (plan : MeteredRoute.quote pg l fee = some p) {other : ByteArray}
    (ok : upgrade pg lim l p raw file = some other) :
    other.size = file.size + 78 ∧ file.size ≤ lim.bytes ∧ other.size ≤ (extend lim).bytes := by
  obtain ⟨s,src,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,_,ran⟩ := forward plan src
  obtain ⟨ev,_,made⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨q,b,t,_,_,_,fit,eq⟩ := CommandTrace.produce_iff.mp made
  have byts := congrArg CommandTrace.Packet.file eq
  have small : (oldFile pin lim l p s).size ≤ lim.bytes := by
    change oldFile pin lim l p s = _ at byts
    rw [byts]
    exact fit.2
  rw [size]
  exact ⟨rfl,small,Nat.add_le_add_right small _⟩

theorem reject_stale (plan : MeteredRoute.quote pg l fee = some p)
    (ok : replay pg lim l p raw file = some s) :
    ReceiptDetail.replay pg (extend lim) l p raw file = none := by
  cases h : ReceiptDetail.replay pg (extend lim) l p raw file with
  | none => rfl
  | some other =>
    obtain ⟨same,again⟩ := backward plan h
    have one := (forward plan ok).2.2
    have two := (forward plan again).2.2
    have old := congrArg CommandTrace.Packet.file (Option.some.inj (one.symm.trans two))
    apply False.elim
    apply distinct pin lim l p other
    exact same.symm.trans ((forward plan ok).1.trans old)

end RegexRel.SourceRelation.Checked.PinTransport
