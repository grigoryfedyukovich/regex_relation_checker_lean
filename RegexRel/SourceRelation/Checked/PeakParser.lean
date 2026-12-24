module

public import RegexRel.SourceRelation.Checked.RelationOperands

/-! Storage local to the reservations in the decoded parser journal. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open ClassUnionStorage (Buffer ready)
open ClassUnionBudget (Frame makeFrame)
open ClassAllocationPrefix (Operand)
open MatchRelB2MirEndpoint (Address defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy ClassItem)
open ParserClassTimeline (Cut)
open MatchRelC1NfaResource (requestCeiling)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

/-- Highest aggregate request during a class union or publication.
This includes the raw accumulator, member and replacement allocations,
the endpoints, and the overlap of old and new publication buffers. -/
def classScratchBound : Nat := 2^38

private theorem classFrameBound (tok : ClassItem) (before : Buffer) (incoming : List Interval)
    (old : ready before.rows) (fresh : ready incoming) (capacity : before.capacity ≤ 2^33) :
    (makeFrame tok before incoming).after.capacity ≤ 2^33 ∧
    (makeFrame tok before incoming).liveBytes ≤ classScratchBound := by
  have slots := (ClassUnionStorage.union_width old fresh).1
  have incomingRows := MatchRelA3Charset.normalized_interval_count incoming fresh.1 fresh.2
  have operands := ClassLiveSlots.operand_bound tok incoming.length
  have endpoints := ClassLiveSlots.endpoint_bound tok
  refine ⟨slots,?_⟩
  change 8 * before.capacity + 8 * ClassUnionBudget.operandCapacity tok incoming.length +
    8 * ClassUnionBudget.endpointSlots tok + 8 * (before.rows.length + incoming.length) ≤
      classScratchBound
  unfold classScratchBound
  omega

private theorem classMeterBound (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (items : List Operand) (initial : Buffer) (old : ready initial.rows)
    (capacity : initial.capacity ≤ 2^33) (typed : ∀ item ∈ items, ClassScannerStorage.Typed policy item) :
    let meter := ClassUnionBudget.meter (ClassUnionBudget.step im a policy budget) initial items
    meter.retained.capacity ≤ 2^33 ∧
    (∀ f ∈ meter.accepted, f.liveBytes ≤ classScratchBound) ∧
    ∀ f, meter.result = .error (.overlap f) → f.liveBytes ≤ classScratchBound := by
  induction items generalizing initial with
  | nil => exact ⟨capacity, by simp [ClassUnionBudget.meter], by simp [ClassUnionBudget.meter]⟩
  | cons item items ih =>
    obtain ⟨incoming,lowered,fresh⟩ :=
      ClassScannerStorage.lower_typed im.base.base a policy item (typed item List.mem_cons_self)
    let frame := makeFrame item.1 initial incoming
    have prepared : ClassUnionBudget.prepare im a policy initial item = .ok frame := by
      simp [ClassUnionBudget.prepare,lowered,Bind.bind,Except.bind,Pure.pure,Except.pure,frame]
    obtain ⟨_,_,layout,_,shape⟩ := ClassUnionBudget.slot_layout initial item.1 incoming old fresh
    obtain ⟨next,live⟩ := classFrameBound item.1 initial incoming old fresh capacity
    have nextTyped : ∀ entry ∈ items, ClassScannerStorage.Typed policy entry :=
      fun entry inTail => typed entry (List.mem_cons_of_mem _ inTail)
    have fits : ¬ 2^63 ≤ frame.after.bytes := Nat.not_le.mpr layout
    simp only [ClassUnionBudget.meter,ClassUnionBudget.step,prepared,Except.mapError,Bind.bind,
      Except.bind,ite_eq_right fits]
    by_cases denied : budget < frame.liveBytes
    · rw [ite_eq_left denied]
      change initial.capacity ≤ 2^33 ∧ (∀ f ∈ ([] : List Frame), _) ∧
        ∀ f : Frame, Except.error (.overlap frame) = (Except.error (.overlap f) :
          Except ClassUnionBudget.Refusal Unit) → _
      refine ⟨capacity, by simp, ?_⟩
      intro f same
      cases same
      exact live
    · simp only [denied,ite_false,Pure.pure,Except.pure]
      obtain ⟨capacity',paid,refusal⟩ := ih frame.after shape next nextTyped
      refine ⟨capacity',?_,refusal⟩
      intro f mem
      rcases List.mem_cons.mp mem with same | later
      · simpa only [same] using live
      · exact paid f later

theorem class_run_bound (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) :
    let meter := (ClassUnionBudget.run im a policy budget s i).meter
    meter.retained.capacity ≤ 2^33 ∧
    (∀ f ∈ meter.accepted, f.liveBytes ≤ classScratchBound) ∧
    ∀ f, meter.result = .error (.overlap f) → f.liveBytes ≤ classScratchBound :=
  classMeterBound im a policy budget _ Buffer.empty ClassUnionStorage.ready_empty
    (by decide) (ClassScannerStorage.entries_typed _ _ _ _ _)

private theorem unionResultOverlap (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) {f : Frame}
    (denied : (ClassUnionBudget.run im a policy budget s i).output = .error (.overlap f)) :
    (ClassUnionBudget.run im a policy budget s i).meter.result = .error (.overlap f) := by
  change ((ClassUnionBudget.run im a policy budget s i).meter.result >>=
    fun _ => Except.ok _) = _ at denied
  cases status : (ClassUnionBudget.run im a policy budget s i).meter.result with
  | error failure =>
    simp only [status,Bind.bind,Except.bind] at denied
    exact congrArg Except.error (Except.error.inj denied)
  | ok value => simp only [status,Bind.bind,Except.bind] at denied; contradiction

theorem classClosingBound (policy : Policy) (raw : Buffer) (rows : List Interval)
    (capacity : raw.capacity ≤ 2^33) (shape : ready rows)
    (cut : ClassPublicationTimeline.Cut)
    (visit : cut ∈ ClassPublicationTimeline.cuts policy.alphabet raw rows) :
    cut.bytes ≤ classScratchBound := by
  have length := MatchRelA3Charset.normalized_interval_count rows shape.1 shape.2
  have domain : ClassPublicationTimeline.domainSlots policy.alphabet ≤ 2 := by
    cases policy.alphabet <;> decide
  have bound := ClassPublicationTimeline.cut_bound _ _ _ cut visit
  unfold classScratchBound
  omega

/-- Bytes simultaneously visible to a reservation. Grammar storage outside
the site and syntax retained by the caller are carried separately. -/
def parserCutBytes : Cut → Nat
  | .parser ⟨.cursorCollect,slots⟩ => 2 * 16 * requestCeiling 4 slots
  | .parser ⟨.alternateSeed,slots⟩ => 2 * 48 * requestCeiling 4 slots
  | .parser ⟨.concatPush,slots⟩ => 2 * 48 * requestCeiling 4 slots
  | .parser ⟨.alternatePush,slots⟩ => 2 * 48 * requestCeiling 4 slots
  | .parser ⟨.repeatBox,_⟩ => 48
  | .union _ _ _ simultaneous => simultaneous
  | .close _ cut => cut.bytes
  | .unusableOperand _ => 0

theorem classCuts_le (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) (cut : Cut)
    (visit : cut ∈ ParserClassTimeline.classCuts
      (ClassPublicationTimeline.run im a policy budget s i) i) :
    parserCutBytes cut ≤ classScratchBound := by
  let measured := ClassUnionBudget.run im a policy budget s i
  obtain ⟨capacity,every,overlap⟩ := class_run_bound im a policy budget s i
  change measured.meter.retained.capacity ≤ _ at capacity
  change ∀ f ∈ measured.meter.accepted, _ at every
  unfold ClassPublicationTimeline.run at visit
  change cut ∈ ParserClassTimeline.classCuts
    (match measured.output with
      | .error fault => ⟨measured,[],.error (.union fault)⟩
      | .ok (.error fault) => ⟨measured,[],.ok (.error fault)⟩
      | .ok (.ok (rows,stop)) =>
        let trace := ClassPublicationTimeline.cuts policy.alphabet measured.meter.retained rows
        let out := match ClassPublicationTimeline.firstDenial budget trace with
          | some cut => .error (.closing cut)
          | none => .ok (.ok (ClassPublicationStorage.published rows,stop))
        ⟨measured,trace,out⟩) i at visit
  have fromUnion (op : Cut) (mem : op ∈ measured.meter.accepted.map (ParserClassTimeline.unionCut i)) :
      parserCutBytes op ≤ classScratchBound := by
    obtain ⟨f,seen,rfl⟩ := List.mem_map.mp mem
    exact every f seen
  cases returned : measured.output with
  | error fault =>
    cases fault with
    | operand e | layout e =>
      simp only [returned,ParserClassTimeline.classCuts,List.mem_append,List.mem_singleton] at visit
      rcases visit with union | rfl
      · exact fromUnion cut union
      · exact Nat.zero_le _
    | overlap f =>
      simp only [returned,ParserClassTimeline.classCuts,List.mem_append,List.mem_singleton] at visit
      rcases visit with union | rfl
      · exact fromUnion cut union
      · exact overlap f (unionResultOverlap im a policy budget s i returned)
  | ok answer =>
    cases answer with
    | error fault =>
      simp only [returned,ParserClassTimeline.classCuts,List.map_nil,List.append_nil] at visit
      exact fromUnion cut visit
    | ok result =>
      obtain ⟨rows,stop⟩ := result
      have readyRows :=
        (ClassUnionBudget.run_published im a policy budget s i stop rows returned).1
      simp only [returned] at visit
      cases checked : ClassPublicationTimeline.firstDenial budget
        (ClassPublicationTimeline.cuts policy.alphabet measured.meter.retained rows) <;>
        simp only [checked,ParserClassTimeline.classCuts,List.mem_append] at visit <;>
        rcases visit with union | closing
      all_goals first | exact fromUnion cut union |
        (obtain ⟨op,seen,rfl⟩ := List.mem_map.mp closing
         exact classClosingBound policy measured.meter.retained rows capacity readyRows op seen)

private theorem classCuts_noParser (receipt : ClassPublicationTimeline.Receipt)
    (i : Nat) (site : ParserAllocation.Cut) :
    Cut.parser site ∉ ParserClassTimeline.classCuts receipt i := by
  unfold ParserClassTimeline.classCuts
  simp only [List.mem_append,List.mem_map,ParserClassTimeline.unionCut,reduceCtorEq,
    and_false,exists_false, false_or]
  split <;> simp

private theorem sameParserCut (c : SiteMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (site : ParserAllocation.Cut) (before after : Nat)
    (visit : Cut.parser site ∈ SiteMatch.reference c before cfg text width) :
    Cut.parser site ∈ SiteMatch.reference c after cfg text width := by
  unfold SiteMatch.reference ParserClassTimeline.cuts at visit ⊢
  rcases List.mem_cons.mp visit with head | tail
  · exact List.mem_cons.mpr (.inl head)
  · obtain ⟨ev,em,seen⟩ := List.mem_flatMap.mp tail
    apply List.mem_cons.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨ev,em,?_⟩
    unfold ParserClassTimeline.eventCuts at seen ⊢
    split at seen
    · exact (classCuts_noParser _ _ _ seen).elim
    · exact seen

private theorem relationReferenceAdmitted (c : SiteMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    (SiteMatch.reference c Relation42.classBytes cfg text width).find?
      (ParserClassTimeline.denied (Relation42.parserSlots text) Relation42.classBytes) = none := by
  obtain ⟨out,returned,_⟩ := Relation42.parser_returned c cfg text width
  have exactRun := Live.enter_exact c (Relation42.parserSlots text) Relation42.classBytes cfg text width
  rw [JournalMatch.observed] at exactRun
  cases first : (SiteMatch.reference c Relation42.classBytes cfg text width).find?
      (ParserClassTimeline.denied (Relation42.parserSlots text) Relation42.classBytes) with
  | none => rfl
  | some cut =>
    rw [ClassLiveReceipt.follow_refusal _ _ _ first] at exactRun
    simp only [Live.Step.erase,returned,Journal.Receipt.erase,Except.mapError] at exactRun
    have mismatch := congrArg ClassLiveReceipt.Receipt.output exactRun
    contradiction

theorem referenceParserSlots (c : SiteMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (budget : Nat) (site : ParserAllocation.Cut)
    (visit : Cut.parser site ∈ SiteMatch.reference c budget cfg text width) :
    site.slots ≤ Relation42.parserSlots text site.site := by
  have original := sameParserCut c cfg text width site budget Relation42.classBytes visit
  have allowed := List.find?_eq_none.mp (relationReferenceAdmitted c cfg text width) _ original
  simpa [ParserClassTimeline.denied] using allowed

private theorem follow_admitted_sublist (deny : Cut → Bool) (events : List Cut) (value : α)
    (cut : Cut) (visit : cut ∈ (ClassLiveReceipt.follow deny events (.pure value)).admitted) :
    cut ∈ events := by
  rw [ClassLiveReceipt.follow_find] at visit
  split at visit
  · exact List.takeWhile_subset _ visit
  · simpa [ClassLiveReceipt.Receipt.prepend,ClassLiveReceipt.Receipt.pure] using visit

theorem liveParserReference (c : SiteMatch.Certificate files) (limits : ParserAllocation.Site → Nat)
    (budget : Nat) (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) (cut : Cut)
    (actual : cut ∈ (Live.enter c limits budget cfg text).journal.admitted) :
    cut ∈ SiteMatch.reference c budget cfg text width := by
  have erased := Live.enter_exact c limits budget cfg text width
  rw [JournalMatch.observed] at erased
  have admitted := congrArg ClassLiveReceipt.Receipt.admitted erased
  change (Live.enter c limits budget cfg text).journal.admitted = _ at admitted
  rw [admitted] at actual
  exact follow_admitted_sublist _ _ _ cut actual

/-- At a grammar allocation the old and new expression buffers can overlap.
The decoded cursor and repeat-box allocation strides fit this allowance too. -/
def parserRequestBound (bytes : Nat) : Nat :=
  2 * 48 * requestCeiling 4 (6 * (bytes + 1) + 1)

theorem referenceCutBytes_le (c : SiteMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (budget : Nat) (cut : Cut)
    (visit : cut ∈ SiteMatch.reference c budget cfg text width) :
    parserCutBytes cut ≤ max (parserRequestBound text.utf8ByteSize) classScratchBound := by
  have grammar {site : ParserAllocation.Cut} (entered : cut = .parser site) :
      parserCutBytes cut ≤ parserRequestBound text.utf8ByteSize := by
    subst cut
    have slots := referenceParserSlots c cfg text width budget site visit
    change site.slots ≤ 6 * (text.utf8ByteSize + 1) + 1 at slots
    have grow : requestCeiling 4 site.slots ≤ requestCeiling 4 (6 * (text.utf8ByteSize + 1) + 1) :=
      max_le_max le_rfl (max_le_max slots (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right slots _)))
    have minimum : 4 ≤ requestCeiling 4 (6 * (text.utf8ByteSize + 1) + 1) := Nat.le_max_left _ _
    rcases site with ⟨kind, slots⟩
    cases kind <;> simp only [parserCutBytes,parserRequestBound] at * <;> omega
  have classRequest (noParser : ∀ site : ParserAllocation.Cut, cut ≠ .parser site) :
      parserCutBytes cut ≤ classScratchBound := by
    unfold SiteMatch.reference ParserClassTimeline.cuts at visit
    rcases List.mem_cons.mp visit with head | tail
    · exact (noParser _ head).elim
    · obtain ⟨ev,_,seen⟩ := List.mem_flatMap.mp tail
      unfold ParserClassTimeline.eventCuts at seen
      split at seen
      · exact classCuts_le _ _ _ _ _ _ _ seen
      · obtain ⟨op,_,same⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp seen)
        exact (noParser _ same.symm).elim
  cases cut <;> first
  | exact (grammar rfl).trans (Nat.le_max_left _ _)
  | exact (classRequest (fun _ h => by cases h)).trans (Nat.le_max_right _ _)

theorem liveParserCutBytes_le (c : SiteMatch.Certificate files) (limits : ParserAllocation.Site → Nat)
    (budget : Nat) (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) (cut : Cut)
    (actual : cut ∈ (Live.enter c limits budget cfg text).journal.admitted) :
    parserCutBytes cut ≤ max (parserRequestBound text.utf8ByteSize) classScratchBound :=
  referenceCutBytes_le c cfg text width budget cut (liveParserReference c limits budget cfg text width cut actual)

end RegexRel.SourceRelation.Checked.Peak
