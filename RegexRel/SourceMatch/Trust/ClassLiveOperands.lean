module

public import RegexRel.SourceMatch.Trust.ClassLiveSites

/-! A checked class member always lowers and reaches its overlap guard.
The unusable-operand result is a defensive cut. An independently supplied
operand call table can exercise that cut with a real selected member. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveOperands

open ClassUnionBudget (run Frame Refusal)
open ClassUnionStorage (Buffer)
open ClassLiveReceipt (Receipt)
open ClassFramesCore (Pending pending)
open MatchRelB2MirEndpoint (Address defaultAddress)
open NestedParserStorage (ceiling)
open RegexSourceLanguage (Policy ClassItem)
open ParserClassTimeline (Cut classCuts unionCut)
open ParserAllocation (Site)

theorem limited_result (bytes : Nat) (final : Buffer) (frames : List Frame) :
    (ClassLiveSiteCuts.limitMeter bytes final frames).result = .ok () ∨
    ∃ f, (ClassLiveSiteCuts.limitMeter bytes final frames).result = .error (.overlap f) := by
  induction frames with
  | nil => exact Or.inl rfl
  | cons f rest ih =>
    rw [ClassLiveSiteCuts.limitMeter]
    split
    · exact Or.inr ⟨f,rfl⟩
    · exact ih

theorem union_result (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i bytes : Nat) :
    let r := run im defaultAddress policy bytes s i
    r.output.isOk = true ∨ ∃ f, r.output = .error (.overlap f) := by
  obtain ⟨_,_,_,_,_,_,admitted,_⟩ := ClassLive.reference_scan im policy s i
  let original := ClassLive.reference im policy s i
  let items := (ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members
  have all : ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy (ceiling-1))
      Buffer.empty items = ⟨original.meter.accepted,original.meter.retained,.ok ()⟩ := by
    change original.meter = _
    change original.meter.result = .ok () at admitted
    cases record : original.meter with
    | mk pre kept result =>
      rw [record] at admitted
      cases admitted
      rfl
  have bounded := ClassLiveSiteCuts.meter_at im policy _ bytes Buffer.empty items _ _ all
  have modes := limited_result bytes original.meter.retained original.meter.accepted
  have read : (run im defaultAddress policy bytes s i).meter =
      ClassLiveSiteCuts.limitMeter bytes original.meter.retained original.meter.accepted := bounded
  rw [← read] at modes
  rcases modes with okay | ⟨f,short⟩
  · left
    unfold run
    change (Except.isOk (do
      let () ← (run im defaultAddress policy bytes s i).meter.result
      return _)) = true
    rw [okay]
    rfl
  · right
    refine ⟨f,?_⟩
    unfold run
    change (do
      let () ← (run im defaultAddress policy bytes s i).meter.result
      return _) = .error (.overlap f)
    rw [short]
    rfl

theorem unusable_cut_absent (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i j bytes : Nat) :
    .unusableOperand j ∉ classCuts (ClassPublicationTimeline.run im defaultAddress policy bytes s i) i := by
  have modes := union_result im policy s i bytes
  unfold ClassPublicationTimeline.run
  dsimp only
  rcases modes with success | ⟨f,refused⟩
  · cases result : (run im defaultAddress policy bytes s i).output with
    | error fault => simp [result,Except.isOk,Except.toBool] at success
    | ok answer =>
      cases answer with
      | error fault =>
        simp [classCuts,unionCut]
      | ok pair =>
        obtain ⟨rows,stop⟩ := pair
        cases stopped : ClassPublicationTimeline.firstDenial bytes
            (ClassPublicationTimeline.cuts policy.alphabet
              (run im defaultAddress policy bytes s i).meter.retained rows) <;>
          simp [classCuts,unionCut,stopped]
  · rw [refused]
    simp [classCuts,unionCut]

theorem unusable_never_refused (im : ClassAllocation.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i j bytes : Nat) (receipt : Receipt (ParserSites.Result RustParserRecursive.Parsed))
    (ran : ClassLiveSites.run im policy s i bytes = some receipt) :
    receipt.output ≠ .error (.unusableOperand j) := by
  rw [ClassLiveSites.run_exact] at ran
  cases (Option.some.inj ran).symm
  rw [ClassLiveReceipt.follow_find]
  intro blocked
  split at blocked
  · rename_i cut first
    have eq := Except.error.inj blocked
    subst cut
    exact unusable_cut_absent im policy s i j bytes (List.mem_of_find?_eq_some first)
  · contradiction

/-- The adjustable part is the decoded shorthand call program. Raw and
range members retain the same lowering, and publication never sees an
unavailable operand. -/
def lower (im : CharsetMatch.Image mir) (sh : ShorthandRoute.Program)
    (a : Address) (policy : Policy) (entry : ClassAllocationPrefix.Operand) :
    Except ShorthandRoute.CallFault (ClassItem × List Interval) :=
  match entry.1 with
  | .unit (.escaped code) =>
    let literals := match entry.2 with
      | .interval bounds => [bounds]
      | set => RustCharsetAlphabet.encodeClass policy.alphabet set
    let called := CharsetMatch.runShorthand im.ops.program im.norm.program sh policy.alphabet (some a.value) code
    match called with
    | some (.ok incoming) => .ok (entry.1,incoming.getD literals)
    | some (.error fault) => .error fault
    | none => .error (.inl .allocation)
  | _ => ClassAllocationPrefix.lower im a policy entry

theorem lower_exact (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (entry : ClassAllocationPrefix.Operand) :
    lower im im.norm.classes.sh.program a policy entry = ClassAllocationPrefix.lower im a policy entry := by
  obtain ⟨tok,set⟩ := entry
  cases tok with
  | range => rfl
  | unit t =>
    cases t with
    | raw => rfl
    | escaped code =>
      cases set with
      | interval => rfl
      | _ =>
        unfold lower ClassAllocationPrefix.lower
        dsimp only
        unfold CharsetMatch.lower
        dsimp only
        generalize CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
          policy.alphabet (some a.value) code = output
        rcases output with _|(_|_) <;> rfl

def withOperand (im : CharsetMatch.Image mir) (sh : ShorthandRoute.Program) (a : Address)
    (policy : Policy) (start cursor : Nat) (acc : Buffer) (member : ClassEntry.Member)
    (next : Pending → Receipt α) : Receipt α :=
  match lower im sh a policy member.entry with
  | .error _ => .stop (.unusableOperand start)
  | .ok (tok,rows) => next (pending cursor tok acc rows)

theorem normal_operand (im : CharsetMatch.Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (start cursor : Nat) (acc : Buffer) (member : ClassEntry.Member) (next : Pending → Receipt α)
    (read : ClassEntry.select im.norm.classes.sh.esc policy s seen cursor = .commit member) :
    ∃ rows, ClassUnionStorage.ready rows ∧
      withOperand im im.norm.classes.sh.program a policy start cursor acc member next =
        next (pending cursor member.entry.1 acc rows) := by
  have typed := ClassLiveRows.select_typed im.norm.classes.sh.esc policy s seen cursor member read
  obtain ⟨rows,lowered,shape⟩ := ClassScannerStorage.lower_typed im a policy member.entry typed
  exact ⟨rows,shape,by rw [withOperand,lower_exact,lowered]⟩

theorem removed_shorthand (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (start cursor : Nat) (acc : Buffer) (member : ClassEntry.Member)
    (code : Char) (escaped : member.entry.1 = .unit (.escaped code))
    (nonliteral : im.norm.classes.sh.program.table.target code ≠ 15)
    (next : Pending → Receipt α) :
    withOperand im {im.norm.classes.sh.program with arms := []} a policy start cursor acc member next =
      .stop (.unusableOperand start) := by
  unfold withOperand lower
  rw [escaped]
  unfold CharsetMatch.runShorthand
  dsimp only
  rw [ite_eq_right nonliteral]
  rfl

theorem unusable_denied (limits : Site → Nat) (bytes opener : Nat) (next : Unit → Receipt α) :
    ClassLiveReceipt.check limits bytes (.unusableOperand opener) next =
      .stop (.unusableOperand opener) := rfl

end RegexRel.SourceMatch.Trust.ClassLiveOperands
