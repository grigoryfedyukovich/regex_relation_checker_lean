module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDrivePlan14

/-! Expose the requested Boolean relation on definitive runs.
    Overlap asks for a common word. Emptiness, inclusion and
    equivalence ask whether there is no counterexample. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDecision14

open RustSearchMachine (Profile Query)
open NativeUseSearchLanguage14 (Holds language holds_iff)
open NativeUseSearchDrive14 (Context Report Stop)
open NativeUseSearchVerdict14 (Decides)
open SourceRelation.Checked.CapturedKeys14 (Image)

def overlap : Query → Bool
  | .product .overlap _ _ => true
  | _ => false

def Relation (query : Query) (profile : Profile query) : Prop :=
  if overlap query then (language query profile).Nonempty else Holds query profile

def answer (query : Query) : Stop → Option Bool
  | .exhausted => some (!overlap query)
  | .found _ => some (overlap query)
  | .timeoutHead _ | .timeoutExpansion _ | .stateLimit _ => none

theorem answer_correct {query : Query} {profile : Profile query} {report : Report}
    (definitive : Decides profile report) :
    ∃ bit, answer query report.reason = some bit ∧ (bit = true ↔ Relation query profile) := by
  cases stop : report.reason with
  | exhausted =>
    have holds : Holds query profile := by simpa [Decides,stop] using definitive
    have empty := (holds_iff query profile).mp holds
    exact ⟨!overlap query,by simp [answer],by cases bit : overlap query <;>
      simp [Relation,bit,holds,empty]⟩
  | found text =>
    obtain ⟨word,_,member,_,_⟩ := show ∃ word, text = RustSearchWitness.encode word ∧
        word ∈ language query profile ∧
        (∀ candidate ∈ language query profile, RustSearchOrder.Shortlex word candidate) ∧
        RustSearchWitness.decode text = word by simpa [Decides,stop] using definitive
    have nonempty : (language query profile).Nonempty := ⟨word,member⟩
    have fails : ¬Holds query profile := by
      intro supposed
      rw [(holds_iff query profile).mp supposed] at member
      exact member
    exact ⟨overlap query,by simp [answer],by cases bit : overlap query <;>
      simp [Relation,bit,nonempty,fails]⟩
  | timeoutHead _ | timeoutExpansion _ | stateLimit _ =>
    simp [Decides,stop] at definitive

def decideRelation {query : Query} {rows : List String} (ctx : Context query rows)
    (initial : NativeParserStore14.Arena) (layout : NativeUseSearchInit14.Layout)
    (views : NativeUseSearchStart14.Views query) (cap : Nat) : Option Bool := do
  let report ← NativeUseSearchDrive14.run ctx initial layout views cap
  answer query report.reason

theorem decide_correct {bytes manifest keyRows rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image keyRows) {query : Query} {ctx : Context query rows} {cap deadline wordMax : Nat}
    {arena : NativeParserStore14.Arena} {initial : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query}
    {world : NativeUseSearchDrive14.Cursor → RustSearchInit.State query → Prop}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (layout : NativeUseSearchDrivePlan14.LayoutProof ctx cap deadline world)
    (startAt : NativeUseSearchStart14.At arena.u query views)
    (initSpace : ∀ key, RustSearchMachine.start query ctx.scan.profile = some key →
      NativeUseSearchInit14.Geometry keys.program arena.u initial key)
    (startsWorld : ∀ s before, NativeUseSearchInit14.run ctx.scan.program ctx.scan.service
      arena.u initial query ctx.scan.profile views = some s →
      RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before →
      world ⟨NativeJointScoped14.replace arena s,[initial.source.base],0⟩ before)
    (enough : NativeUseSearchFullCover14.capacity query ≤ cap)
    (arithmetic : RustSearchRegionComplete.ArithmeticFits cap (RustSearchResources.fanout query) wordMax)
    (timely : ∀ i < cap*(RustSearchResources.fanout query+1), ctx.scan.clock i < deadline) :
    ∃ bit, decideRelation ctx arena initial views cap = some bit ∧ (bit = true ↔ Relation query ctx.scan.profile) := by
  obtain ⟨physical,ran,correct⟩ := NativeUseSearchDrivePlan14.decides_with_layout im keys advance program
    layout startAt initSpace startsWorld enough arithmetic timely
  obtain ⟨bit,read,agrees⟩ := answer_correct correct
  exact ⟨bit,by simp [decideRelation,ran,read],agrees⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchDecision14
