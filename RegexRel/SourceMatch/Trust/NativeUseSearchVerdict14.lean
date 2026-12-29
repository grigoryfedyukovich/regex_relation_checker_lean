module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDrive14
public import RegexRel.SourceMatch.Trust.NativeUseSearchFullCover14

/-! Interpret the native driver receipt under its byte-level trace.
    A witness is serialized from the shortlex minimum. Exhaustion
    proves that the tested language has no witness. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchVerdict14

open NativeUseSearchDrive14 (Context Cursor Matches Report Trace)
open NativeUseSearchLanguage14 (Correct Holds language)
open NativeUseSearchFullCover14 (capacity cover cover_checked cover_length)
open RustSearchMachine (Profile Query)
open RustSearchResources (Definitive fanout)
open RustSearchRegionComplete (ArithmeticFits)

def Decides {query : Query} (profile : Profile query) (report : Report) : Prop :=
  match report.reason with
  | .exhausted => Holds query profile
  | .found text => ∃ word, text = RustSearchWitness.encode word ∧ word ∈ language query profile ∧
      (∀ candidate ∈ language query profile, RustSearchOrder.Shortlex word candidate) ∧
      RustSearchWitness.decode text = word
  | .timeoutHead _ | .timeoutExpansion _ | .stateLimit _ => False

theorem transfer {query : Query} {profile : Profile query} {physical : Report}
    {logical : RustSearchDriver.Report query}
    (same : Matches physical.reason logical.reason) (correct : Correct profile logical) :
    Decides profile physical := by
  cases typed : logical.reason with
  | exhausted =>
    cases native : physical.reason <;> simp_all [Matches,Correct,Decides]
  | found word =>
    obtain ⟨member,least⟩ : word ∈ language query profile ∧
        (∀ other ∈ language query profile, RustSearchOrder.Shortlex word other) := by
      simpa [Correct,typed] using correct
    cases native : physical.reason with
    | found text =>
      have written : text = RustSearchWitness.encode word := by simpa [Matches,native,typed] using same
      rw [Decides,native]
      exact ⟨word,written,member,least,written.symm ▸ (RustSearchWitness.encode_decode_witness word).1⟩
    | exhausted | timeoutHead _ | timeoutExpansion _ | stateLimit _ =>
      simp [Matches,native,typed] at same
  | timeoutHead _ | timeoutExpansion _ _ | stateLimit _ _ =>
    simp [Correct,typed] at correct

theorem run_correct {query : Query} {rows : List String} {ctx : Context query rows}
    {cap deadline wordMax : Nat} {arena : NativeParserStore14.Arena}
    {layout : NativeUseSearchInit14.Layout} {views : NativeUseSearchStart14.Views query}
    {s : NativeDomainOwners14.State} {before : RustSearchInit.State query}
    {physical : Report} {logical : RustSearchDriver.Report query}
    (enough : capacity query ≤ cap) (arithmetic : ArithmeticFits cap (fanout query) wordMax)
    (timely : ∀ i < cap*(fanout query+1), ctx.scan.clock i < deadline)
    (started : NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query
      ctx.scan.profile views = some s)
    (typed : RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before)
    (trace : Trace ctx cap deadline cap
      ⟨NativeJointScoped14.replace arena s,[layout.source.base],0⟩ before physical logical) :
    NativeUseSearchDrive14.run ctx arena layout views cap = some physical ∧
      Decides ctx.scan.profile physical := by
  have checked := cover_checked query ctx.scan.profile
  have included := (cover_length query).trans_le enough
  have coverSpec := (RustSearchRegion.checkCover_iff ctx.scan.profile (cover query)).mp checked
  have positive := (List.length_pos_of_mem coverSpec.deadMember).trans_le included
  obtain ⟨native,abstract,agrees⟩ := NativeUseSearchDrive14.run_refines positive started typed trace
  obtain ⟨reference,ran,correct⟩ :=
    NativeUseSearchFullCover14.run_correct ctx.scan.profile cap deadline wordMax ctx.scan.clock enough arithmetic timely
  have same := Option.some.inj (ran.symm.trans abstract)
  exact ⟨native,transfer agrees (same ▸ correct)⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchVerdict14
