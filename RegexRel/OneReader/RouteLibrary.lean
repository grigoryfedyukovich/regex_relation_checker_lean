import RegexRel.OneReader.RouteChildren

/-! A concrete witness for the scoped external contracts used by the
refusal proofs. Its operation names have the external census subtype.
The callback for formatting Alphabet still enters the registry. -/
namespace RegexRel.OneReader.RefusalFit
open ClosedRegistry ClosedImage ValueMemory
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

private def primitive (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match name,args with
  | "<str as ToOwned>::to_owned",[.str t] => some (.str t,s)
  | "<std::string::String as Clone>::clone",[.ref i path] => (sub (s i) path).map (·,s)
  | "Duration::as_millis",[.ref i []] => some (s i,s)
  | "<u128 as Default>::default",[] => some (.nat 0,s)
  | "@drop",[.ref _ _,_] => some (.node "()" [],s)
  | _,_ => none

def libraryWitness (base : Services) (img : Array String) (address : Nat) (journal : Bool) :
    Services where
  tag ctx name :=
    match ctx with
    | .direct "NfaBuildError::message" | .direct "build_refusal_report" =>
      match name with
      | "StateLimit" => 0
      | "Timeout" => 1
      | "DepthLimit" => 2
      | _ => base.tag ctx name
    | _ => base.tag ctx name
  constant ctx name :=
    match ctx with
    | .direct "assumptions" =>
      if name == layoutName ReportAssumptions.boxType "ALIGN" then some (.nat 8)
      else if name == layoutName ReportAssumptions.boxType "SIZE" then some (.nat 144)
      else base.constant ctx name
    | _ => base.constant ctx name
  external ctx n vs s :=
    match ctx with
    | .direct "assumptions" =>
      if assumptionOutsideNames.contains n.val then
        (ReportAssumptions.world img address).call n.val vs s
      else if n.val == "@drop" then some (.node "()" [],if journal then s.set 91 (.node "Drop" vs) else s)
      else base.external ctx n vs s
    | .direct "unsupported_report" | .direct "build_refusal_report" | .direct "base_report"
    | .direct "<Timings as Default>::default" =>
      primitive n.val vs s <|> base.external ctx n vs s
    | _ => base.external ctx n vs s

theorem witness_laws (pin img : Array String) (fuel : Nat) (base : Services)
    (plan : Option OperandPlan) (address : Nat) (journal : Bool) :
    ReportE3 ⟨pin,img,fuel,libraryWitness base img address journal,plan⟩ address journal := by
  constructor
  · intro ctx t s law
    rcases law with rfl|rfl|rfl <;> rfl
  · intro s t read
    change ((sub (s 3) [1]).map (·,s) <|> _) = some (.str t,s)
    rw [read]
    rfl
  · intro ctx s i n law haveVal
    rcases law with rfl|rfl <;> change some (s i,s) = _ <;> rw [haveVal]
  · intro s; rfl
  · intro ctx s i path v law _
    rcases law with rfl|rfl <;> rfl
  · intro ctx k law
    rcases law with rfl|rfl <;> cases k <;> rfl
  · rfl
  · rfl
  · intro n mem vs s
    have ext := (nested_external (List.all_eq_true.mp assumption_names_e3 n mem)).1
    simp [Services.world,callService,libraryWitness,ext,mem]
  · intro c s _
    rfl

theorem witness_available (pin img : Array String) (fuel : Nat) (base : Services)
    (plan : Option OperandPlan) (journal : Bool) :
    ∃ e : Services, ReportE3 ⟨pin,img,fuel,e,plan⟩ 8 journal ∧ AllocationFit 8 :=
  ⟨_,witness_laws pin img fuel base plan 8 journal,⟨by decide,by decide,by decide⟩⟩

end RegexRel.OneReader.RefusalFit

namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RouteLanguage RefusalFit
open MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

/-- Instantiate the report contracts with explicit operations and an
aligned nonzero value-level allocation token. This does not impose a
physical address on the Rust allocator. -/
theorem ranked_match_library {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (children : descendantsGate pin img = true) (alphabet : alphabetGate img = true)
    (parseCheck : ParseFit.parseFrameCheck pin = true)
    (selected : refusalGate pin img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (time : SourceMatch.Public.Time)
    (extra : Nat) (width : ∀ i, time.measured.parsingMs + time.measured.buildMs +
      clock time.worker i + time.measured.validationMs < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img time.worker cfg (nativeRuntime cfg) nativeOpaque time.measured.parsingMs
        time.measured.buildMs time.measured.validationMs s pattern input obs ∧
      ValueMatchDecision cfg pattern input time obs ∧
      ∀ (k d : Nat) (api : Services) (journal : Bool),
        let services := libraryWitness api img 8 journal
        let operands := matchPlan cfg form budget
        let base := Invocation.membership ⟨pin,img,fuel+(29+k),services,some operands⟩
          (4+d) s pattern input (form.packet cfg)
        let w := matchReference img cfg form time budget
        let a := base.withRoom operands.ranks w
        a.accept cli candidate = true ∧
        (ParseFit.ChildrenOn a w cfg form → a.laterCalls w → a.Agrees w MatchCheckedEntry.observe obs) := by
  obtain ⟨budget,fuel,obs,spec,decision,applyRun⟩ := ranked_match_children pin cli candidate
    ready checked gate typed children alphabet parseCheck selected texts scope pattern input member
    subjectMember form s time extra width
  refine ⟨budget,fuel,obs,spec,decision,?_⟩
  intro k d api journal services operands base w a
  obtain ⟨accepted,agree⟩ := applyRun k d services
  exact ⟨accepted,agree 8 journal
    (witness_laws pin img (fuel+(29+k)) api (some operands) 8 journal)
    ⟨by decide,by decide,by decide⟩⟩

end RegexRel.OneReader.ClosedRegistry
