import RegexRel.OneReader.ValueReachedRegistry
import RegexRel.OneReader.ValueTypedLayout

/-! The invocation-specific relation alone does not prove that a chosen
frame is a captured callee. This additional gate binds each direct
forward Automata method to the exact relocated pinned body start and the
actual type-retaining compilation of its signature and complete body.
Callback-bearing library wrappers are deliberately not direct frames:
their first-party callback sequence needs separate verification.
The gate also does not establish the callee ABI/finish adapter. -/
namespace RegexRel.OneReader.ValueMemory
open LinkedBodies (Capture)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def directFrameStarts : List (String × Nat) := [
  ("<Alphabet as Clone>::clone", 32513),
  ("<Alphabet as PartialEq>::eq", 33053),
  ("<CharSet as Clone>::clone", 29194),
  ("<Config as Clone>::clone", 33210),
  ("<FrontendError as Into<AnalyzeError>>::into", 5910),
  ("<FrontendErrorKind as PartialEq>::eq", 52975),
  ("<Self as RelationBackend>::analyze_binary", 7044),
  ("<Self as RelationBackend>::analyze_empty", 7093),
  ("<State as Default>::default", 51103),
  ("<SubsetKey as Clone>::clone", 6058),
  ("<Timings as Default>::default", 65289),
  ("<Verdict as PartialEq>::eq", 64098),
  ("<analysis::ProductKey as Clone>::clone", 5920),
  ("<dyn RelationBackend as RelationBackend>::analyze_binary_expr", 6557),
  ("<dyn RelationBackend as RelationBackend>::analyze_empty_expr", 6576),
  ("<dyn RelationBackend as RelationBackend>::match_input", 6592),
  ("<dyn RelationBackend as RelationBackend>::name", 7015),
  ("<dyn RelationBackend as RelationBackend>::orientation", 6485),
  ("<dyn RelationBackend as RelationBackend>::orientation_selection", 6499),
  ("<dyn RelationBackend as RelationBackend>::version", 7030),
  ("<dyn RelationBackend as RelationBackend>::witness_order", 6509),
  ("Alphabet::scalar_intervals", 33110),
  ("CharSet::any", 29880),
  ("CharSet::ascii_digits", 29704),
  ("CharSet::ascii_space", 29807),
  ("CharSet::ascii_word", 29716),
  ("CharSet::clipped", 30701),
  ("CharSet::complement", 30663),
  ("CharSet::contains", 29951),
  ("CharSet::empty", 29407),
  ("CharSet::from_interval", 29484),
  ("CharSet::from_u32_intervals", 29550),
  ("CharSet::intersect", 30293),
  ("CharSet::intervals", 29936),
  ("CharSet::is_empty", 30805),
  ("CharSet::push_merged", 30736),
  ("CharSet::singleton", 29421),
  ("CharSet::subtract", 30460),
  ("CharSet::union", 30035),
  ("ClassAtom::literal", 58163),
  ("Expr::new", 28317),
  ("FrontendError::new::<impl Into<String>>", 53573),
  ("FrontendError::syntax::<&str>", 53596),
  ("FrontendError::syntax::<std::string::String>", 53596),
  ("FrontendError::unsupported::<&str>", 53612),
  ("FrontendError::unsupported::<std::string::String>", 53612),
  ("FrontendError::with_hint::<&str>", 53628),
  ("Interval::new", 29140),
  ("Nfa::epsilon_closure::<Vec<usize>>", 51939),
  ("Nfa::epsilon_closure::<[usize; 1]>", 51939),
  ("Nfa::from_expr", 51253),
  ("Nfa::is_accepting", 51675),
  ("Nfa::matches", 51832),
  ("Nfa::outgoing_sets", 51764),
  ("Nfa::start_subset", 51490),
  ("Nfa::step", 51507),
  ("NfaBuildError::message", 78099),
  ("Parser::<'_>::bump", 54020),
  ("Parser::<'_>::current_offset", 54060),
  ("Parser::<'_>::literal_expr", 57159),
  ("Parser::<'_>::new", 53936),
  ("Parser::<'_>::parse_alt", 54102),
  ("Parser::<'_>::parse_atom", 56131),
  ("Parser::<'_>::parse_braced_quantifier", 55151),
  ("Parser::<'_>::parse_class", 57282),
  ("Parser::<'_>::parse_class_atom", 57855),
  ("Parser::<'_>::parse_concat", 54411),
  ("Parser::<'_>::parse_escape", 56705),
  ("Parser::<'_>::parse_number", 55894),
  ("Parser::<'_>::parse_repeat", 54657),
  ("Parser::<'_>::peek", 53957),
  ("Parser::<'_>::peek_n", 53984),
  ("Span::join", 27985),
  ("Span::new", 27974),
  ("Timings::refresh_total", 65743),
  ("Witness::new::<&str>", 64521),
  ("alphabet_boundaries::<T>", 31508),
  ("analysis::classify_relation", 14508),
  ("analysis::reconstruct::<SubsetKey>", 14590),
  ("analysis::reconstruct::<analysis::ProductKey>", 14590),
  ("analysis::search_product", 13240),
  ("analysis::search_single", 13901),
  ("analysis::stopped_result", 14477),
  ("analyze_binary_with_backend", 73830),
  ("analyze_empty_with_backend", 74374),
  ("analyze_match_with_backend", 75947),
  ("assumptions", 76630),
  ("base_report", 15872),
  ("build_refusal_report", 76501),
  ("check_group_depth", 79298),
  ("count_states", 78344),
  ("nfa::Builder::build", 52317),
  ("nfa::Builder::empty", 52286),
  ("nfa::Builder::epsilon", 52208),
  ("nfa::Builder::repeat", 52661),
  ("nfa::Builder::state", 52178),
  ("nfa::Builder::transition", 52233),
  ("nfa_match_input", 6609),
  ("parse", 79011),
  ("parse_inner", 53732),
  ("reject_nested_anchor", 58374),
  ("remaining_budget", 76436),
  ("report_from_binary_outcome", 15378),
  ("report_from_empty_outcome", 15706),
  ("report_from_match_outcome", 15156),
  ("representative_chars::<&CharSet>", 31687),
  ("required_states", 78330),
  ("semantics", 16448),
  ("sum_states", 78789),
  ("unsupported_report", 16017),
  ("validate_anchors", 58181),
  ("validate_binary_witness", 16474),
  ("validate_empty_witness", 16676),
  ("validate_match_witness", 14671)
]


def directFrameAllowed (name : String) (cap : Capture) : Bool :=
  directFrameStarts.contains (name,cap.first)

structure CapturedBinding where
  binding : ReachedBinding
  capture : Capture

def CapturedBinding.gate (img : Array String) (b : CapturedBinding) : Bool :=
  directFrameAllowed b.binding.record.name b.capture &&
    typedAuditGate b.capture img b.binding.frame.code &&
    (b.binding.frame.pc == 0)

def CapturedBinding.admitted (img : Array String) (bindings : List CapturedBinding) : List ReachedBinding :=
  (bindings.filter (CapturedBinding.gate img)).map CapturedBinding.binding

theorem typedAuditGate_capture {img cap code}
    (h : typedAuditGate cap img code = true) : cap.check img = true := by
  cases found : captureLocalLayout cap img with
  | none => simp [typedAuditGate,found] at h
  | some layout =>
    unfold captureLocalLayout at found
    simp only [Bind.bind] at found
    obtain ⟨_,checked,_⟩ := Option.bind_eq_some_iff.mp found
    by_cases gate : cap.check img = true
    · exact gate
    · simp [guard,gate] at checked

theorem CapturedBinding.gate_parts {img b} (h : CapturedBinding.gate img b = true) :
    directFrameAllowed b.binding.record.name b.capture = true ∧
    b.capture.check img = true ∧
    typedAuditGate b.capture img b.binding.frame.code = true ∧ b.binding.frame.pc = 0 := by
  simp only [CapturedBinding.gate,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,typedAuditGate_capture h.1.2,h.1.2,h.2⟩

theorem CapturedBinding.admitted_origin {img bindings record}
    (member : record ∈ CapturedBinding.admitted img bindings) :
    ∃ b ∈ bindings, b.binding = record ∧ directFrameAllowed record.record.name b.capture = true ∧
      b.capture.check img = true ∧ typedAuditGate b.capture img record.frame.code = true ∧ record.frame.pc = 0 := by
  obtain ⟨b,selected,same⟩ := List.mem_map.mp member
  obtain ⟨inside,gate⟩ := List.mem_filter.mp selected
  subst record
  exact ⟨b,inside,rfl,CapturedBinding.gate_parts gate⟩

variable {State Ref : Type}

noncomputable def pinnedReachedRegistry (img : Array String) (world : Nat → World)
    (first external : Nat → String → Bool) (service : Nat → CallTrace State)
    (bindings : List CapturedBinding) : CallRegistry State :=
  reachedRegistry world first external service (CapturedBinding.admitted img bindings)

theorem pinnedReachedRegistry_fit {m : Memory State Ref} (img : Array String) (world : Nat → World)
    (first external : Nat → String → Bool) (service : Nat → CallTrace State)
    (bindings : List CapturedBinding)
    (sound : ∀ b ∈ bindings, b.gate img = true → b.binding.Sound world first)
    (E3 : ∀ id name args x out y, first id name = false → external id name = true →
      service id x name args out y → (world id).call name args (m.view x) = some (out,m.view y)) :
    RegistryFit m (pinnedReachedRegistry img world first external service bindings) := by
  apply reachedRegistry_fit world first external service (CapturedBinding.admitted img bindings) _ E3
  intro b member
  obtain ⟨c,got,equal⟩ := List.mem_map.mp member
  obtain ⟨inside,gate⟩ := List.mem_filter.mp got
  rw [← equal]
  exact sound c inside gate

/-- Every selected first-party binding is tied to its exact call packet,
authorized callee identity, pinned typed body and entry PC. -/
theorem pinnedReachedRegistry_selected (img : Array String) (world : Nat → World)
    (first external : Nat → String → Bool) (service : Nat → CallTrace State)
    (bindings : List CapturedBinding) {id name args s f}
    (selected : (pinnedReachedRegistry img world first external service bindings).select id name args s = some f) :
    ∃ b ∈ bindings, b.binding.Matches id name args s ∧ b.binding.frame = f ∧
      directFrameAllowed name b.capture = true ∧ b.capture.check img = true ∧
      typedAuditGate b.capture img f.code = true ∧ f.pc = 0 := by
  change selectReached (CapturedBinding.admitted img bindings) id name args s = some f at selected
  obtain ⟨record,member,matched,frame⟩ := selectReached_sound selected
  obtain ⟨b,inside,equal,auth,checked,typed,pc⟩ := CapturedBinding.admitted_origin member
  subst record; subst f
  exact ⟨b,inside,matched,rfl,by rw [← matched.2.1]; exact auth,checked,typed,pc⟩

/-- No accidental authorization of Auto orientation dispatch or
library-callback wrappers. The ledger identifies the forward backend,
not a same-named specialization from a different implementation. -/
theorem directFrame_forbidden :
    !(directFrameStarts.contains ("<dyn RelationBackend as RelationBackend>::analyze_binary_expr",8897)) = true ∧
    !(directFrameStarts.contains ("<dyn RelationBackend as RelationBackend>::analyze_empty_expr",73643)) = true ∧
    !(directFrameStarts.any fun p => p.1 == "format" || p.1 == "HashSet::<SubsetKey>::insert") = true := by decide

end RegexRel.OneReader.ValueMemory
