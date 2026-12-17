module

public import RegexRel.RustParserSound

@[expose] public section

namespace RegexRel.RustParserComplete

open RegexSourceLanguage (Policy Diagnostic ErrorCategory Form TextAdmission interpret)
open RustParserRecursive (Parsed Sequence atom concatenating alternatives alternating nextChar stopsConcat)
open RustParserLeaves (Failure)

private def FuelStable (input : String) (offset fuel : Nat)
    (phase : Nat → Nat → Except Failure α) : Prop :=
  ∀ cursor other, cursor ≤ input.toList.length →
    6 * (input.toList.length - cursor) + offset ≤ fuel →
    6 * (input.toList.length - cursor) + offset ≤ other →
    phase fuel cursor = phase other cursor

private theorem room_after_char (input : String) {cursor : Nat} {ch : Char}
    (read : nextChar input cursor = some ch) : cursor + 1 ≤ input.toList.length := by
  obtain ⟨entry, picked, _⟩ := Option.map_eq_some_iff.mp read
  exact (RustParserStream.bump_success input cursor entry picked).2.1

private theorem repetition_order (policy : Policy) (input : String) (body : RustAstAdapter.Expr) (start stop : Nat)
    (out : RustAstAdapter.Expr) (within : start ≤ input.toList.length)
    (read : RustParserRepeat.parseRepeat policy input body start = .ok (out, stop)) :
    start ≤ stop ∧ stop ≤ input.toList.length := by
  rcases RustParserRepeat.parse_repeat_contract policy input body start out stop read with
    ⟨_, _, rfl⟩ | ⟨bounds, scanned, _, _, rfl, _, _, _⟩
  · exact ⟨le_rfl, within⟩
  · obtain ⟨forward, ending⟩ := RustParserRepeat.quantifier_progress policy input start bounds scanned
    exact ⟨forward.le, ending⟩

private theorem enough_fuel (policy : Policy) (input : String) (fuel : Nat) :
    FuelStable input 1 fuel (atom policy input) ∧
    FuelStable input 2 fuel (concatenating policy input) ∧
    FuelStable input 2 fuel (alternatives policy input) ∧
    FuelStable input 3 fuel (alternating policy input) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro cursor other inside here there; omega)
  | succ fuel ih =>
    obtain ⟨atomStays, concatStays, tailStays, altStays⟩ := ih
    obtain ⟨atomMoves, concatMoves, _, _⟩ := RustParserRecursive.phases_progress policy input fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cursor other inside here there
      cases other with
      | zero => omega
      | succ other =>
        rw [atom, atom]
        split
        · rfl
        next openGroup =>
          have insideBody := room_after_char input openGroup
          have fuelHere : 6 * (input.toList.length - (cursor + 1)) + 3 ≤ fuel := by omega
          have fuelThere : 6 * (input.toList.length - (cursor + 1)) + 3 ≤ other := by omega
          rw [altStays (cursor + 1) other insideBody fuelHere fuelThere]
        · rfl
    · intro cursor other inside here there
      cases other with
      | zero => omega
      | succ other =>
        rw [concatenating, concatenating]
        split
        · rfl
        · have fuelHere : 6 * (input.toList.length - cursor) + 1 ≤ fuel := by omega
          have fuelThere : 6 * (input.toList.length - cursor) + 1 ≤ other := by omega
          rw [← atomStays cursor other inside fuelHere fuelThere]
          cases atomRead : atom policy input fuel cursor with
          | error refusal => rfl
          | ok item =>
            obtain ⟨advance, fits⟩ := atomMoves cursor item atomRead
            simp only [bind, Except.bind]
            cases repeated : RustParserRepeat.parseRepeat policy input item.expr item.next with
            | error refusal => rfl
            | ok next =>
              obtain ⟨expr, nextCursor⟩ := next
              obtain ⟨later, inInput⟩ := repetition_order policy input item.expr item.next nextCursor expr fits repeated
              have enoughHere : 6 * (input.toList.length - nextCursor) + 2 ≤ fuel := by omega
              have enoughThere : 6 * (input.toList.length - nextCursor) + 2 ≤ other := by omega
              simp only
              rw [concatStays nextCursor other inInput enoughHere enoughThere]
    · intro cursor other inside here there
      cases other with
      | zero => omega
      | succ other =>
        rw [alternatives, alternatives]
        split
        next bar =>
          have room := room_after_char input bar
          have enoughHere : 6 * (input.toList.length - (cursor + 1)) + 2 ≤ fuel := by omega
          have enoughThere : 6 * (input.toList.length - (cursor + 1)) + 2 ≤ other := by omega
          rw [← concatStays (cursor + 1) other room enoughHere enoughThere]
          cases branchRead : concatenating policy input fuel (cursor + 1) with
          | error refusal => rfl
          | ok branch =>
            obtain ⟨advance, fits, _⟩ := concatMoves _ branch room branchRead
            have tailHere : 6 * (input.toList.length - branch.next) + 2 ≤ fuel := by omega
            have tailThere : 6 * (input.toList.length - branch.next) + 2 ≤ other := by omega
            simp only [bind, Except.bind]
            rw [tailStays branch.next other fits tailHere tailThere]
        · rfl
    · intro cursor other inside here there
      cases other with
      | zero => omega
      | succ other =>
        rw [alternating, alternating]
        have enoughHere : 6 * (input.toList.length - cursor) + 2 ≤ fuel := by omega
        have enoughThere : 6 * (input.toList.length - cursor) + 2 ≤ other := by omega
        rw [← concatStays cursor other inside enoughHere enoughThere]
        cases branchRead : concatenating policy input fuel cursor with
        | error refusal => rfl
        | ok branch =>
          obtain ⟨advance, fits, _⟩ := concatMoves cursor branch inside branchRead
          have tailHere : 6 * (input.toList.length - branch.next) + 2 ≤ fuel := by omega
          have tailThere : 6 * (input.toList.length - branch.next) + 2 ≤ other := by omega
          simp only [bind, Except.bind]
          rw [tailStays branch.next other fits tailHere tailThere]

/-- Extra mathematical parser fuel changes neither the tree nor any error. -/
theorem saturated_parser (policy : Policy) (input : String) (fuel : Nat)
    (enough : 6 * input.toList.length + 3 ≤ fuel) :
    alternating policy input fuel 0 = alternating policy input (6 * (input.toList.length + 1)) 0 := by
  exact (enough_fuel policy input fuel).2.2.2 0 _ (Nat.zero_le _) (by simpa using enough) (by omega)

def SyntaxFault (reason : Diagnostic) : Prop :=
  reason ∈ [.missingAtom, .unmatchedGroup, .unterminatedClass, .trailingBackslash,
    .malformedCount, .countOverflow, .reversedCount, .repeatedQuantifier, .reversedRange]

def UnsupportedFault (reason : Diagnostic) : Prop :=
  reason ∈ [.groupPrefix, .lazyOrPossessive, .backreference, .assertion, .unknownEscape,
    .nonAlphabetLiteral, .nonLiteralRange, .repeatLimit, .anchorPosition]

theorem syntax_fault_classification (reason : Diagnostic) :
    SyntaxFault reason ↔ reason.category = .syntax := by
  cases reason <;> simp [SyntaxFault, Diagnostic.category]

theorem unsupported_fault_classification (reason : Diagnostic) :
    UnsupportedFault reason ↔ reason.category = .unsupported := by
  cases reason <;> simp [UnsupportedFault, Diagnostic.category]

theorem rejection_classification (reason : Diagnostic) :
    (SyntaxFault reason ∧ ¬ UnsupportedFault reason) ∨ (UnsupportedFault reason ∧ ¬ SyntaxFault reason) := by
  rw [syntax_fault_classification, unsupported_fault_classification]
  cases reason.category <;> simp

theorem admitted_iff_success (policy : Policy) (input : String) :
    TextAdmission policy input.toList ↔ ∃ result, RustParserAnchors.checkedWhole policy input = .ok result := by
  constructor
  · rintro ⟨form, spells, root, meaning, resolved⟩
    obtain ⟨out, recognized, _, _⟩ := RustParserSound.admitted_form_parses policy input form meaning spells root resolved
    exact ⟨out, recognized⟩
  · rintro ⟨out, recognized⟩
    obtain ⟨form, meaning, spells, root, resolved, _⟩ := RustParserSound.whole_reads_form policy input out recognized
    exact ⟨form, spells, root, meaning, resolved⟩

theorem parse_complete_and_rejection_exact (policy : Policy) (input : String) :
    (∀ form meaning, form.spelling = input.toList → form.boundary.atRoot = true →
      interpret policy form = .ok meaning →
      ∃ out, RustParserAnchors.checkedWhole policy input = .ok out ∧
        out.next = input.toList.length ∧ out.expr.denote = meaning.denote (CharClass.test policy.alphabet)) ∧
    (¬ TextAdmission policy input.toList ↔
      ∃ fault, RustParserAnchors.checkedWhole policy input = .error fault ∧
        ((SyntaxFault fault.reason ∧ ¬ UnsupportedFault fault.reason) ∨
          (UnsupportedFault fault.reason ∧ ¬ SyntaxFault fault.reason))) := by
  refine ⟨fun form meaning => RustParserSound.admitted_form_parses policy input form meaning, ?_⟩
  constructor
  · intro refused
    cases ran : RustParserAnchors.checkedWhole policy input with
    | error fault => exact ⟨fault, rfl, rejection_classification fault.reason⟩
    | ok out => exact False.elim (refused ((admitted_iff_success policy input).mpr ⟨out, ran⟩))
  · rintro ⟨fault, classified, _⟩ admitted
    obtain ⟨out, parsed⟩ := (admitted_iff_success policy input).mp admitted
    rw [classified] at parsed
    contradiction

theorem interpretable_anchor_refusal (policy : Policy) (input : String) (form : Form) (meaning : PublicAst CharClass)
    (source : form.spelling = input.toList) (interpreted : interpret policy form = .ok meaning)
    (misplaced : form.boundary.atRoot = false) :
    ∃ fault, RustParserAnchors.checkedWhole policy input = .error fault ∧ fault.reason = .anchorPosition := by
  obtain ⟨out, parsed, _, _, shape⟩ := RustParserSound.interpreted_form_runs policy input form meaning source interpreted
  cases checked : RustParserAnchors.validateAnchors out.expr with
  | none =>
    have admits := (RustParserAnchors.validate_exact out.expr).mp checked
    have root := (RustParserSound.expr_anchor_admitted_iff out.expr).mpr admits
    rw [shape, misplaced] at root
    contradiction
  | some err =>
    refine ⟨⟨.anchorPosition, err.span⟩, ?_, rfl⟩
    simp only [RustParserAnchors.checkedWhole, parsed, checked, bind, Except.bind]
    rfl

namespace Controls

attribute [local simp] Form.spelling Form.piece Form.branch Form.atom Form.boundary Form.boundaries
  RegexSourceLanguage.Boundary.atRoot RegexSourceLanguage.Boundary.hasAnchor RegexSourceLanguage.Boundary.hasAnchorList
  RegexSourceLanguage.ClassToken.spelling RegexSourceLanguage.ClassItem.spelling RegexSourceLanguage.Quantifier.spelling

def policy : Policy := ⟨.ascii, false, 10, 255⟩

def reason (text : String) : Option Diagnostic :=
  match RustParserAnchors.checkedWhole policy text with
  | .error fault => some fault.reason
  | .ok _ => none

theorem malformed_controls :
    ["*", "(", "[a", "\\", "a{", "a{256}", "a{2,1}", "a**", "[z-a]"].map reason =
      [.missingAtom, .unmatchedGroup, .unterminatedClass, .trailingBackslash, .malformedCount,
        .countOverflow, .reversedCount, .repeatedQuantifier, .reversedRange].map some := by
  decide +kernel

theorem unsupported_controls :
    ["(?a)", "a*?", "a*+", "\\1", "\\b", "\\q", "é", "[\\d-a]", "a{11}"].map reason =
      [.groupPrefix, .lazyOrPossessive, .lazyOrPossessive, .backreference, .assertion, .unknownEscape,
        .nonAlphabetLiteral, .nonLiteralRange, .repeatLimit].map some := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem misplaced_anchor_control : reason "a^" = some .anchorPosition := by
  let form : Form := .concat [.raw 'a', .startAnchor]
  have interpreted : interpret policy form = .ok (.concat [.atom (RegexRel.literal 97), .empty]) := by
    simp [form, interpret, RegexSourceLanguage.interpretList, RegexSourceLanguage.ordinary,
      RegexSourceLanguage.resolveEscape, RegexSourceLanguage.acceptsChar, policy, Alphabet.admits,
      RustDebugChar.ofChar, bind, pure, Except.bind, Except.pure, Except.map]
  obtain ⟨bad, rejected, reasonIs⟩ := interpretable_anchor_refusal policy "a^" form _ (by simp [form])
    interpreted (by simp [form, List.zipIdx])
  simp [reason, rejected, reasonIs]

private theorem accepts_form (text : String) (form : Form)
    (source : form.spelling = text.toList) (good : (RegexSourceLanguage.checkForm policy form).isOk = true) :
    reason text = none := by
  have existsAst : ∃ resolved, RegexSourceLanguage.checkForm policy form = .ok resolved := by
    cases checked : RegexSourceLanguage.checkForm policy form with
    | error why => simp [checked, Except.isOk, Except.toBool] at good
    | ok resolved => exact ⟨resolved, rfl⟩
  have allowed := (RegexSourceLanguage.denotation_and_admission policy form).1.mp existsAst
  obtain ⟨out, success⟩ := (admitted_iff_success policy text).mp ⟨form, source, allowed⟩
  simp [reason, success]

theorem accepted_controls :
    ["", "[]]", "[\\b]", "a{2,}", "a{2,3}", "a{2}", "(^a$)", "a|"].map reason = List.replicate 8 none := by
  change _ = [none, none, none, none, none, none, none, none]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨accepts_form "" (.concat []) ?_ ?_, accepts_form "[]]" (.bracket false [.unit (.raw ']')]) ?_ ?_,
    accepts_form "[\\b]" (.bracket false [.unit (.escaped 'b')]) ?_ ?_,
    accepts_form "a{2,}" (.repeat (.raw 'a') (.atLeast ['2'])) ?_ ?_,
    accepts_form "a{2,3}" (.repeat (.raw 'a') (.between ['2'] ['3'])) ?_ ?_,
    accepts_form "a{2}" (.repeat (.raw 'a') (.exact ['2'])) ?_ ?_,
    accepts_form "(^a$)" (.group (.concat [.startAnchor, .raw 'a', .endAnchor])) ?_ ?_,
    accepts_form "a|" (.alt [.raw 'a', .concat []]) ?_ ?_⟩
  all_goals first
    | solve | simp
    | (simp only [RegexSourceLanguage.checkForm, interpret, RegexSourceLanguage.interpretList,
        RegexSourceLanguage.Quantifier.bounds, RegexSourceLanguage.bracket, RegexSourceLanguage.classItems,
        RegexSourceLanguage.ClassItem.meaning, RegexSourceLanguage.ClassToken.meaning, bind, pure,
        Except.bind, Except.pure, Except.map]; simp; decide +kernel)

end Controls

end RegexRel.RustParserComplete
