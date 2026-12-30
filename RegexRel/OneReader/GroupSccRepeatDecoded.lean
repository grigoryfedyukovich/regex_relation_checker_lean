import RegexRel.OneReader.GroupSccRepeatContract
import RegexRel.OneReader.ValueEquality

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- A typed decoding only returns a value after checking its reencoding
against the actual raw callee result using the kernel-proved equality
check. In particular, malformed tags and fields do not become answers. -/
def repeatCheckedDecode (decode : Val → Option α) (encode : α → Val) (v : Val) : Option α := do
  let a ← decode v
  if ValueEquality.same (encode a) v then some a else none

theorem repeatCheckedDecode_sound (decode : Val → Option α) (encode : α → Val)
    (v : Val) (a : α) (h : repeatCheckedDecode decode encode v = some a) : encode a = v := by
  cases candidate : decode v with
  | none => simp [repeatCheckedDecode,candidate] at h
  | some b =>
    by_cases eq : ValueEquality.same (encode b) v = true
    · simp [repeatCheckedDecode,candidate,eq] at h
      subst a
      exact (ValueEquality.same_iff _ _).mp eq
    · simp [repeatCheckedDecode,candidate,eq] at h

def decodeRepeatAtom : Val → Option RepeatAtom
  | .node "Err" [error] => some (.error error)
  | .node "Ok" [.node "Expr" [kind,.node "Span" [.nat lo,.nat hi]]] => some (.value kind lo hi)
  | _ => none

def decodeRepeatBrace : Val → Option RepeatBrace
  | .node "Err" [error] => some (.error error)
  | .node "Ok" [.node "" [.nat low,.node "None" [],.nat stop]] =>
      some (.value low none stop)
  | .node "Ok" [.node "" [.nat low,.node "Some" [.nat high],.nat stop]] =>
      some (.value low (some high) stop)
  | _ => none

def decodeRepeatPeek : Val → Option (Option Entry)
  | .node "None" [] => some none
  | .node "Some" [.node "" [.nat off,.char ch]] => some (some ⟨off,ch⟩)
  | _ => none

/-- Executable typed interface derived directly from the captured
interpreter dispatch. All raw output, owner-preservation, and expected
cursor entry checks are made before using the result. -/
def repeatDecodedCalls (invoke : Invoke) (brace : BraceCall) : RepeatCalls where
  atom := fun s => do
    let (v,t) ← invoke .atom s
    let a ← repeatCheckedDecode decodeRepeatAtom RepeatAtom.encoded v
    return (a,t)
  peek := fun s => do
    let (v,t) ← invoke .peek s
    if ValueEquality.same t s then
      repeatCheckedDecode decodeRepeatPeek Cursor.result v
    else none
  bump := fun s a => do
    let (v,t) ← invoke .bump s
    if ValueEquality.same v (Cursor.result (some a)) then some t else none
  brace := fun s => do
    let (v,t) ← brace s
    let a ← repeatCheckedDecode decodeRepeatBrace RepeatBrace.encoded v
    return (a,t)

theorem repeatDecoded_refines (invoke : Invoke) (brace : BraceCall) :
    RepeatRefines (repeatDecodedCalls invoke brace) invoke brace := by
  constructor
  · intro s a t h
    cases raw : invoke .atom s with
    | none => simp [repeatDecodedCalls,raw] at h
    | some packet =>
      obtain ⟨v,next⟩ := packet
      cases typed : repeatCheckedDecode decodeRepeatAtom RepeatAtom.encoded v with
      | none => simp [repeatDecodedCalls,raw,typed] at h
      | some x =>
        simp [repeatDecodedCalls,raw,typed] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [repeatCheckedDecode_sound _ _ _ _ typed]
  · intro s a h
    cases raw : invoke .peek s with
    | none => simp [repeatDecodedCalls,raw] at h
    | some packet =>
      obtain ⟨v,next⟩ := packet
      by_cases eq : ValueEquality.same next s = true
      · have same := (ValueEquality.same_iff _ _).mp eq
        simp [repeatDecodedCalls,raw,eq] at h
        rw [repeatCheckedDecode_sound _ _ _ _ h,← same]
      · simp [repeatDecodedCalls,raw,eq] at h
  · intro s a t h
    cases raw : invoke .bump s with
    | none => simp [repeatDecodedCalls,raw] at h
    | some packet =>
      obtain ⟨v,next⟩ := packet
      by_cases eq : ValueEquality.same v (Cursor.result (some a)) = true
      · have same := (ValueEquality.same_iff _ _).mp eq
        simp [repeatDecodedCalls,raw,eq] at h
        subst t
        rw [← same]
      · simp [repeatDecodedCalls,raw,eq] at h
  · intro s a t h
    cases raw : brace s with
    | none => simp [repeatDecodedCalls,raw] at h
    | some packet =>
      obtain ⟨v,next⟩ := packet
      cases typed : repeatCheckedDecode decodeRepeatBrace RepeatBrace.encoded v with
      | none => simp [repeatDecodedCalls,raw,typed] at h
      | some x =>
        simp [repeatDecodedCalls,raw,typed] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [repeatCheckedDecode_sound _ _ _ _ typed]

/-- Complete checked repeat body against the separately executable typed
specification of its actual direct interpreter callees. No callback-
correspondence hypothesis is required: the typed bridge was proved above.
Fuel witness concerns the caller body; direct caller budgets remain explicit
in the supplied Invoke and BraceCall. -/
theorem repeatDecoded_checked {img} (gate : repeatHintGate img = true)
    (invoke : Invoke) (brace : BraceCall) (owner value final : Val)
    (spec : repeatTypedSpec (repeatDecodedCalls invoke brace) owner = some (value,final)) :
    ∃ fuel, ∀ extra,
      checkedRepeat img invoke brace (fuel+extra) owner = some (value,final) :=
  repeatTyped_checked gate _ invoke brace (repeatDecoded_refines invoke brace) owner value final spec

/-- Direct capture dispatch specialization: the typed callback specification
actually calls the existing pinned group and cursor interpreter and the
checked compiled braced parser. -/
theorem repeatFixedDecoded_checked {img} (gate : repeatHintGate img = true)
    (childBlocks childDepth maxRepeat numberFuel braceBlocks : Nat) (owner value final : Val)
    (spec : repeatTypedSpec
      (repeatDecodedCalls (execute fixed {} childBlocks childDepth)
        (checkedBraceCallback img maxRepeat numberFuel braceBlocks)) owner = some (value,final)) :
    ∃ fuel, ∀ extra, checkedRepeat img (execute fixed {} childBlocks childDepth)
      (checkedBraceCallback img maxRepeat numberFuel braceBlocks) (fuel+extra) owner = some (value,final) :=
  repeatDecoded_checked gate _ _ owner value final spec

end RegexRel.OneReader.ParserGroup
