import RegexRel.OneReader.GroupSccRepeatOldModel
import RegexRel.OneReader.GroupSccCursorLink

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem repeatDecoded_atomComplete (invoke : Invoke) (brace : BraceCall) (owner final : Val) (a : RepeatAtom)
    (raw : invoke .atom owner = some (a.encoded,final)) :
    (repeatDecodedCalls invoke brace).atom owner = some (a,final) := by
  cases a <;> simp [repeatDecodedCalls,raw,repeatCheckedDecode,decodeRepeatAtom,RepeatAtom.encoded,expr,span]

theorem repeatDecoded_peekComplete (invoke : Invoke) (brace : BraceCall) (owner : Val) (look : Option Entry)
    (raw : invoke .peek owner = some (Cursor.result look,owner)) :
    (repeatDecodedCalls invoke brace).peek owner = some look := by
  cases look with
  | none => simp [repeatDecodedCalls,raw,repeatCheckedDecode,decodeRepeatPeek,Cursor.result,option]
  | some e =>
    cases e
    simp [repeatDecodedCalls,raw,repeatCheckedDecode,decodeRepeatPeek,Cursor.result,Cursor.entry,option]

theorem repeatDecoded_bumpComplete (invoke : Invoke) (brace : BraceCall) (owner final : Val) (e : Entry)
    (raw : invoke .bump owner = some (Cursor.result (some e),final)) :
    (repeatDecodedCalls invoke brace).bump owner e = some final := by
  simp [repeatDecodedCalls,raw]

theorem repeatDecoded_braceComplete (invoke : Invoke) (brace : BraceCall) (owner final : Val) (a : RepeatBrace)
    (raw : brace owner = some (a.encoded,final)) :
    (repeatDecodedCalls invoke brace).brace owner = some (a,final) := by
  cases a with
  | error msg => simp [repeatDecodedCalls,raw,repeatCheckedDecode,decodeRepeatBrace,RepeatBrace.encoded]
  | value low high stop =>
    cases high <;> simp [repeatDecodedCalls,raw,repeatCheckedDecode,decodeRepeatBrace,RepeatBrace.encoded,option]

/-- Finite collection of real recursive/cursor calls has a common budget
that continues to work at all larger depths and block bounds. -/
theorem groupEventuallyBounded (P : Nat → Invoke → Prop) (every : ∀ i, GroupEventually (P i))
    (limit : Nat) : GroupEventually (fun f => ∀ i, i ≤ limit → P i f) := by
  induction limit with
  | zero =>
    obtain ⟨d,b,ran⟩ := every 0
    exact ⟨d,b,fun d' b' hd hb i hi => by
      have : i = 0 := by omega
      subst i
      exact ran d' b' hd hb⟩
  | succ n ih =>
    obtain ⟨d,b,ran⟩ := groupEventuallyAnd ih (every (n+1))
    exact ⟨d,b,fun d' b' hd hb i hi => by
      obtain ⟨old,new⟩ := ran d' b' hd hb
      by_cases eq : i = n+1
      · simpa [eq] using new
      · exact old i (by omega)⟩

def RepeatCursorActual (input : String) (config : Val) (invoke : Invoke) : Prop :=
  ∀ i, i ≤ input.toList.length →
    invoke .peek (Owner input i config) = some (Cursor.result (peek input i),Owner input i config) ∧
    invoke .bump (Owner input i config) = some (Cursor.result (bump input i).1,Owner input (bump input i).2 config)

theorem repeatCursorActual (input : String) (config : Val) (fits : input.toList.length < 2^64) :
    GroupEventually (RepeatCursorActual input config) :=
  groupEventuallyBounded _ (fun i => groupEventuallyAnd
    (groupEventuallyCall (peekRun input i config))
    (groupEventuallyCall (bumpAnyRun input i config fits))) _

/-- The one braced callback uses a capture-checked actual number/brace
interpreter call. Its error cursor is preserved as an actual state, not
a fabricated model cursor. No brace path is needed when lookahead isn't
an opening brace. -/
def RepeatBraceActual (policy : Policy) (input : String) (config : Val)
    (pos : Nat) (brace : BraceCall) : Prop :=
  (∀ off b, peek input pos = some ⟨off,'{'⟩ → ParserSites.braces policy input pos = .ok b →
    brace (Owner input pos config) = some ((RepeatBrace.value b.lo b.hi (currentOffset input b.next)).encoded,Owner input b.next config)) ∧
  (∀ off err, peek input pos = some ⟨off,'{'⟩ → ParserSites.braces policy input pos = .error err →
    ∃ final, brace (Owner input pos config) = some ((RepeatBrace.error (Brace.rawError err.report)).encoded,final))

theorem repeatBraceActual {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (pos : Nat) (config : Val)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf, RepeatBraceActual policy input config pos (checkedBraceCallback img policy.maxRepeat nf bf) := by
  cases read : peek input pos with
  | none => exact ⟨0,0,by simp [RepeatBraceActual,read]⟩
  | some e =>
    obtain ⟨nf,bf,ran⟩ := checkedBraceCallback_at gate policy word input pos config e read len clen bytes
    have actual := ran 0
    rw [Nat.add_zero] at actual
    refine ⟨nf,bf,?_,?_⟩
    · intro off b look ok
      rw [ok,Brace.siteValue,bracedSpecNext policy word input pos b ok] at actual
      have encoded : Brace.acceptedValue b.lo b.hi (currentOffset input b.next) =
          (RepeatBrace.value b.lo b.hi (currentOffset input b.next)).encoded := by
        cases b.hi <;> rfl
      simpa only [encoded] using actual
    · intro off err look failed
      refine ⟨Owner input (Brace.bracedSpec input pos policy.maxRepeat).2 config,?_⟩
      rw [failed,Brace.siteValue] at actual
      exact actual

theorem repeatActualRefines (invoke : Invoke) (brace : BraceCall)
    (policy : Policy) (input : String) (config : Val) (pos : Nat)
    (cursor : RepeatCursorActual input config invoke)
    (braces : RepeatBraceActual policy input config pos brace) :
    RepeatCursorRefines (repeatDecodedCalls invoke brace) policy input config pos := by
  constructor
  · intro i hi
    exact repeatDecoded_peekComplete invoke brace _ _ (cursor i hi).1
  · intro i e look
    have h := bump_success input i e look
    have raw := (cursor i (by omega : i ≤ input.toList.length)).2
    rw [h.1] at raw
    exact repeatDecoded_bumpComplete invoke brace _ _ _ raw
  · intro off b look ok
    exact repeatDecoded_braceComplete invoke brace _ _ _ (braces.1 off b look ok)
  · intro off err look failed
    obtain ⟨final,ran⟩ := braces.2 off err look failed
    exact ⟨final,repeatDecoded_braceComplete invoke brace _ _ _ ran⟩

/-- Only a direct recursive atom callback remains as a premise. The
other direct callees, including the complete compiled brace parser,
obtain actual fuel witnesses from their existing checked body proofs.
The result is the independent old repeatAt, with complete AST value
encoding and exact success cursor. No direct repeat result is assumed. -/
theorem repeatActual_oldModel {img : Array String}
    (repeatGate : repeatHintGate img = true) (braceGate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (config : Val) (start pos : Nat) (body : Expr)
    (atom : HasRun .atom (Owner input start config) (.node "Ok" [modelValue body]) (Owner input pos config))
    (before : body.span.start ≤ currentOffset input pos) (ends : body.span.stop ≤ currentOffset input pos)
    (posBound : pos ≤ input.toList.length)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ d b nf bf fuel value final,
      modelRepeatedAnswer input config (ParserSites.repeatAt policy input body pos) value final ∧
      ∀ extra, checkedRepeat img (execute fixed {} b d)
        (checkedBraceCallback img policy.maxRepeat nf bf) (fuel+extra) (Owner input start config) =
        some (value,final) := by
  obtain ⟨d,b,atomRan,cursor⟩ := groupCommon (groupEventuallyAnd
    (groupEventuallyCall atom) (repeatCursorActual input config clen))
  obtain ⟨nf,bf,braceRan⟩ := repeatBraceActual braceGate policy word input pos config len clen bytes
  let invoke := execute fixed {} b d
  let brace := checkedBraceCallback img policy.maxRepeat nf bf
  have services := repeatActualRefines invoke brace policy input config pos cursor braceRan
  have atomTyped : (repeatDecodedCalls invoke brace).atom (Owner input start config) =
      some (.value (modelKind body) body.span.start body.span.stop,Owner input pos config) :=
    repeatDecoded_atomComplete invoke brace _ _ _ atomRan
  obtain ⟨value,final,spec,model⟩ := repeatTyped_oldModel _ policy input config _ body pos
    services atomTyped before ends posBound bytes
  obtain ⟨fuel,ran⟩ := repeatDecoded_checked repeatGate invoke brace _ value final spec
  exact ⟨d,b,nf,bf,fuel,value,final,model,ran⟩

theorem repeatActual_atomError {img : Array String}
    (gate : repeatHintGate img = true) (initial final : Val) (err : ParserSites.Fault)
    (atom : HasRun .atom initial (.node "Err" [Brace.rawError err.report]) final) :
    ∃ d b fuel, ∀ extra, checkedRepeat img (execute fixed {} b d) (fun _ => none) (fuel+extra) initial =
      some (.node "Err" [Brace.rawError err.report],final) := by
  obtain ⟨d,b,ran⟩ := atom
  have typed := repeatDecoded_atomComplete (execute fixed {} b d) (fun _ => none) initial final (.error (Brace.rawError err.report)) ran
  obtain ⟨fuel,exactRun⟩ := repeatDecoded_checked gate (execute fixed {} b d) (fun _ => none) initial _ final
    (repeatTyped_atomError _ initial final err typed)
  exact ⟨d,b,fuel,exactRun⟩

end RegexRel.OneReader.ParserGroup
