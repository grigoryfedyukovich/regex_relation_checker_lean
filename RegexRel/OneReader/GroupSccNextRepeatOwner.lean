import RegexRel.OneReader.GroupSccNextBraceCursor

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def BoundedOwner (input : String) (config : Val) (owner : Val) : Prop :=
  ∃ pos, pos ≤ input.toList.length ∧ owner = Owner input pos config

def AtomLayerBounded (invoke : Invoke) (policy : Policy) (input : String) (config : Val) : Prop :=
  ∀ fuel pos, pos ≤ input.toList.length → 6*(input.toList.length-pos)+3 ≤ fuel →
    match (ParserSites.layer policy input fuel).leaf pos with
    | .ok x => invoke .atom (Owner input pos config) =
        some (.node "Ok" [modelValue x.expr],Owner input x.next config)
    | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .atom (Owner input pos config) =
        some (.node "Err" [Brace.rawError f.report],Owner input stop config)

def CanonicalBrace (input : String) (config : Val) (pos : Nat) (brace : BraceCall) : Prop :=
  ∀ off, peek input pos = some ⟨off,'{'⟩ →
    ∃ value stop, stop ≤ input.toList.length ∧
      brace (Owner input pos config) = some (value,Owner input stop config)

/-- Use the identical actual brace budget for its value model contract
and its bounded owner contract. -/
theorem repeatBraceWithOwner {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (pos : Nat) (config : Val)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf, RepeatBraceActual policy input config pos (checkedBraceCallback img policy.maxRepeat nf bf) ∧
      CanonicalBrace input config pos (checkedBraceCallback img policy.maxRepeat nf bf) := by
  cases read : peek input pos with
  | none => exact ⟨0,0,by simp [RepeatBraceActual,read],by simp [CanonicalBrace,read]⟩
  | some e =>
    obtain ⟨nf,bf,ran⟩ := checkedBraceCallback_at gate policy word input pos config e read len clen bytes
    have actual := ran 0
    rw [Nat.add_zero] at actual
    refine ⟨nf,bf,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro off bounds look ok
        rw [ok,Brace.siteValue,bracedSpecNext policy word input pos bounds ok] at actual
        have encoded : Brace.acceptedValue bounds.lo bounds.hi (currentOffset input bounds.next) =
            (RepeatBrace.value bounds.lo bounds.hi (currentOffset input bounds.next)).encoded := by
          cases bounds.hi <;> rfl
        simpa only [encoded] using actual
      · intro off err look failed
        refine ⟨Owner input (Brace.bracedSpec input pos policy.maxRepeat).2 config,?_⟩
        rw [failed,Brace.siteValue] at actual
        exact actual
    · intro off look
      exact ⟨_,_,bracedCursor_bound input pos policy.maxRepeat (Nat.succ_le_of_lt (bump_success input pos e read).2.1),actual⟩

/-- On a successful direct atom result the repeat body preserves a
canonical in-bounds owner on every eventual successful *or error* answer.
This makes the error state's actual cursor available to the recursive
group caller instead of hiding it behind a diagnostic-only comparison. -/
theorem repeatTyped_boundedOwner (invoke : Invoke) (brace : BraceCall) (policy : Policy)
    (input : String) (config initial : Val) (body : Expr) (pos : Nat)
    (services : RepeatCursorRefines (repeatDecodedCalls invoke brace) policy input config pos)
    (braceCanonical : CanonicalBrace input config pos brace)
    (inside : pos ≤ input.toList.length)
    (atom : (repeatDecodedCalls invoke brace).atom initial =
      some (.value (modelKind body) body.span.start body.span.stop,Owner input pos config))
    (value final : Val) (ran : repeatTypedSpec (repeatDecodedCalls invoke brace) initial = some (value,final)) :
    BoundedOwner input config final := by
  let calls := repeatDecodedCalls invoke brace
  change repeatTypedSpec calls initial = some (value,final) at ran
  have sound := classifyRepeatLook_sound (peek input pos)
  cases classifier : classifyRepeatLook (peek input pos) with
  | plain =>
    simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls] at ran
    exact ⟨pos,inside,ran.2.symm⟩
  | simple off q =>
    rw [classifier] at sound
    have bound : pos+1 ≤ input.toList.length := Nat.succ_le_of_lt (bump_success input pos ⟨off,q.character⟩ sound).2.1
    by_cases fits : off+1 < 18446744073709551616
    · have bumped := services.bump pos ⟨off,q.character⟩ sound
      have looked := services.peek (pos+1) bound
      let result := repeatSuffixSpec (peek input (pos+1))
        (repeatOut (modelKind body) body.span.start body.span.stop q.low q.high off (off+1))
      cases suffix : result with
      | none => simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,fits,bumped,looked,result,suffix] at ran
      | some ans =>
        simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,fits,bumped,looked,result,suffix] at ran
        exact ⟨pos+1,bound,ran.2.symm⟩
    · simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,fits] at ran
  | braced off =>
    rw [classifier] at sound
    obtain ⟨raw,stop,bound,rawCall⟩ := braceCanonical off sound
    cases h : calls.brace (Owner input pos config) with
    | none => simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,h] at ran
    | some packet =>
      obtain ⟨v,next⟩ := packet
      have back := (repeatDecoded_refines invoke brace).brace (Owner input pos config) v next h
      rw [rawCall] at back
      have eq : next = Owner input stop config := (Prod.mk.inj (Option.some.inj back)).2.symm
      subst next
      cases v with
      | error err =>
        simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,h] at ran
        exact ⟨stop,bound,ran.2.symm⟩
      | value lo hi endByte =>
        have looked := services.peek stop bound
        cases suffix : repeatSuffixSpec (peek input stop) (repeatOut (modelKind body) body.span.start body.span.stop lo hi off endByte) with
        | none => simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,h,looked,suffix] at ran
        | some ans =>
          simp [repeatTypedSpec,atom,services.peek pos inside,classifier,calls,h,looked,suffix] at ran
          exact ⟨stop,bound,ran.2.symm⟩

/-- Full layer repeat body, including its actual bounded final owner on
every error and success. Direct atom contract is local to the one called
position/fuel, suitable for depth-ranked recursion. -/
theorem repeatLayer_boundedChecked_using {img : Array String}
    (gate : repeatHintGate img = true)
    (invoke : Invoke) (policy : Policy)
    (input : String) (config : Val) (fuel pos : Nat)
    (atomCall : match (ParserSites.layer policy input fuel).leaf pos with
      | .ok x => invoke .atom (Owner input pos config) =
          some (.node "Ok" [modelValue x.expr],Owner input x.next config)
      | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .atom (Owner input pos config) =
          some (.node "Err" [Brace.rawError f.report],Owner input stop config))
    (cursor : RepeatCursorActual input config invoke)
    (inside : pos ≤ input.toList.length)
    (bytes : input.utf8ByteSize < Decimal.bound) (family : Nat → Nat → BraceCall)
    (prepared : ∀ at_, ∃ nf bf, RepeatBraceActual policy input config at_ (family nf bf) ∧
      CanonicalBrace input config at_ (family nf bf)) :
    ∃ nf bf blocks value final,
      BoundedOwner input config final ∧
      modelRepeatedAnswer input config (layerRepeat policy input fuel pos) value final ∧
      ∀ extra, checkedRepeat img invoke (family nf bf)
        (blocks+extra) (Owner input pos config) = some (value,final) := by
  cases h : (ParserSites.layer policy input fuel).leaf pos with
  | error err =>
    rw [h] at atomCall
    obtain ⟨stop,bound,call⟩ := atomCall
    let final := Owner input stop config
    let brace := family 0 0
    have typed := repeatDecoded_atomComplete invoke brace (Owner input pos config) final (.error (Brace.rawError err.report)) call
    obtain ⟨blocks,ran⟩ := repeatDecoded_checked gate invoke brace _ _ _ (repeatTyped_atomError _ _ _ err typed)
    exact ⟨0,0,blocks,.node "Err" [Brace.rawError err.report],final,⟨stop,bound,rfl⟩,
        by simp [layerRepeat,h,bind,Except.bind,modelRepeatedAnswer],ran⟩
  | ok x =>
    rw [h] at atomCall
    have model : RustParserRecursive.atom policy input fuel pos = .ok x := by
      rw [←(ParserSites.layer_eq policy input fuel).1 pos,h]; rfl
    obtain ⟨advance,bounded⟩ := (RustParserRecursive.phases_progress policy input fuel).1 pos x model
    have spanEq := ((RustParserSound.phases_spanned policy input fuel).1 pos x model).1
    have startBound : x.expr.span.start ≤ currentOffset input x.next := by
      rw [spanEq]; exact (span_valid input pos x.next advance.le).1
    have endBound : x.expr.span.stop ≤ currentOffset input x.next := by rw [spanEq]; rfl
    obtain ⟨nf,bf,braceRan,canonical⟩ := prepared x.next
    let brace := family nf bf
    have services := repeatActualRefines invoke brace policy input config x.next cursor braceRan
    have atomTyped := repeatDecoded_atomComplete invoke brace (Owner input pos config) (Owner input x.next config)
      (.value (modelKind x.expr) x.expr.span.start x.expr.span.stop) atomCall
    obtain ⟨value,final,spec,out⟩ := repeatTyped_oldModel _ policy input config (Owner input pos config) x.expr x.next
      services atomTyped startBound endBound bounded bytes
    have ownerBound := repeatTyped_boundedOwner invoke brace policy input config (Owner input pos config) x.expr x.next
      services canonical bounded atomTyped value final spec
    obtain ⟨blocks,ran⟩ := repeatDecoded_checked gate invoke brace _ _ _ spec
    exact ⟨nf,bf,blocks,value,final,ownerBound,by simpa [layerRepeat,h,bind,Except.bind] using out,ran⟩

theorem repeatLayer_boundedChecked {img : Array String}
    (gate : repeatHintGate img = true) (braceGate : Brace.syntaxCheck img = true)
    (invoke : Invoke) (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (config : Val) (fuel pos : Nat)
    (atomCall : match (ParserSites.layer policy input fuel).leaf pos with
      | .ok x => invoke .atom (Owner input pos config) =
          some (.node "Ok" [modelValue x.expr],Owner input x.next config)
      | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .atom (Owner input pos config) =
          some (.node "Err" [Brace.rawError f.report],Owner input stop config))
    (cursor : RepeatCursorActual input config invoke)
    (inside : pos ≤ input.toList.length)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf blocks value final,
      BoundedOwner input config final ∧
      modelRepeatedAnswer input config (layerRepeat policy input fuel pos) value final ∧
      ∀ extra, checkedRepeat img invoke (checkedBraceCallback img policy.maxRepeat nf bf)
        (blocks+extra) (Owner input pos config) = some (value,final) :=
  repeatLayer_boundedChecked_using gate invoke policy input config fuel pos atomCall cursor inside bytes
    (checkedBraceCallback img policy.maxRepeat)
    (fun at_ => repeatBraceWithOwner braceGate policy word input at_ config len clen bytes)

end RegexRel.OneReader.ParserGroup
