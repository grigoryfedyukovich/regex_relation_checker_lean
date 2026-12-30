import RegexRel.OneReader.GroupSccRepeatCompleteBranches
import RegexRel.OneReader.GroupSccRepeatReturn

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Independent, typed quantifier classification. No MIR block number
or execution result is used in the definition. -/
inductive RepeatLook where
  | plain
  | simple (off : Nat) (q : SimpleQuantifier)
  | braced (off : Nat)

def classifyRepeatLook : Option Entry → RepeatLook
  | none => .plain
  | some e =>
    if e.character = '*' then .simple e.offset .star
    else if e.character = '+' then .simple e.offset .plus
    else if e.character = '?' then .simple e.offset .question
    else if e.character = '{' then .braced e.offset
    else .plain

theorem classifyRepeatLook_sound (look : Option Entry) :
    match classifyRepeatLook look with
    | .plain => NoQuantifierLook look
    | .simple off q => look = some ⟨off,q.character⟩
    | .braced off => look = some ⟨off,'{'⟩ := by
  cases look with
  | none => trivial
  | some e =>
    by_cases star : e.character = '*'
    · rcases e with ⟨eo,ch⟩; simp_all [classifyRepeatLook,SimpleQuantifier.character]
    by_cases plus : e.character = '+'
    · rcases e with ⟨eo,ch⟩; simp_all [classifyRepeatLook,SimpleQuantifier.character]
    by_cases question : e.character = '?'
    · rcases e with ⟨eo,ch⟩; simp_all [classifyRepeatLook,SimpleQuantifier.character]
    by_cases brace : e.character = '{'
    · rcases e with ⟨eo,ch⟩; simp_all [classifyRepeatLook]
    simp only [classifyRepeatLook,star,plus,question,brace,ite_false,NoQuantifierLook]
    have lift (c : Char) (h : e.character ≠ c) : c.toNat ≠ e.character.toNat :=
      fun eq => h (Char.toNat_inj.mp eq.symm)
    exact ⟨lift '*' star,lift '+' plus,lift '?' question,lift '{' brace⟩

def suffixOfSimple : SimpleQuantifier → BadRepeatSuffix
  | .star => .star
  | .plus => .possessive
  | .question => .lazy

theorem suffixOfSimple_char (q : SimpleQuantifier) :
    (suffixOfSimple q).character = q.character := by cases q <;> rfl

def repeatSuffixSpec (look : Option Entry) (success : Val) : Option Val := do
  match classifyRepeatLook look with
  | .plain => return .node "Ok" [success]
  | .simple off q =>
    if off+1 < 18446744073709551616 then some (.node "Err" [(suffixOfSimple q).error off]) else none
  | .braced off =>
    if off+1 < 18446744073709551616 then some (.node "Err" [BadRepeatSuffix.braces.error off]) else none

theorem repeatSuffixSpec_cases (look : Option Entry) (success answer : Val)
    (h : repeatSuffixSpec look success = some answer) :
    (NoQuantifierLook look ∧ answer = .node "Ok" [success]) ∨
      ∃ (off : Nat) (bad : BadRepeatSuffix), look = some ⟨off,bad.character⟩ ∧ off+1 < 2^64 ∧ answer = .node "Err" [bad.error off] := by
  have sound := classifyRepeatLook_sound look
  cases c : classifyRepeatLook look with
  | plain =>
    rw [c] at sound
    exact Or.inl ⟨sound,by simpa [repeatSuffixSpec,c] using h.symm⟩
  | simple off q =>
    rw [c] at sound
    by_cases fits : off+1 < 18446744073709551616
    · refine Or.inr ⟨off,suffixOfSimple q,?_,fits,?_⟩
      · simpa [suffixOfSimple_char] using sound
      · simpa [repeatSuffixSpec,c,fits] using h.symm
    · simp [repeatSuffixSpec,c,fits] at h
  | braced off =>
    rw [c] at sound
    by_cases fits : off+1 < 18446744073709551616
    · refine Or.inr ⟨off,.braces,sound,fits,?_⟩
      simpa [repeatSuffixSpec,c,fits] using h.symm
    · simp [repeatSuffixSpec,c,fits] at h

/-- First-party interfaces refined by separate actual interpreter
callbacks. They supply only direct callee results, not any return of
parse_repeat itself. Malformed/unavailable results are not manufactured. -/
inductive RepeatAtom where
  | error (message : Val)
  | value (kind : Val) (lo hi : Nat)

def RepeatAtom.encoded : RepeatAtom → Val
  | .error e => .node "Err" [e]
  | .value kind lo hi => .node "Ok" [expr kind lo hi]

inductive RepeatBrace where
  | error (message : Val)
  | value (low : Nat) (high : Option Nat) (stop : Nat)

def RepeatBrace.encoded : RepeatBrace → Val
  | .error e => .node "Err" [e]
  | .value low high stop => .node "Ok" [.node "" [.nat low,option (high.map Val.nat),.nat stop]]

structure RepeatCalls where
  atom : Val → Option (RepeatAtom × Val)
  peek : Val → Option (Option Entry)
  bump : Val → Entry → Option Val
  brace : Val → Option (RepeatBrace × Val)

structure RepeatRefines (calls : RepeatCalls) (invoke : Invoke) (brace : BraceCall) : Prop where
  atom : ∀ s a t, calls.atom s = some (a,t) → invoke .atom s = some (a.encoded,t)
  peek : ∀ s a, calls.peek s = some a → invoke .peek s = some (Cursor.result a,s)
  bump : ∀ s a t, calls.bump s a = some t → invoke .bump s = some (Cursor.result (some a),t)
  brace : ∀ s a t, calls.brace s = some (a,t) → brace s = some (a.encoded,t)

def repeatTypedSpec (calls : RepeatCalls) (owner : Val) : Option (Val × Val) := do
  let (atom,next) ← calls.atom owner
  match atom with
  | .error message => return (.node "Err" [message],next)
  | .value kind lo hi =>
    let look ← calls.peek next
    match classifyRepeatLook look with
    | .plain => return (.node "Ok" [expr kind lo hi],next)
    | .simple off q =>
      if off+1 < 18446744073709551616 then do
        let final ← calls.bump next ⟨off,q.character⟩
        let suffix ← calls.peek final
        let value ← repeatSuffixSpec suffix (repeatOut kind lo hi q.low q.high off (off+1))
        return (value,final)
      else none
    | .braced off =>
      let (b,final) ← calls.brace next
      match b with
      | .error msg => return (.node "Err" [msg],final)
      | .value low high stop =>
        let suffix ← calls.peek final
        let value ← repeatSuffixSpec suffix (repeatOut kind lo hi low high off stop)
        return (value,final)

/-- Whole conditional repeat body. The reference is the typed composition
of direct callee services; callback correspondence is explicit. This
does not assume parse_repeat's result or manufacture fuel. -/
theorem repeatTyped_returns {img} (ready : RepeatReady img)
    (absEq : (FrontendErrors.absent == FrontendErrors.absent) = true)
    (calls : RepeatCalls) (invoke : Invoke) (brace : BraceCall)
    (refines : RepeatRefines calls invoke brace) (owner value final : Val)
    (spec : repeatTypedSpec calls owner = some (value,final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner)
      (fun t => t 0 = value ∧ t parserOwner = final) := by
  cases atomCall : calls.atom owner with
  | none => simp [repeatTypedSpec,atomCall] at spec
  | some packet =>
    obtain ⟨a,next⟩ := packet
    have atom := refines.atom owner a next atomCall
    cases a with
    | error message =>
      simp [repeatTypedSpec,atomCall] at spec
      obtain ⟨rfl,rfl⟩ := spec
      exact groupWeaken (repeatAtomError img invoke brace owner next message atom) (fun t ht => ⟨ht.1,ht.2.1⟩)
    | value kind lo hi =>
      cases peekCall : calls.peek next with
      | none => simp [repeatTypedSpec,atomCall,peekCall] at spec
      | some look =>
        have peeked := refines.peek next look peekCall
        have sound := classifyRepeatLook_sound look
        cases classification : classifyRepeatLook look with
        | plain =>
          rw [classification] at sound
          simp [repeatTypedSpec,atomCall,peekCall,classification] at spec
          obtain ⟨rfl,rfl⟩ := spec
          exact groupWeaken (repeatPlainExtended img invoke brace owner next (expr kind lo hi) look sound atom peeked)
            (fun t ht => ⟨ht.1,ht.2.1⟩)
        | simple off q =>
          rw [classification] at sound
          rw [sound] at peeked
          by_cases fits : off+1 < 18446744073709551616
          · cases bumpCall : calls.bump next ⟨off,q.character⟩ with
            | none => simp [repeatTypedSpec,atomCall,peekCall,classification,fits,bumpCall] at spec
            | some last =>
              have bumped := refines.bump next ⟨off,q.character⟩ last bumpCall
              cases suffixCall : calls.peek last with
              | none => simp [repeatTypedSpec,atomCall,peekCall,classification,fits,bumpCall,suffixCall] at spec
              | some suffix =>
                have peekSuffix := refines.peek last suffix suffixCall
                cases suffixValue : repeatSuffixSpec suffix (repeatOut kind lo hi q.low q.high off (off+1)) with
                | none => simp [repeatTypedSpec,atomCall,peekCall,classification,fits,bumpCall,suffixCall,suffixValue] at spec
                | some result =>
                  simp [repeatTypedSpec,atomCall,peekCall,classification,fits,bumpCall,suffixCall,suffixValue] at spec
                  obtain ⟨rfl,rfl⟩ := spec
                  rcases repeatSuffixSpec_cases suffix _ result suffixValue with ⟨plain,rfl⟩ | ⟨badOff,bad,look,badFits,rfl⟩
                  · exact groupWeaken (repeatSimple ready invoke brace owner next last kind lo hi off q suffix fits plain
                      atom peeked bumped peekSuffix) (fun t ht => ⟨ht.1,ht.2.1⟩)
                  · rw [look] at peekSuffix
                    exact groupWeaken (repeatSimpleBad ready absEq invoke brace owner next last kind lo hi off badOff q bad
                      fits badFits atom peeked bumped peekSuffix) (fun t ht => ⟨ht.1,ht.2.1⟩)
          · simp [repeatTypedSpec,atomCall,peekCall,classification,fits] at spec
        | braced off =>
          rw [classification] at sound
          rw [sound] at peeked
          cases braceCall : calls.brace next with
          | none => simp [repeatTypedSpec,atomCall,peekCall,classification,braceCall] at spec
          | some bpacket =>
            obtain ⟨b,last⟩ := bpacket
            have braced := refines.brace next b last braceCall
            cases b with
            | error msg =>
              simp [repeatTypedSpec,atomCall,peekCall,classification,braceCall] at spec
              obtain ⟨rfl,rfl⟩ := spec
              exact groupWeaken (repeatBraceError img invoke brace owner next last kind msg lo hi off atom peeked braced)
                (fun t ht => ⟨ht.1,ht.2.1⟩)
            | value low high stop =>
              cases suffixCall : calls.peek last with
              | none => simp [repeatTypedSpec,atomCall,peekCall,classification,braceCall,suffixCall] at spec
              | some suffix =>
                have peekSuffix := refines.peek last suffix suffixCall
                cases suffixValue : repeatSuffixSpec suffix (repeatOut kind lo hi low high off stop) with
                | none => simp [repeatTypedSpec,atomCall,peekCall,classification,braceCall,suffixCall,suffixValue] at spec
                | some result =>
                  simp [repeatTypedSpec,atomCall,peekCall,classification,braceCall,suffixCall,suffixValue] at spec
                  obtain ⟨rfl,rfl⟩ := spec
                  rcases repeatSuffixSpec_cases suffix _ result suffixValue with ⟨plain,rfl⟩ | ⟨badOff,bad,look,badFits,rfl⟩
                  · exact groupWeaken (repeatBraced ready invoke brace owner next last kind lo hi off low stop high suffix
                      plain atom peeked braced peekSuffix) (fun t ht => ⟨ht.1,ht.2.1⟩)
                  · rw [look] at peekSuffix
                    exact groupWeaken (repeatBracedBad ready absEq invoke brace owner next last kind lo hi off low stop badOff high bad
                      badFits atom peeked braced peekSuffix) (fun t ht => ⟨ht.1,ht.2.1⟩)

theorem repeatTyped_checked {img} (gate : repeatHintGate img = true)
    (calls : RepeatCalls) (invoke : Invoke) (brace : BraceCall)
    (refines : RepeatRefines calls invoke brace) (owner value final : Val)
    (spec : repeatTypedSpec calls owner = some (value,final)) :
    ∃ fuel, ∀ extra,
      checkedRepeat img invoke brace (fuel+extra) owner = some (value,final) := by
  have h := Bool.and_eq_true_iff.mp gate
  exact repeatCheckedRun h.1 (repeatTyped_returns (repeatReady h.1) h.2 calls invoke brace refines owner value final spec)

end RegexRel.OneReader.ParserGroup
