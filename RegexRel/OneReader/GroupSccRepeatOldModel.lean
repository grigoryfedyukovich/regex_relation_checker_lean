import RegexRel.OneReader.GroupSccRepeatDecoded
import RegexRel.OneReader.GroupSccRepeatModel
import RegexRel.OneReader.GroupSccRepeatBraceNext
import RegexRel.OneReader.CharSets

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

mutual
/-- Value-memory AST encoding retaining every model constructor, payload and
span, unlike the earlier spine-only packExpr. -/
def modelKind : Expr → Val
  | .empty _ => .node "Empty" []
  | .literal scalar _ => .node "Literal" [.char (Char.ofNat scalar.val)]
  | .charSet set _ => .node "CharSet" [CharSets.charset set.val]
  | .anchorStart _ => .node "AnchorStart" []
  | .anchorEnd _ => .node "AnchorEnd" []
  | .concat xs _ => .node "Concat" [.node "slice" (modelValues xs)]
  | .alt xs _ => .node "Alt" [.node "slice" (modelValues xs)]
  | .repeat x lo hi _ => .node "Repeat"
      [.node "Box" [expr (modelKind x) x.span.start x.span.stop],.nat lo,option (hi.map Val.nat)]
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; all_goals omega
def modelValues : List Expr → List Val
  | [] => []
  | e::es => expr (modelKind e) e.span.start e.span.stop :: modelValues es
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; all_goals omega
end

def modelValue (e : Expr) : Val := expr (modelKind e) e.span.start e.span.stop

theorem modelValues_eq (xs : List Expr) : modelValues xs = xs.map modelValue := by
  induction xs with
  | nil => rw [modelValues]; rfl
  | cons e es ih => rw [modelValues,ih]; rfl

/-- Direct call contracts; no quantifier or repetition result is assumed.
Only compiler cursor services and the separate model braced parser are
mentioned. Atom is discharged by the recursive SCC caller, separately. -/
structure RepeatCursorRefines (calls : RepeatCalls) (policy : Policy) (input : String) (config : Val) (pos : Nat) : Prop where
  peek : ∀ i, i ≤ input.toList.length → calls.peek (Owner input i config) = some (RustParserStream.peek input i)
  bump : ∀ i e, RustParserStream.peek input i = some e → calls.bump (Owner input i config) e = some (Owner input (i+1) config)
  braceOk : ∀ off b, RustParserStream.peek input pos = some ⟨off,'{'⟩ → ParserSites.braces policy input pos = .ok b →
    calls.brace (Owner input pos config) = some (.value b.lo b.hi (currentOffset input b.next),Owner input b.next config)
  braceErr : ∀ off err, RustParserStream.peek input pos = some ⟨off,'{'⟩ → ParserSites.braces policy input pos = .error err →
    ∃ final, calls.brace (Owner input pos config) = some (.error (Brace.rawError err.report),final)

def modelRepeatedAnswer (input : String) (config : Val) (r : ParserSites.Result (Expr × Nat))
    (value final : Val) : Prop :=
  match r with
  | .error err => value = .node "Err" [Brace.rawError err.report]
  | .ok (e,next) => value = .node "Ok" [modelValue e] ∧ final = Owner input next config

theorem modelPlain (policy : Policy) (input : String) (pos : Nat) (body : Expr)
    (plain : NoQuantifierLook (peek input pos)) : ParserSites.repeatAt policy input body pos = .ok (body,pos) := by
  cases h : peek input pos with
  | none => simp [ParserSites.repeatAt,ParserSites.quant,RustParserRecursive.nextChar,h,Except.bind,bind,pure,Except.pure]
  | some e =>
    rw [h] at plain
    obtain ⟨a,b,c,d⟩ := plain
    have a' : e.character ≠ '*' := by intro he; apply a; rw [he]; decide
    have b' : e.character ≠ '+' := by intro he; apply b; rw [he]; decide
    have c' : e.character ≠ '?' := by intro he; apply c; rw [he]; decide
    have d' : e.character ≠ '{' := by intro he; apply d; rw [he]; decide
    unfold ParserSites.repeatAt ParserSites.quant RustParserRecursive.nextChar
    simp only [h,Option.map_some]
    split <;> simp_all [Except.bind,Except.pure,bind,pure]

theorem asciiOffFits (input : String) (pos off : Nat) (c : Char)
    (read : peek input pos = some ⟨off,c⟩) (ascii : c.utf8Size=1)
    (bytes : input.utf8ByteSize < 2^64) : off+1 < 2^64 ∧ currentOffset input (pos+1) = off+1 := by
  have ending := (bump_success input pos ⟨off,c⟩ read).2.2.2.1
  change currentOffset input (pos+1) = off+c.utf8Size at ending
  rw [ascii] at ending
  exact ⟨by rw [←ending]; exact lt_of_le_of_lt (offset_bounded input (pos+1)) bytes,ending⟩

theorem repeatModelSuffix (input : String) (pos : Nat) (success : Val)
    (bytes : input.utf8ByteSize < 2^64) :
    repeatSuffixSpec (peek input pos) success =
      some (match ParserSites.suffixAt input pos with
            | none => .node "Ok" [success]
            | some f => .node "Err" [Brace.rawError f.report]) := by
  have sound := classifyRepeatLook_sound (peek input pos)
  cases c : classifyRepeatLook (peek input pos) with
  | plain =>
    rw [c] at sound
    simp [repeatSuffixSpec,c,noSuffixModel input pos sound]
  | simple off q =>
    rw [c] at sound
    have one : q.character.utf8Size = 1 := by cases q <;> rfl
    have fits := (asciiOffFits input pos off q.character sound one bytes).1
    have model := repeatSuffix_model input pos off (suffixOfSimple q) (by simpa [suffixOfSimple_char] using sound)
    change off+1 < 18446744073709551616 at fits
    cases ms : ParserSites.suffixAt input pos with
    | none => simp [ms] at model
    | some fault => simp [repeatSuffixSpec,c,fits,ms] at model ⊢; exact model.symm
  | braced off =>
    rw [c] at sound
    have fits := (asciiOffFits input pos off '{' sound rfl bytes).1
    have model := repeatSuffix_model input pos off .braces sound
    change off+1 < 18446744073709551616 at fits
    cases ms : ParserSites.suffixAt input pos with
    | none => simp [ms] at model
    | some fault => simp [repeatSuffixSpec,c,fits,ms] at model ⊢; exact model.symm

theorem repeatOut_model (input : String) (body : Expr) (pos off : Nat) (b : Bounds)
    (before : body.span.start ≤ currentOffset input pos)
    (ends : body.span.stop ≤ currentOffset input pos) (atOff : off = currentOffset input pos)
    (later : pos ≤ b.next) :
    repeatOut (modelKind body) body.span.start body.span.stop b.lo b.hi off (currentOffset input b.next) =
      modelValue (RustParserRepeat.repeated input body b) := by
  have after : body.span.stop ≤ currentOffset input b.next :=
    le_trans ends (span_valid input pos b.next later).1
  rw [repeatOut_ordered _ _ _ _ _ _ _ (by omega) after]
  simp [modelValue,RustParserRepeat.repeated,modelKind,RustAstAdapter.Expr.span]

/-- For an arbitrary model child AST, all continuation branches of the real
parse_repeat agree with ParserSites.repeatAt. The premise is a single atom
callee result, not the repeat result. Exact cursors are preserved on every
success and raw diagnostic fields on every failure. -/
theorem repeatTyped_oldModel (calls : RepeatCalls) (policy : Policy) (input : String)
    (config initial : Val) (body : Expr) (pos : Nat)
    (services : RepeatCursorRefines calls policy input config pos)
    (atom : calls.atom initial = some (.value (modelKind body) body.span.start body.span.stop,Owner input pos config))
    (before : body.span.start ≤ currentOffset input pos) (ends : body.span.stop ≤ currentOffset input pos)
    (posBound : pos ≤ input.toList.length) (bytes : input.utf8ByteSize < 2^64) :
    ∃ value final, repeatTypedSpec calls initial = some (value,final) ∧
      modelRepeatedAnswer input config (ParserSites.repeatAt policy input body pos) value final := by
  have sound := classifyRepeatLook_sound (peek input pos)
  cases c : classifyRepeatLook (peek input pos) with
  | plain =>
    rw [c] at sound
    refine ⟨.node "Ok" [modelValue body],Owner input pos config,?_,?_⟩
    · simp [repeatTypedSpec,atom,services.peek pos posBound,c,modelValue]
    · simp [modelPlain policy input pos body sound,modelRepeatedAnswer,modelValue]
  | simple off q =>
    rw [c] at sound
    have one : q.character.utf8Size = 1 := by cases q <;> rfl
    have nextBound : pos+1 ≤ input.toList.length := Nat.succ_le_of_lt (bump_success input pos ⟨off,q.character⟩ sound).2.1
    obtain ⟨fits,ending⟩ := asciiOffFits input pos off q.character sound one bytes
    have atOff := (bump_success input pos ⟨off,q.character⟩ sound).2.2.1
    let b : Bounds := ⟨q.low,q.high,pos+1,false⟩
    have joined := repeatOut_model input body pos off b before ends atOff (by simp [b])
    simp only [b] at joined
    rw [ending] at joined
    have suff := repeatModelSuffix input (pos+1) (modelValue (RustParserRepeat.repeated input body b)) bytes
    change off+1 < 18446744073709551616 at fits
    refine ⟨(match ParserSites.suffixAt input (pos+1) with
      | none => .node "Ok" [modelValue (RustParserRepeat.repeated input body b)]
      | some f => .node "Err" [Brace.rawError f.report]),Owner input (pos+1) config,?_,?_⟩
    · simp [repeatTypedSpec,atom,services.peek pos posBound,c,fits,services.bump pos ⟨off,q.character⟩ sound,services.peek (pos+1) nextBound,joined,show repeatSuffixSpec (peek input (pos+1)) (modelValue (RustParserRepeat.repeated input body ⟨q.low,q.high,pos+1,false⟩)) = _ from suff]
    · cases hs : ParserSites.suffixAt input (pos+1) <;>
        simp [ParserSites.repeatAt,simpleQuantModel policy input pos off q sound,hs,modelRepeatedAnswer,
          b,Except.bind,bind,pure,Except.pure] <;> rfl
  | braced off =>
    rw [c] at sound
    cases h : ParserSites.braces policy input pos with
    | error err =>
      obtain ⟨final,ran⟩ := services.braceErr off err sound h
      exact ⟨.node "Err" [Brace.rawError err.report],final,by simp [repeatTypedSpec,atom,services.peek pos posBound,c,ran],
        by simp [modelRepeatedAnswer,repeatBraced_modelError policy input body pos off err sound h]⟩
    | ok b =>
      have atOff := (bump_success input pos ⟨off,'{'⟩ sound).2.2.1
      have inRange : pos < input.toList.length := by
        have h := (bump_success input pos ⟨off,'{'⟩ sound).2.1
        omega
      have model := ParserSites.braces_eq policy input pos
      rw [h] at model
      obtain ⟨progress,nextBound⟩ := RustParserRepeat.braced_progress policy input pos b inRange model.symm
      have joined := repeatOut_model input body pos off b before ends atOff (by omega)
      have suff := repeatModelSuffix input b.next (modelValue (RustParserRepeat.repeated input body b)) bytes
      refine ⟨(match ParserSites.suffixAt input b.next with
        | none => .node "Ok" [modelValue (RustParserRepeat.repeated input body b)]
        | some f => .node "Err" [Brace.rawError f.report]),Owner input b.next config,?_,?_⟩
      · simp [repeatTypedSpec,atom,services.peek pos posBound,c,services.braceOk off b sound h,services.peek b.next nextBound,joined,suff]
      · cases hs : ParserSites.suffixAt input b.next <;>
          simp [ParserSites.repeatAt,ParserSites.quant,RustParserRecursive.nextChar,sound,h,hs,modelRepeatedAnswer,
            Except.map,Except.bind,bind,pure,Except.pure] <;> rfl

theorem repeatTyped_atomError (calls : RepeatCalls) (initial final : Val) (err : ParserSites.Fault)
    (atom : calls.atom initial = some (.error (Brace.rawError err.report),final)) :
    repeatTypedSpec calls initial =
      some (.node "Err" [Brace.rawError err.report],final) := by simp [repeatTypedSpec,atom]

end RegexRel.OneReader.ParserGroup
