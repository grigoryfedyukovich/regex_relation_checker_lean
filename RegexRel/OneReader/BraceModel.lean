import RegexRel.OneReader.BraceEntry
import RegexRel.ParserSites

/-! Identification with the pre-existing ParserSites model, prior to the
outer parser's independent default-hint insertion. -/
namespace RegexRel.OneReader.Brace
open RustParserStream
open RustParserNumber (parseNumber scan)
open Decimal (optionVal okVal errVal syntaxValue encodeModel maximum)
open RegexSourceLanguage (Policy)
open ParserSites (Fault Result)
open RustParserRepeat (Bounds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def rawError (e : MatchCLI.Rejection) : Val :=
  match e with
  | .invalid e => syntaxValue e.message e.loc.start e.loc.stop
      (if e.advice = .general then FrontendErrors.absent else FrontendErrors.present (MatchCLI.help e.advice))
  | .declined e =>
      FrontendErrors.error (.node "Unsupported" []) e.message e.loc.start e.loc.stop
        (if e.tip = .general then FrontendErrors.absent else FrontendErrors.present (MatchCLI.hint e.tip))

def siteValue (input : String) : Result Bounds → Val
  | .ok b => acceptedValue b.lo b.hi (currentOffset input b.next)
  | .error e => errVal (rawError e.report)

def numberModel (input : String) (pos : Nat) : Result (Option Nat × Nat) :=
  match parseNumber input maximum pos with
  | .ok v => .ok v
  | .error e => .error (ParserSites.bad .countOverflow e.span Decimal.message .overflow)

theorem number_model (p : Policy) (word : p.wordMax = maximum) (input : String) (pos : Nat) :
    ParserSites.number p input pos = numberModel input pos := by
  rw [ParserSites.number,ParserSites.simulate,word]
  unfold numberModel parseNumber
  cases h : scan maximum 0 (input.toList.drop pos) with
  | error n => rfl
  | ok packet =>
    obtain ⟨n,v⟩ := packet
    simp [ParserSites.advance, Nat.add_eq_left]

theorem bounds_model (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) :
    boundsValue (currentOffset input i) (currentOffset input (j+1)) lo hi p.maxRepeat =
      siteValue input (ParserSites.bounds p (sourceSpan input i (j+1)) j lo hi) := by
  cases hi <;> simp only [boundsValue,ParserSites.bounds] <;> split_ifs <;>
    simp [siteValue,rawError,ParserSites.bad,ParserSites.decline,sourceSpan,MatchCLI.place,unsupportedValue] <;> rfl

theorem delim_model (input : String) (i j : Nat) (comma : Bool) :
    (match peek input j with
      | none => errVal (syntaxValue unterminatedMessage (currentOffset input i) input.utf8ByteSize)
      | some e => errVal (syntaxValue (MatchCLI.wrongClose comma e.character) e.offset (e.offset+e.character.utf8Size))) =
      siteValue input (.error (ParserSites.delim input i j comma)) := by
  cases read : peek input j with
  | none =>
    have h := (end_of_input input j).mp read
    have eq : currentOffset input input.toList.length = input.utf8ByteSize :=
      (bump_refuses_end input input.toList.length (Nat.le_refl _)).2
    simp [ParserSites.delim,RustParserRecursive.nextChar,read,siteValue,rawError,sourceSpan,
      MatchCLI.place,eq,unterminatedMessage,syntaxValue,FrontendErrors.absent]
  | some e =>
    obtain ⟨_,_,off,width,_⟩ := bump_success input j e read
    simp [ParserSites.delim,RustParserRecursive.nextChar,read,siteValue,rawError,RustParserRepeat.oneCharSpan,sourceSpan,
      MatchCLI.place,eq_comm,off,width,syntaxValue,FrontendErrors.absent]

theorem close_model (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) :
    (closeSpec input (currentOffset input i) j lo hi p.maxRepeat).1 =
      siteValue input (ParserSites.close p input i j lo hi) := by
  unfold closeSpec ParserSites.close
  have d := delim_model input i j true
  cases read : peek input j with
  | none => simp [read] at d ⊢; exact d
  | some e =>
    obtain ⟨_,_,_,width,_⟩ := bump_success input j e read
    simp only [read,Option.map_some] at d ⊢
    by_cases h : e.character = '}'
    · have one : '}'.utf8Size = 1 := by decide
      simp only [h,one] at width
      simp only [h,if_pos]
      rw [← width]
      exact bounds_model p input i j lo hi
    · simp [h]
      exact d

theorem comma_model (p : Policy) (word : p.wordMax = maximum) (input : String) (i j lo : Nat) :
    (commaSpec input (currentOffset input i) j lo p.maxRepeat).1 =
      siteValue input (do let (hi,k) ← ParserSites.number p input (j+1); ParserSites.close p input i k lo hi) := by
  rw [number_model p word]
  unfold commaSpec numberModel
  cases scan : parseNumber input maximum (j+1) with
  | error er => rfl
  | ok packet =>
    obtain ⟨hi,k⟩ := packet
    exact close_model p input i k lo hi

theorem separator_model (p : Policy) (word : p.wordMax = maximum) (input : String) (i j lo : Nat) :
    (separatorSpec input (currentOffset input i) j lo p.maxRepeat).1 =
      siteValue input (match RustParserRecursive.nextChar input j with
        | some '}' => ParserSites.close p input i j lo (some lo)
        | some ',' => do let (hi,k) ← ParserSites.number p input (j+1); ParserSites.close p input i k lo hi
        | _ => .error (ParserSites.delim input i j false)) := by
  unfold separatorSpec RustParserRecursive.nextChar
  have d := delim_model input i j false
  cases read : peek input j with
  | none => simpa [read] using d
  | some e =>
    by_cases h : e.character = '}'
    · simp [read,h]
      exact close_model p input i j lo (some lo)
    · by_cases c : e.character = ','
      · simp [read,c]
        exact comma_model p word input i j lo
      · simp only [read,Option.map_some,h,c,if_false]
        -- Both comparisons were refused, so the old model takes the fallback.
        split
        · rename_i eq
          exact (h (Option.some.inj eq)).elim
        · rename_i eq
          exact (c (Option.some.inj eq)).elim
        · simpa [read] using d

theorem existing_model (p : Policy) (word : p.wordMax = maximum) (input : String) (i : Nat) :
    (bracedSpec input i p.maxRepeat).1 = siteValue input (ParserSites.braces p input i) := by
  unfold bracedSpec ParserSites.braces
  rw [number_model p word]
  unfold numberModel
  cases scan : parseNumber input maximum (i+1) with
  | error er => rfl
  | ok packet =>
    obtain ⟨lo,j⟩ := packet
    cases lo with
    | none => rfl
    | some lo => exact separator_model p word input i j lo

theorem linked_existing {img : Array String} (ok : syntaxCheck img = true)
    (p : Policy) (word : p.wordMax = maximum) (input : String) (pos : Nat)
    (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ numberFuel bodyFuel, ∀ extra,
      runBracesFuelled img input pos p.maxRepeat numberFuel (bodyFuel+extra) =
        some (siteValue input (ParserSites.braces p input pos), owner input (bracedSpec input pos p.maxRepeat).2) := by
  obtain ⟨nf,bf,h⟩ := linked ok input pos p.maxRepeat e read len clen bytes
  exact ⟨nf,bf,fun extra => by rw [← existing_model p word]; exact h extra⟩

end RegexRel.OneReader.Brace
