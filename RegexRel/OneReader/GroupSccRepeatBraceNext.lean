import RegexRel.OneReader.GroupSccRepeatBrace

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustParserNumber (parseNumber)
open RegexSourceLanguage (Policy)
open RustParserRepeat (Bounds)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem boundsNext (p : Policy) (sp : RustAstAdapter.Span) (j low : Nat) (high : Option Nat)
    (b : Bounds) (ok : ParserSites.bounds p sp j low high = .ok b) :
    b.next = j+1 := by
  cases high <;> simp only [ParserSites.bounds] at ok <;> split_ifs at ok <;> simp_all <;> cases ok <;> rfl

theorem closeSpecNext (p : Policy) (input : String) (i j low : Nat) (high : Option Nat)
    (b : Bounds) (ok : ParserSites.close p input i j low high = .ok b) :
    (Brace.closeSpec input (currentOffset input i) j low high p.maxRepeat).2 = b.next := by
  cases read : peek input j with
  | none => simp [ParserSites.close,read] at ok
  | some entry =>
    by_cases closed : entry.character = '}'
    · have bounded : ParserSites.bounds p (sourceSpan input i (j+1)) j low high = .ok b := by
        simpa [ParserSites.close,read,closed] using ok
      simp [Brace.closeSpec,read,closed,boundsNext p _ j low high b bounded]
    · simp [ParserSites.close,read,closed] at ok

theorem commaSpecNext (p : Policy) (word : p.wordMax = Decimal.maximum) (input : String)
    (i j low : Nat) (b : Bounds)
    (ok : (do let (hi,k) ← ParserSites.number p input (j+1); ParserSites.close p input i k low hi) = .ok b) :
    (Brace.commaSpec input (currentOffset input i) j low p.maxRepeat).2 = b.next := by
  rw [Brace.number_model p word] at ok
  cases scan : parseNumber input Decimal.maximum (j+1) with
  | error err => simp [Brace.numberModel,scan,Except.bind,bind] at ok
  | ok packet =>
    obtain ⟨hi,k⟩ := packet
    have h : ParserSites.close p input i k low hi = .ok b := by
      simpa [Brace.numberModel,scan,Except.bind,bind] using ok
    simpa [Brace.commaSpec,scan] using closeSpecNext p input i k low hi b h

theorem separatorSpecNext (p : Policy) (word : p.wordMax = Decimal.maximum) (input : String)
    (i j low : Nat) (b : Bounds)
    (ok : (match RustParserRecursive.nextChar input j with
      | some '}' => ParserSites.close p input i j low (some low)
      | some ',' => do let (hi,k) ← ParserSites.number p input (j+1); ParserSites.close p input i k low hi
      | _ => .error (ParserSites.delim input i j false)) = .ok b) :
    (Brace.separatorSpec input (currentOffset input i) j low p.maxRepeat).2 = b.next := by
  cases read : peek input j with
  | none => simp [RustParserRecursive.nextChar,read] at ok
  | some entry =>
    by_cases closed : entry.character = '}'
    · have h : ParserSites.close p input i j low (some low) = .ok b := by
        simpa [RustParserRecursive.nextChar,read,closed] using ok
      simpa [Brace.separatorSpec,read,closed] using closeSpecNext p input i j low (some low) b h
    · by_cases comma : entry.character = ','
      · have h : (do let (hi,k) ← ParserSites.number p input (j+1); ParserSites.close p input i k low hi) = .ok b := by
          simpa [RustParserRecursive.nextChar,read,comma] using ok
        simpa [Brace.separatorSpec,read,closed,comma] using commaSpecNext p word input i j low b h
      · simp [RustParserRecursive.nextChar,read,closed,comma] at ok

theorem bracedSpecNext (p : Policy) (word : p.wordMax = Decimal.maximum) (input : String) (i : Nat)
    (b : Bounds) (ok : ParserSites.braces p input i = .ok b) :
    (Brace.bracedSpec input i p.maxRepeat).2 = b.next := by
  unfold ParserSites.braces at ok
  rw [Brace.number_model p word] at ok
  cases scan : parseNumber input Decimal.maximum (i+1) with
  | error err => simp [Brace.numberModel,scan,Except.bind,bind] at ok
  | ok packet =>
    obtain ⟨low,j⟩ := packet
    cases low with
    | none => simp [Brace.numberModel,scan,Except.bind,bind] at ok
    | some lo =>
      simp only [Brace.numberModel,scan,Except.bind,bind] at ok
      simpa [Brace.bracedSpec,scan] using separatorSpecNext p word input i j lo b ok

/-- Independent success model specifies both the exact returned bounds
and the exact advanced cursor of the actual checked braced callback. -/
theorem checkedBraceSuccessAt {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (pos : Nat) (config : Val) (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound)
    (b : Bounds) (ok : ParserSites.braces policy input pos = .ok b) :
    ∃ nf bf, ∀ extra, checkedBraceCallback img policy.maxRepeat nf (bf+extra) (Owner input pos config) =
      some (Brace.acceptedValue b.lo b.hi (currentOffset input b.next), Owner input b.next config) := by
  obtain ⟨nf,bf,ran⟩ := checkedBraceCallback_at gate policy word input pos config e read len clen bytes
  exact ⟨nf,bf,fun extra => by
    simpa [ok,Brace.siteValue,bracedSpecNext policy word input pos b ok] using ran extra⟩

end RegexRel.OneReader.ParserGroup
