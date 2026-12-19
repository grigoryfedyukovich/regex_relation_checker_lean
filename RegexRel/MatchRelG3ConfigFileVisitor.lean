module

public import RegexRel.MatchRelG3ConfigFileCaptured

@[expose] public section
namespace RegexRel.MatchRelG3ConfigFile

open RegexConfig (Config Error Value readNat)

inductive Slot where
  | alphabet | states | timeout | repetition | dot | exit
  deriving DecidableEq

def Keys.lookup (keys : Keys) (name : String) : Option Slot :=
  if name = keys.alphabet then some .alphabet
  else if name = keys.states then some .states
  else if name = keys.timeout then some .timeout
  else if name = keys.repetition then some .repetition
  else if name = keys.dot then some .dot
  else if name = keys.exit then some .exit
  else none

/-- Typed `MapAccess::next_value` results use the native field widths. The
caller supplies decoded TOML values, including the order of keys. -/
def readSlot (wordMax : Nat) (slot : Slot) (name : String) (value : Value) (config : Config) :
    Except Error Config := do
  match slot with
  | .alphabet =>
    match value with
    | .text token =>
      if token = asciiName then .ok { config with alphabet := .ascii }
      else if token = unicodeName then .ok { config with alphabet := .unicode }
      else .error (.wrongType name)
    | _ => .error (.wrongType name)
  | .states => return { config with maxProductStates := ← readNat wordMax name value }
  | .timeout => return { config with timeoutMs := ← readNat (2 ^ 64 - 1) name value }
  | .repetition => return { config with maxRepeat := ← readNat wordMax name value }
  | .dot =>
    match value with
    | .boolean enabled => .ok { config with dotMatchesNewline := enabled }
    | _ => .error (.wrongType name)
  | .exit =>
    match value with
    | .integer code =>
      if -(2 ^ 31 : Int) ≤ code ∧ code < 2 ^ 31 then .ok { config with ciExitCode := code }
      else .error (.numericRange name)
    | _ => .error (.wrongType name)

/-- The generated visitor rejects a duplicate before reading its value.
Eagerly storing each slot over defaults is the projection of its final
`Some`-over-default merge when all accepted keys are distinct. -/
def visit (keys : Keys) (wordMax : Nat) (config : Config) (seen : List String) :
    List (String × Value) → Except Error Config
  | [] => .ok config
  | (name, value) :: rest => do
    match keys.lookup name with
    | none => .error (.unknownKey name)
    | some slot =>
      if seen.contains name then .error (.duplicateKey name)
      else
        let updated ← readSlot wordMax slot name value config
        visit keys wordMax updated (name :: seen) rest

theorem field_value_exact (wordMax : Nat) (name : String) (value : Value) (config : Config) :
    (match capturedKeys.lookup name with
      | none => .error (.unknownKey name)
      | some slot => readSlot wordMax slot name value config) =
      RegexConfig.fileField wordMax name value config := by
  by_cases a : name = "alphabet"
  · subst name
    cases value with
    | text token =>
      by_cases ascii : token = "ascii"
      · subst token; rfl
      · by_cases unicode : token = "unicode"
        · subst token; rfl
        · simp [Keys.lookup, capturedKeys, readSlot, asciiName, unicodeName,
            RegexConfig.fileField, ascii, unicode]
          rfl
    | integer _ => rfl
    | boolean _ => rfl
    | other => rfl
  · by_cases b : name = "max_product_states"
    · subst name; rfl
    · by_cases c : name = "timeout_ms"
      · subst name; rfl
      · by_cases d : name = "max_repeat"
        · subst name; rfl
        · by_cases e : name = "dot_matches_newline"
          · subst name; rfl
          · by_cases f : name = "ci_exit_code"
            · subst name; rfl
            · simp [Keys.lookup, capturedKeys, RegexConfig.fileField, a, b, c, d, e, f]
              rfl

theorem visit_exact (wordMax : Nat) (entries : List (String × Value))
    (config : Config) (seen : List String)
    (known : ∀ name ∈ seen, (capturedKeys.lookup name).isSome) :
    visit capturedKeys wordMax config seen entries = RegexConfig.fileFields wordMax entries seen config := by
  induction entries generalizing seen config with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name, value⟩ := entry
    have valueEq := field_value_exact wordMax name value config
    cases found : capturedKeys.lookup name with
    | none =>
      have absent : seen.contains name = false := by
        cases present : seen.contains name with
        | false => rfl
        | true =>
          have valid := known name (List.contains_iff_mem.mp present)
          simp [found] at valid
      simp only [visit, RegexConfig.fileFields, found, absent, Bool.false_eq_true, ↓reduceIte] at valueEq ⊢
      rw [← valueEq]
      rfl
    | some slot =>
      simp only [visit, RegexConfig.fileFields, found] at valueEq ⊢
      cases duplicate : seen.contains name with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← valueEq]
        cases result : readSlot wordMax slot name value config with
        | error err => rfl
        | ok updated =>
          exact ih updated (name :: seen) (by
            intro item present
            rcases List.mem_cons.mp present with equal | earlier
            · subst item
              exact Option.isSome_iff_exists.mpr ⟨slot, found⟩
            · exact known item earlier)
      | true =>
        simp only [↓reduceIte]
        rfl

def deserialize (wordMax : Nat) (entries : List (String × Value)) : Except Error Config :=
  visit capturedKeys wordMax MatchRelG3Config.captured.defaults [] entries

/-- Exact typed map boundary, including absent fields and failure precedence
in the order supplied to the Serde visitor. -/
theorem captured_deserialize_exact (wordMax : Nat) (entries : List (String × Value)) :
    deserialize wordMax entries = RegexConfig.loadRaw wordMax (.ok entries) := by
  exact visit_exact wordMax entries _ [] (by simp)

end RegexRel.MatchRelG3ConfigFile
