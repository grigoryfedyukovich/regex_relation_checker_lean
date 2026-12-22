module

public import RegexRel.SourceMatch.ConfigStart

/-! A flat TOML profile for reproducible command receipts. Decode a subset
before the captured visitor, without taking an externally supplied field
map. Unsupported syntax rejects the receipt. Only read and validation errors
are presented as configuration errors to the modeled process. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ConfigDocument

open RegexConfig (Value)
open MatchRelG3ConfigFile (Entries deserialize)
open MatchRelG3CliEndpoint (wordMax)

def decimal (s : String) : Option Int := do
  guard (s.utf8ByteSize ≤ 20)
  let i ← s.toInt?
  guard (toString i = s ∧ -(2^63 : Int) ≤ i ∧ i < 2^63)
  return i

theorem decimal_iff (s : String) (i : Int) :
    decimal s = some i ↔ s.utf8ByteSize ≤ 20 ∧ s.toInt? = some i ∧
      toString i = s ∧ -(2^63 : Int) ≤ i ∧ i < 2^63 := by
  unfold decimal
  by_cases len : s.utf8ByteSize ≤ 20
  · cases h : s.toInt? with
    | none => simp [guard,len]
    | some v =>
      by_cases ok : toString v = s ∧ -(2^63 : Int) ≤ v ∧ v < 2^63
      · simp only [guard,len,ok,↓reduceIte,Bind.bind,pure,Option.bind_some,Option.some.injEq,true_and]
        exact ⟨fun e => ⟨e,e ▸ ok⟩,And.left⟩
      · simp only [guard,len,ok,↓reduceIte,Bind.bind,pure,Option.bind_some,Option.some.injEq,true_and]
        constructor
        · intro h; contradiction
        · rintro ⟨rfl,h⟩; contradiction
  · simp [guard,len]

theorem unique_decimal {x y : String} {i : Int}
    (left : decimal x = some i) (right : decimal y = some i) : x = y :=
  ((decimal_iff ..).mp left).2.2.1.symm.trans ((decimal_iff ..).mp right).2.2.1

def atom : String → Option Value
  | "\"ascii\"" | "'ascii'" => some (.text "ascii")
  | "\"unicode\"" | "'unicode'" => some (.text "unicode")
  | "true" => some (.boolean true)
  | "false" => some (.boolean false)
  | other => Value.integer <$> decimal other

/-- Only spaces and tabs may be trimmed. LF is the record separator. -/
def clean (line : String) : Bool :=
  line.toList.all fun c => c == '\t' || (' ' ≤ c && c ≤ '~')

def parts (line : String) : String :=
  (((line.splitOn "#").headD "").trimAscii).toString

def readLine (line : String) : Option Entries := do
  guard (clean line)
  let body := parts line
  if body.isEmpty then return []
  let [key,token] := body.splitOn "=" | none
  let v ← atom token.trimAscii.copy
  return [(key.trimAscii.copy,v)]

def Row (line : String) (xs : Entries) : Prop :=
  clean line = true ∧
    ((parts line).isEmpty = true ∧ xs = [] ∨
      (parts line).isEmpty = false ∧ ∃ key token v,
      (parts line).splitOn "=" = [key,token] ∧ atom token.trimAscii.copy = some v ∧
      xs = [(key.trimAscii.copy,v)])

theorem readLine_iff (line : String) (xs : Entries) :
    readLine line = some xs ↔ Row line xs := by
  unfold readLine Row
  cases h : clean line with
  | false => simp [guard]
  | true =>
    cases b : (parts line).isEmpty with
    | true => simp [guard,b,eq_comm]
    | false =>
      simp only [guard,↓reduceIte,b,Bool.false_eq_true,false_and,false_or,true_and,Bind.bind,
        Option.bind_some,pure]
      cases (parts line).splitOn "=" with
      | nil => simp
      | cons key tail =>
        cases tail with
        | nil => simp
        | cons token rest =>
          cases rest with
          | cons => simp
          | nil =>
            cases a : atom token.trimAscii.copy <;> simp [a,eq_comm]

def readRows : List String → Option Entries
  | [] => some []
  | line :: rest => do
    let xs ← readLine line
    let ys ← readRows rest
    return xs ++ ys

inductive Rows : List String → Entries → Prop
  | nil : Rows [] []
  | cons {l ls xs ys} : Row l xs → Rows ls ys → Rows (l :: ls) (xs ++ ys)

theorem readRows_iff (ls : List String) (entries : Entries) :
    readRows ls = some entries ↔ Rows ls entries := by
  induction ls generalizing entries with
  | nil =>
    constructor
    · simp [readRows]
      exact fun h => h ▸ Rows.nil
    · intro h; cases h; rfl
  | cons l ls ih =>
    constructor
    · intro h
      rw [readRows] at h
      obtain ⟨xs,first,tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,more,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact .cons ((readLine_iff ..).mp first) ((ih _).mp more)
    · intro h
      cases h with
      | cons first more => simp [readRows,(readLine_iff ..).mpr first,(ih _).mpr more]

theorem rows_unique {ls : List String} {xs ys : Entries}
    (x : Rows ls xs) (y : Rows ls ys) : xs = ys :=
  Option.some.inj (((readRows_iff ..).mpr x).symm.trans ((readRows_iff ..).mpr y))

def decode (s : String) : Option (Entries × RegexConfig.Config) := do
  let lines := s.splitOn "\n"
  guard (lines.length ≤ 256)
  let fields ← readRows lines
  let .ok cfg := deserialize wordMax fields | none
  return (fields,cfg)

theorem decode_iff (s : String) (fields : Entries) (cfg : RegexConfig.Config) :
    decode s = some (fields,cfg) ↔ (s.splitOn "\n").length ≤ 256 ∧
      Rows (s.splitOn "\n") fields ∧ RegexConfig.loadRaw wordMax (.ok fields) = .ok cfg := by
  unfold decode
  rw [← readRows_iff,← MatchRelG3ConfigFile.captured_deserialize_exact]
  by_cases fits : (s.splitOn "\n").length ≤ 256
  · simp only [guard,fits,↓reduceIte,Bind.bind,pure,Option.bind_some,true_and]
    cases readRows (s.splitOn "\n") with
    | none => simp
    | some f =>
      cases h : deserialize wordMax f <;> simp [h] <;> rintro rfl <;> simp [h]
  · simp [guard,fits]

theorem unique_fields {seen : List String} {initial cfg : RegexConfig.Config} {fields : Entries}
    (ok : RegexConfig.fileFields wordMax fields seen initial = .ok cfg) :
    (fields.map Prod.fst).Nodup ∧ ∀ k ∈ fields.map Prod.fst, k ∉ seen := by
  induction fields generalizing seen initial with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨k,v⟩ := entry
    rw [RegexConfig.fileFields] at ok
    by_cases present : seen.contains k = true
    · rw [ite_eq_left present] at ok
      contradiction
    · rw [ite_eq_right present] at ok
      cases h : RegexConfig.fileField wordMax k v initial with
      | error => rw [h] at ok; contradiction
      | ok next =>
        rw [h] at ok
        obtain ⟨distinct,free⟩ := ih (seen := k :: seen) (initial := next) ok
        simp only [List.map_cons,List.nodup_cons,List.mem_cons]
        refine ⟨⟨fun mem => free k mem (by simp),distinct⟩,?_⟩
        intro x hx
        rcases hx with rfl | mem
        · simpa using present
        · exact fun old => free x mem (List.mem_cons_of_mem _ old)

theorem no_duplicate {s fields cfg} (ok : decode s = some (fields,cfg)) :
    (fields.map Prod.fst).Nodup :=
  (unique_fields (seen := []) (initial := RegexConfig.defaults)
    (fields := fields) (cfg := cfg) ((decode_iff ..).mp ok).2.2).1

theorem rejects_duplicate {s fields} (read : Rows (s.splitOn "\n") fields)
    (dup : ¬ (fields.map Prod.fst).Nodup) : decode s = none := by
  cases h : decode s with
  | none => rfl
  | some pair =>
    obtain ⟨actual,c⟩ := pair
    have eq := rows_unique read ((decode_iff ..).mp h).2.1
    exact absurd (eq.symm ▸ no_duplicate h) dup

end RegexRel.SourceRelation.Checked.ConfigDocument
