module

public import RegexRel.SourceRelation.Checked.ClockSites

/-! Canonical bytes written by the native clock probes. Rows end in LF.
The decoder bounds the file and the decimal fields before arithmetic. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClockWire

open Clock (Site)
open ClockSites (Reading)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def label : Site → String
  | .parseStart => "parseStart"
  | .parseEnd => "parseEnd"
  | .buildStart => "buildStart"
  | .buildEnd => "buildEnd"
  | .searchStart => "searchStart"
  | .poll .head => "head"
  | .poll .edge => "edge"
  | .foundEnd => "foundEnd"
  | .stoppedEnd => "stoppedEnd"
  | .extractStart => "extractStart"
  | .extractEnd => "extractEnd"
  | .validateStart => "validateStart"
  | .validateEnd => "validateEnd"
  | .renderStart => "renderStart"
  | .renderEnd => "renderEnd"

def site : String → Option Site
  | "parseStart" => some .parseStart
  | "parseEnd" => some .parseEnd
  | "buildStart" => some .buildStart
  | "buildEnd" => some .buildEnd
  | "searchStart" => some .searchStart
  | "head" => some (.poll .head)
  | "edge" => some (.poll .edge)
  | "foundEnd" => some .foundEnd
  | "stoppedEnd" => some .stoppedEnd
  | "extractStart" => some .extractStart
  | "extractEnd" => some .extractEnd
  | "validateStart" => some .validateStart
  | "validateEnd" => some .validateEnd
  | "renderStart" => some .renderStart
  | "renderEnd" => some .renderEnd
  | _ => none

theorem label_spec (s : Site) :
    site (label s) = some s ∧ '\t' ∉ (label s).toList ∧ '\n' ∉ (label s).toList := by
  cases s with
  | poll g => cases g <;> decide
  | _ => decide

def decimal (cs : List Char) : Option Nat := do
  guard (cs.length ≤ 20)
  let n := Nat.ofDigitChars 10 cs 0
  guard (n < 2^64 ∧ cs = Nat.toDigits 10 n)
  return n

theorem decimal_roundtrip {n : Nat} (ok : n < 2^64) :
    decimal (Nat.toDigits 10 n) = some n := by
  have sz : (Nat.toDigits 10 n).length ≤ 20 :=
    (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)).mpr (by omega)
  simp only [decimal,guard,sz,↓reduceIte,pure,Bind.bind,Option.bind_some,Nat.ofDigitChars_ten_toDigits,ok,and_self]

theorem decimal_iff {cs : List Char} {n : Nat} :
    decimal cs = some n ↔ n < 2^64 ∧ cs = Nat.toDigits 10 n := by
  constructor
  · intro h
    unfold decimal at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,checked,ret⟩ := Option.bind_eq_some_iff.mp h
    have info : Nat.ofDigitChars 10 cs 0 < 2^64 ∧ cs = Nat.toDigits 10 (Nat.ofDigitChars 10 cs 0) := by
      by_contra bad
      simp only [guard,ite_eq_right bad,reduceCtorEq] at checked
    obtain rfl : Nat.ofDigitChars 10 cs 0 = n := Option.some.inj ret
    exact info
  · rintro ⟨ok,rfl⟩
    exact decimal_roundtrip ok

theorem digit_separated (n : Nat) (c : Char) (hc : c.val.toNat < 48) :
    c ∉ Nat.toDigits 10 n := by
  have digit : ∀ k : Nat, k < 10 → c ≠ k.digitChar := by
    intro k hk eq
    subst c
    change k.digitChar.toNat < 48 at hc
    rw [Nat.toNat_digitChar_of_lt_ten hk] at hc
    omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
    split
    · simp [digit n (by omega)]
    · simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨ih _ (by omega),digit _ (by omega)⟩

def origin : Option Nat → List Char
  | none => ['-']
  | some n => Nat.toDigits 10 n

def readOrigin (cs : List Char) : Option (Option Nat) :=
  if cs = ['-'] then some none else some <$> decimal cs

theorem origin_roundtrip {o : Option Nat} (ok : ∀ t ∈ o, t < 2^64) :
    readOrigin (origin o) = some o := by
  cases o with
  | none => rfl
  | some t =>
    have diff : Nat.toDigits 10 t ≠ ['-'] := by
      intro h
      exact digit_separated t '-' (by decide) (by rw [h]; simp)
    simp [readOrigin,origin,diff,decimal_roundtrip (ok t rfl)]

def fields (e : Reading) : List (List Char) :=
  [(label e.site).toList,Nat.toDigits 10 e.ticks,origin e.origin]

def line (e : Reading) := ['\t'].intercalate (fields e)

def encode (es : List Reading) : ByteArray :=
  (String.ofList (['\n'].intercalate (es.map line ++ [[]]))).toUTF8

def Fits (e : Reading) : Prop := e.ticks < 2^64 ∧ ∀ t ∈ e.origin, t < 2^64

def valid (e : Reading) : Bool := decide (e.ticks < 2^64) && e.origin.all (· < 2^64)

theorem valid_iff (e : Reading) : valid e = true ↔ Fits e := by
  cases e with
  | mk s t o => cases o <;> simp [valid,Fits]

theorem field_separated (e : Reading) (c : Char) (choice : c = '\t' ∨ c = '\n') :
    ∀ part ∈ fields e, c ∉ part := by
  have low : c.val.toNat < 48 := by rcases choice with rfl|rfl <;> decide
  intro part mem
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rcases choice with rfl | rfl
    · exact (label_spec e.site).2.1
    · exact (label_spec e.site).2.2
  · exact digit_separated _ _ low
  · cases e.origin with
    | none => rcases choice with rfl|rfl <;> decide
    | some t => exact digit_separated _ _ low

theorem line_separated (e : Reading) : '\n' ∉ line e := by
  have sep := field_separated e '\n' (.inr rfl)
  simp [line,fields] at sep ⊢
  exact sep

def row (cs : List Char) : Option Reading := do
  let [a,b,c] := cs.splitOn '\t' | none
  return ⟨← site (String.ofList a),← decimal b,← readOrigin c⟩

theorem row_roundtrip {e : Reading} (ok : Fits e) : row (line e) = some e := by
  unfold row line
  rw [List.splitOn_intercalate _ (field_separated e '\t' (.inl rfl)) (by simp [fields])]
  simp [fields,(label_spec e.site).1,decimal_roundtrip ok.1,origin_roundtrip ok.2]

def parse (s : String) := ((s.toList.splitOn '\n').dropLast).mapM row

theorem parse_lines {es : List Reading} (ok : ∀ e ∈ es, Fits e) :
    parse (String.ofList (['\n'].intercalate (es.map line ++ [[]]))) = some es := by
  have sep : ∀ l ∈ es.map line ++ [[]], '\n' ∉ l := by
    intro l hl
    simp only [List.mem_append,List.mem_map,List.mem_singleton] at hl
    rcases hl with ⟨e,_,rfl⟩|rfl
    · exact line_separated e
    · simp
  unfold parse
  rw [String.toList_ofList,List.splitOn_intercalate _ sep (by simp)]
  simp only [List.dropLast_concat]
  clear sep
  induction es with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.forall_mem_cons] at ok
    simp [List.mapM_cons,row_roundtrip ok.1,ih ok.2]

def read (bs : ByteArray) : Option (List Reading) := do
  guard (bs.size ≤ 1048576)
  let s ← String.fromUTF8? bs
  let es ← parse s
  guard (es.all valid ∧ bs = encode es)
  return es

theorem read_iff (bs : ByteArray) (es : List Reading) :
    read bs = some es ↔ bs.size ≤ 1048576 ∧ bs = encode es ∧ ∀ e ∈ es, Fits e := by
  constructor
  · intro h
    unfold read at h
    obtain ⟨_,bound,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,ret⟩ := Option.bind_eq_some_iff.mp h
    have b : bs.size ≤ 1048576 := by by_contra bad; simp [guard,bad] at bound
    have a : xs.all valid = true ∧ bs = encode xs := by by_contra bad; simp only [guard,ite_eq_right bad,reduceCtorEq] at ok
    obtain rfl : xs = es := Option.some.inj ret
    exact ⟨b,a.2,fun e mem => (valid_iff e).mp (List.all_eq_true.mp a.1 e mem)⟩
  · rintro ⟨b,rfl,ok⟩
    have all : es.all valid = true := List.all_eq_true.mpr fun e mem => (valid_iff e).mpr (ok e mem)
    have txt := (MatchJSON.utf8_iff (encode es) _).mpr (show encode es = _ from rfl)
    unfold read
    rw [txt]
    simp only [guard,b,↓reduceIte,Bind.bind,pure,Option.bind_some]
    rw [parse_lines ok]
    simp only [all,and_self,↓reduceIte,Option.bind_some]

theorem unique_bytes {a b : ByteArray} {es : List Reading}
    (left : read a = some es) (right : read b = some es) : a = b :=
  ((read_iff ..).mp left).2.1.trans ((read_iff ..).mp right).2.1.symm

theorem empty_iff (bs : ByteArray) : read bs = some [] ↔ bs = ByteArray.empty := by
  rw [read_iff]
  change _ ∧ bs = ByteArray.empty ∧ _ ↔ _
  exact ⟨fun h => h.2.1,fun h => ⟨by rw [h]; decide,h,by simp⟩⟩

end RegexRel.SourceRelation.Checked.ClockWire
