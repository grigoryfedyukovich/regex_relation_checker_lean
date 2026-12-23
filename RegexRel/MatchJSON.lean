module

public import Init
public import Init.Data.Nat.ToString
public import Init.Data.ByteArray.Lemmas
public import RegexRel.AnalysisGateway
public import RegexRel.Outer

@[expose] public section

namespace RegexRel.MatchJSON

abbrev Text := List Char
def quote : Char := '"'
def slash : Char := '\\'

def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n + 87)

def unhex (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n-87)
  else none

theorem hex_round : ∀ i : Fin 16, unhex (hex i.val) = some i.val := by decide +kernel

theorem hex_lower : ∀ i : Fin 16,
    ('0' ≤ hex i.val ∧ hex i.val ≤ '9') ∨ ('a' ≤ hex i.val ∧ hex i.val ≤ 'f') := by
  decide +kernel

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def unicodeTail (n : Nat) : Text := ['u','0','0',hex (n / 16),hex (n % 16)]

def readPair (a b : Char) (xs : Text) : Option (Char × Text) := do
  let x ← unhex a
  let y ← unhex b
  return (Char.ofNat (x*16 + y),xs)

theorem pair_inverse (n : Nat) (h : n < 256) (xs : Text) :
    readPair (hex (n/16)) (hex (n%16)) xs = some (Char.ofNat n,xs) := by
  have a : unhex (hex (n/16)) = some (n/16) := hex_round ⟨_,by omega⟩
  have b : unhex (hex (n%16)) = some (n%16) := hex_round ⟨_,by omega⟩
  have eq : n/16*16 + n%16 = n := by omega
  simp [readPair,a,b,eq]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def control (n : Nat) : Text :=
  if n = 8 then ['b'] else if n = 9 then ['t'] else if n = 10 then ['n']
  else if n = 12 then ['f'] else if n = 13 then ['r'] else unicodeTail n

def escapeTail : Text → Option (Char × Text)
  | 'b' :: xs => some (Char.ofNat 8,xs)
  | 't' :: xs => some (Char.ofNat 9,xs)
  | 'n' :: xs => some (Char.ofNat 10,xs)
  | 'f' :: xs => some (Char.ofNat 12,xs)
  | 'r' :: xs => some (Char.ofNat 13,xs)
  | 'u' :: '0' :: '0' :: a :: b :: xs => readPair a b xs
  | '"' :: xs => some (quote,xs)
  | '\\' :: xs => some (slash,xs)
  | _ => none

theorem control_inverse (n : Nat) (h : n < 32) (xs : Text) :
    escapeTail (control n ++ xs) = some (Char.ofNat n,xs) := by
  unfold control
  repeat
    first | split | subst n | rfl | exact pair_inverse n (by omega) xs

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def atom (c : Char) : Text :=
  if c.toNat < 32 then slash :: control c.toNat
  else if c = quote ∨ c = slash then [slash,c] else [c]

def readAtom : Text → Option (Char × Text)
  | [] => none
  | c :: xs =>
    if c = slash then escapeTail xs
    else if c = quote ∨ c.toNat < 32 then none else some (c,xs)

theorem atom_inverse (c : Char) (xs : Text) :
    readAtom (atom c ++ xs) = some (c,xs) := by
  unfold atom
  split
  · rename_i small
    simp [readAtom,control_inverse _ small]
  · rename_i large
    split
    · rename_i special
      rcases special with rfl | rfl <;> rfl
    · rename_i plain
      simp [readAtom,large,show c ≠ slash from fun h => plain (.inr h),
        show c ≠ quote from fun h => plain (.inl h)]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def plain (c : Char) := 32 ≤ c.toNat ∧ c ≠ quote ∧ c ≠ slash
instance (c : Char) : Decidable (plain c) := by unfold plain; infer_instance

theorem ctrl_safe : ∀ n : Fin 32, (control n).length ∈ [1,5] ∧
    (control n).all (fun c => decide (plain c)) = true := by decide +kernel

theorem atom_width (c : Char) :
    (atom c).length ∈ [1,2,6] ∧ ∀ d ∈ atom c, 32 ≤ d.toNat := by
  unfold atom
  split
  · rename_i h
    obtain ⟨len,safe⟩ := ctrl_safe ⟨_,h⟩
    change (control c.toNat).length ∈ [1,5] at len
    constructor
    · simp at len
      rcases len with v | v <;> simp [v]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | p
      · decide
      · exact (of_decide_eq_true (List.all_eq_true.mp safe d p) : plain d).1
  · rename_i h
    split
    · simp [show 32 ≤ slash.toNat by decide,Nat.le_of_not_gt h]
    · simp [Nat.le_of_not_gt h]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem initial (c : Char) (xs : Text) : (atom c ++ xs).head? ≠ some quote := by
  have d : slash ≠ quote := by decide
  unfold atom
  split
  · simp [d]
  · split
    · simp [d]
    · rename_i h
      simp [show c ≠ quote from fun e => h (.inl e)]

theorem atom_unique {a b : Char} {xs ys : Text} (h : atom a ++ xs = atom b ++ ys) :
    a = b ∧ xs = ys := by
  have e := congrArg readAtom h
  simpa only [atom_inverse,Option.some.injEq,Prod.mk.injEq] using e

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def escape (xs : Text) : Text := xs.flatMap atom

theorem escape_cons (c : Char) (xs : Text) :
    escape (c::xs) = atom c ++ escape xs := rfl

theorem escape_append (xs ys : Text) :
    escape (xs ++ ys) = escape xs ++ escape ys := List.flatMap_append

theorem escaped_size (xs : Text) :
    xs.length ≤ (escape xs).length ∧ (escape xs).length ≤ 6 * xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons c xs ih =>
    have h := (atom_width c).1
    simp at h
    rw [escape_cons,List.length_append,List.length_cons]
    rcases h with p|p|p <;> omega

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def readBody : Nat → Text → Option (Text × Text)
  | 0, _ => none
  | fuel+1, xs =>
    if xs.head? = some quote then some ([],xs.tail)
    else do
      let (c,rest) ← readAtom xs
      let (word,tail) ← readBody fuel rest
      return (c::word,tail)

theorem body_inverse (xs ys : Text) (fuel : Nat) (h : xs.length < fuel) :
    readBody fuel (escape xs ++ quote::ys) = some (xs,ys) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ n => rfl
  | cons c xs ih =>
    rw [List.length_cons] at h
    cases fuel with
    | zero => omega
    | succ n =>
      rw [escape_cons,List.append_assoc,readBody,ite_eq_right (initial _ _)]
      simp only [atom_inverse,Option.bind_eq_bind,Option.bind_some,ih n (by omega),Option.pure_def]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def lit (s : String) : Text := s.toList
def quoted (s : String) : Text := quote :: (escape s.toList ++ [quote])

def readQuoted (xs : Text) : Option (String × Text) := do
  let q::tail := xs | none
  if q ≠ quote then none else
    let (cs,rest) ← readBody tail.length tail
    return (String.ofList cs,rest)

theorem quoted_inverse (s : String) (ys : Text) :
    readQuoted (quoted s ++ ys) = some (s,ys) := by
  have enough : s.toList.length < (escape s.toList ++ quote::ys).length := by
    rw [List.length_append,List.length_cons]
    have := (escaped_size s.toList).1
    omega
  have read := body_inverse s.toList ys _ enough
  simp only [List.length_append,List.length_cons] at read
  simp [readQuoted,quoted,List.append_assoc,read]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem quoted_split (s t : String) (a b : Text) :
    quoted s ++ a = quoted t ++ b ↔ s = t ∧ a = b := by
  constructor
  · intro h
    have e := congrArg readQuoted h
    simpa only [quoted_inverse,Option.some.injEq,Prod.mk.injEq] using e
  · rintro ⟨rfl,rfl⟩
    rfl

theorem quoted_injective {s t : String} (h : quoted s = quoted t) : s = t :=
  ((quoted_split s t [] []).mp (by rw [h])).1

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem printable (s : String) (c : Char) (h : c ∈ quoted s) : 32 ≤ c.toNat := by
  have q : 32 ≤ quote.toNat := by decide
  simp only [quoted,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  rcases h with rfl | inside | rfl <;> try exact q
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp inside
  exact (atom_width a).2 c ha

theorem no_linebreak (s : String) : '\n' ∉ quoted s ∧ '\r' ∉ quoted s := by
  exact ⟨fun h => (by decide : ¬32 ≤ '\n'.toNat) (printable s _ h),
    fun h => (by decide : ¬32 ≤ '\r'.toNat) (printable s _ h)⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def dec (n : Nat) : Text := Nat.toDigits 10 n

theorem decimal_text (n : Nat) : lit (toString n) = dec n := by
  rw [lit,Nat.toString_eq_repr,Nat.toList_repr]
  rfl

theorem digits (n : Nat) : dec n ≠ [] ∧ ∀ c ∈ dec n, c.isDigit = true :=
  ⟨Nat.toDigits_ne_nil,fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem positive_digit : ∀ i : Fin 10, i.val.digitChar = '0' ↔ i.val = 0 := fun _ => Nat.digitChar_eq_zero

theorem no_leading (n : Nat) (h : 0 < n) : (dec n).head? ≠ some '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold dec
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
    split
    · rename_i lt
      have nz : n.digitChar ≠ '0' := fun e => (Nat.ne_of_gt h) ((positive_digit ⟨n,lt⟩).mp e)
      exact fun e => nz (Option.some.inj e)
    · rename_i ge
      have r := ih (n/10) (by omega) (by omega)
      have ne := (digits (n/10)).1
      unfold dec at ne r
      cases e : Nat.toDigits 10 (n/10) with
      | nil => contradiction
      | cons c cs => rw [e] at r; exact r

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem decimal_length (n k : Nat) (h : 0 < k) :
    (dec n).length ≤ k ↔ n < 10 ^ k := Nat.length_toDigits_le_iff (by decide) h

theorem word_width (n : Nat) (h : n < 2^64) : (dec n).length ≤ 20 :=
  (decimal_length n _ (by decide)).mpr (Nat.lt_of_lt_of_le h (by decide))

theorem time_width (n : Nat) (h : n < 2^128) : (dec n).length ≤ 39 :=
  (decimal_length n _ (by decide)).mpr (Nat.lt_of_lt_of_le h (by decide))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def value (xs : Text) := Nat.ofDigitChars 10 xs 0

theorem value_dec (n : Nat) : value (dec n) = n := Nat.ofDigitChars_ten_toDigits

theorem dec_unique (n m : Nat) : dec n = dec m ↔ n = m := by
  constructor
  · intro h
    simpa only [value_dec] using congrArg value h
  · intro h
    rw [h]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def scan (xs : Text) := (xs.takeWhile Char.isDigit,xs.dropWhile Char.isDigit)

theorem scan_append (xs : Text) (d : Char) (tail : Text)
    (all : ∀ c ∈ xs, c.isDigit = true) (stop : d.isDigit = false) :
    scan (xs ++ d::tail) = (xs,d::tail) := by
  induction xs with
  | nil => simp [scan,stop]
  | cons x xs ih =>
    have ok := all x (by simp)
    have inv := ih (fun c h => all c (List.mem_cons_of_mem _ h))
    unfold scan at inv ⊢
    simp only [Prod.mk.injEq] at inv
    simp [ok,inv.1,inv.2]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def readDec (xs : Text) : Option (Nat × Text) :=
  let p := scan xs
  let n := value p.1
  if dec n = p.1 then some (n,p.2) else none

theorem decimal_inverse (n : Nat) (d : Char) (tail : Text) (stop : d.isDigit = false) :
    readDec (dec n ++ d::tail) = some (n,d::tail) := by
  simp [readDec,scan_append _ _ _ (digits n).2 stop,value_dec]

theorem scan_rebuild (xs : Text) : (scan xs).1 ++ (scan xs).2 = xs := by
  simp [scan]

theorem decimal_sound {xs tail : Text} {n : Nat} (h : readDec xs = some (n,tail)) :
    xs = dec n ++ tail := by
  unfold readDec at h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    rw [e,scan_rebuild]
  · contradiction

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem split_number {n m : Nat} {a b : Text} {c d : Char}
    (hc : c.isDigit = false) (hd : d.isDigit = false)
    (eq : dec n ++ c::a = dec m ++ d::b) : n = m ∧ c = d ∧ a = b := by
  have h := congrArg readDec eq
  simpa only [decimal_inverse n _ _ hc,decimal_inverse m _ _ hd,
    Option.some.injEq,Prod.mk.injEq,List.cons.injEq] using h

theorem separate_last (n m : Nat) (a b : Text) :
    dec n ++ ','::a ≠ dec m ++ '\n'::b := by
  intro h
  have e := split_number (c := ',') (d := '\n') (by decide) (by decide) h
  exact (by decide : ',' ≠ '\n') e.2.1

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def apart : Text → Text → Bool
  | [], _ | _, [] => false
  | x::xs, y::ys => if x = y then apart xs ys else true

theorem clash {p xs : Text} (h : apart p xs = true) (a b : Text) : p ++ a ≠ xs ++ b := by
  induction p generalizing xs with
  | nil => contradiction
  | cons c p ih =>
    cases xs with
    | nil => contradiction
    | cons d xs =>
      intro eq
      have pair := List.cons.inj eq
      cases pair.1
      rw [apart,ite_eq_left rfl] at h
      exact ih h pair.2

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem extend {p xs : Text} (h : apart p xs = true) (a b : Text) :
    apart (p ++ a) (xs ++ b) = true := by
  induction p generalizing xs with
  | nil => contradiction
  | cons c p ih =>
    cases xs with
    | nil => contradiction
    | cons d xs =>
      by_cases e : c = d
      · simp only [apart, e,↓reduceIte] at h
        simpa only [List.cons_append,apart,e,↓reduceIte] using ih h
      · simp [apart,e]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def clear : Text → Text → Bool
  | _, [] => true
  | p, c::xs => apart p (c::xs) && clear p xs

theorem clear_cons (p : Text) (c : Char) (xs : Text) :
    clear p (c::xs) = true ↔ apart p (c::xs) = true ∧ clear p xs = true := by
  simp [clear]

theorem clear_append {p x y : Text} (a : clear p x = true) (b : clear p y = true) :
    clear p (x ++ y) = true := by
  induction x with
  | nil => exact b
  | cons c x ih =>
    obtain ⟨first,rest⟩ := (clear_cons ..).mp a
    have h := extend first [] y
    rw [List.append_nil] at h
    exact (clear_cons ..).mpr ⟨h,ih rest⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem clear_extend {p x : Text} (h : clear p x = true) (a : Text) :
    clear (p ++ a) x = true := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    obtain ⟨first,rest⟩ := (clear_cons ..).mp h
    have e := extend first a []
    rw [List.append_nil] at e
    exact (clear_cons ..).mpr ⟨e,ih rest⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def patch (pat repl : Text) : Text → Option Text
  | [] => none
  | c :: xs =>
    if (c::xs).take pat.length = pat then some (repl ++ (c::xs).drop pat.length)
    else (patch pat repl xs).map (c :: ·)

theorem first_hit (p r t : Text) (ne : p ≠ []) :
    patch p r (p ++ t) = some (r ++ t) := by
  cases p with
  | nil => contradiction
  | cons c p =>
    have h : ((c::p) ++ t).take (c::p).length = c::p := by simp
    have d : ((c::p) ++ t).drop (c::p).length = t := by simp
    rw [List.cons_append] at h d ⊢
    rw [patch,ite_eq_left h,d]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem no_hit {p xs : Text} (h : apart p xs = true) (tail : Text) :
    (xs ++ tail).take p.length ≠ p := by
  intro eq
  apply clash h ((xs ++ tail).drop p.length) tail
  exact (congrArg (· ++ (xs ++ tail).drop p.length) eq.symm).trans (List.take_append_drop ..)

theorem skip_char {p : Text} {c : Char} {xs : Text} (h : apart p (c::xs) = true) (r t : Text) :
    patch p r ((c::xs) ++ t) = (patch p r (xs ++ t)).map (c :: ·) := by
  have e := no_hit h t
  rw [List.cons_append] at e
  rw [List.cons_append,patch,ite_eq_right e]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem skip {p x : Text} (h : clear p x = true) (r t : Text) :
    patch p r (x ++ t) = (patch p r t).map (x ++ ·) := by
  induction x with
  | nil => rw [List.nil_append]; cases patch p r t <;> rfl
  | cons c x ih =>
    obtain ⟨a,b⟩ := (clear_cons ..).mp h
    rw [skip_char a,ih b]
    cases patch p r t <;> rfl

theorem missing {p x : Text} (h : clear p x = true) (r : Text) :
    patch p r x = none := by
  have e := skip h r []
  rw [List.append_nil] at e
  exact e

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def marker (field : Text) : Text := quote :: (field ++ [quote,':',' '])
def replaceNumber (field : Text) (prev current : Nat) :=
  patch (marker field ++ dec prev) (marker field ++ dec current)

theorem substitute (field : Text) (prev current : Nat) (x y : Text)
    (safe : clear (marker field) x = true) :
    replaceNumber field prev current (x ++ ((marker field ++ dec prev) ++ y)) =
      some (x ++ ((marker field ++ dec current) ++ y)) := by
  unfold replaceNumber
  rw [skip (clear_extend safe _),first_hit _ _ _ (by simp [marker])]
  rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem plain_fragment (f x : Text) (h : quote ∉ x) : clear (marker f) x = true := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    simp only [List.mem_cons,not_or] at h
    exact (clear_cons ..).mpr ⟨by simp [marker,apart,h.1],ih h.2⟩

theorem skip_digits (f : Text) (n : Nat) : clear (marker f) (dec n) = true := by
  apply plain_fragment
  intro h
  have d := (digits n).2 quote h
  exact (by decide : quote.isDigit ≠ true) d

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem special_clear (f : Text) (n : Nat) (small : n < 32) :
    clear (marker f) (slash :: control n) = true := by
  apply plain_fragment
  intro h
  rcases List.mem_cons.mp h with same | mem
  · exact (by decide : quote ≠ slash) same
  · have e := List.all_eq_true.mp (ctrl_safe ⟨n,small⟩).2 quote mem
    exact (of_decide_eq_true e : plain quote).2.1 rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def finish (xs : Text) : Text := escape xs ++ [quote,',']
def keyTail (f : Text) : Text := f ++ [quote,':',' ']
def PlainKey (f : Text) := ∀ c ∈ f, plain c

theorem end_conflict (xs : Text) : apart (keyTail []) (finish xs) = true := by
  cases xs with
  | nil => rfl
  | cons c xs =>
    have ne : (finish (c :: xs)).head? ≠ some quote := by
      rw [finish,escape_cons,List.append_assoc]
      exact initial c _
    have pos : finish (c::xs) ≠ [] := by simp [finish]
    cases h : finish (c::xs) with
    | nil => contradiction
    | cons d ds =>
      rw [h] at ne
      have diff : quote ≠ d := fun e => ne (congrArg some e.symm)
      simp [keyTail,apart,diff]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem tail_conflict (f xs : Text) (valid : PlainKey f) :
    apart (keyTail f) (finish xs) = true := by
  induction f generalizing xs with
  | nil => exact end_conflict xs
  | cons a f ih =>
    obtain ⟨_,q,b⟩ := valid a (by simp)
    have ok : PlainKey f := fun c hc => valid c (List.mem_cons_of_mem _ hc)
    cases xs with
    | nil => simp [keyTail,finish,escape,apart,q]
    | cons c xs =>
      rw [finish,escape_cons,List.append_assoc]
      change apart (a :: keyTail f) (atom c ++ finish xs) = true
      unfold atom
      split
      · simp [apart,b]
      · split
        · simp [apart,b]
        · rw [List.singleton_append,apart]
          split
          · exact ih xs ok
          · rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem quote_case (f xs : Text) (valid : PlainKey f)
    (rest : clear (marker f) (finish xs) = true) :
    clear (marker f) (slash :: quote :: finish xs) = true := by
  refine (clear_cons ..).mpr ⟨?_,(clear_cons ..).mpr ⟨?_,rest⟩⟩
  · simp [marker,apart,show quote ≠ slash by decide]
  · change apart (quote :: keyTail f) (quote :: finish xs) = true
    rw [apart,ite_eq_left rfl]
    exact tail_conflict f xs valid

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem contents_clear (f xs : Text) (valid : PlainKey f) (noComma : ',' ∉ f) :
    clear (marker f) (finish xs) = true := by
  induction xs with
  | nil =>
    refine (clear_cons ..).mpr ⟨?_,?_⟩
    · change apart (quote :: keyTail f) [quote,','] = true
      rw [apart,ite_eq_left rfl]
      cases f with
      | nil => rfl
      | cons c cs =>
        have ne : c ≠ ',' := fun e => noComma (List.mem_cons.mpr (.inl e.symm))
        simp [keyTail,apart,ne]
    · rfl
  | cons c xs ih =>
    rw [finish,escape_cons,List.append_assoc]
    change clear (marker f) (atom c ++ finish xs) = true
    unfold atom
    split
    · rename_i h
      exact clear_append (special_clear _ _ h) ih
    · split
      · rename_i special
        rcases special with rfl | rfl
        · exact quote_case _ _ valid ih
        · exact clear_append (plain_fragment _ _ (by decide)) ih
      · rename_i h
        exact clear_append (plain_fragment _ _ (by simp [Ne.symm (show c ≠ quote from fun e => h (.inl e))])) ih

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem quoted_clear (f : Text) (s : String) (valid : PlainKey f) (noComma : ',' ∉ f) :
    clear (marker f) (quoted s ++ [',']) = true := by
  rw [quoted,List.cons_append,List.append_assoc]
  change clear (marker f) (quote :: finish s.toList) = true
  apply (clear_cons ..).mpr
  refine ⟨?_,contents_clear _ _ valid noComma⟩
  change apart (quote :: keyTail f) (quote :: finish s.toList) = true
  rw [apart,ite_eq_left rfl]
  exact tail_conflict _ _ valid

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def rendering := lit "rendering_ms"
def total := lit "total_ms"

theorem keys : (PlainKey rendering ∧ ',' ∉ rendering) ∧ (PlainKey total ∧ ',' ∉ total) := by
  have aux : ∀ xs : Text, xs.all (fun c => decide (plain c)) = true → PlainKey xs := by
    intro xs h c hc
    exact of_decide_eq_true (List.all_eq_true.mp h c hc)
  exact ⟨⟨aux _ (by decide +kernel),by decide +kernel⟩,⟨aux _ (by decide +kernel),by decide +kernel⟩⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def Clean (x : Text) := clear (marker rendering) x = true ∧ clear (marker total) x = true
instance (x : Text) : Decidable (Clean x) := by unfold Clean; infer_instance

structure Fragment where
  text : Text
  safe : Clean text

def fixed (s : String) (ok : Clean (lit s)) : Fragment := ⟨lit s,ok⟩

theorem clean_append {x y : Text} (p : Clean x) (q : Clean y) : Clean (x ++ y) :=
  ⟨clear_append p.1 q.1,clear_append p.2 q.2⟩

def cat (x y : Fragment) : Fragment :=
  ⟨x.text ++ y.text,clean_append x.safe y.safe⟩

theorem cat_assoc (a b c : Fragment) : cat (cat a b) c = cat a (cat b c) := by
  unfold cat
  simp [List.append_assoc]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def number (n : Nat) : Fragment := ⟨dec n,skip_digits _ _,skip_digits _ _⟩

def stringField (s : String) : Fragment :=
  ⟨quoted s ++ [','],quoted_clear _ _ keys.1.1 keys.1.2,quoted_clear _ _ keys.2.1 keys.2.2⟩

theorem stringField_split (s t : String) (x y : Fragment) :
    (cat (stringField s) x).text = (cat (stringField t) y).text ↔
      s = t ∧ x.text = y.text := by
  simp only [cat,stringField,List.append_assoc,quoted_split,List.singleton_append,List.cons.injEq,
    true_and]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

structure Phases where
  parse : Nat
  build : Nat
  backend : Nat
  extract : Nat
  validate : Nat

def sum (t : Phases) (r : Nat) :=
  t.parse + t.build + t.backend + t.extract + t.validate + r

theorem replace_elapsed (t : Phases) (old new : Nat) :
    sum t old - old + new = sum t new := by simp [sum]

theorem elapsed_monotone (t : Phases) (a b : Nat) : sum t a ≤ sum t b ↔ a ≤ b := by
  simp [sum]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def Fits128 (t : Phases) (r : Nat) := sum t r < 2^128

theorem partials (t : Phases) (r : Nat) (h : Fits128 t r) :
    t.parse + t.build < 2^128 ∧ t.parse + t.build + t.backend < 2^128 ∧
    t.parse + t.build + t.backend + t.extract < 2^128 ∧
    sum t 0 < 2^128 ∧ r < 2^128 := by
  unfold Fits128 sum at h
  unfold sum
  omega

theorem checked_total (t : Phases) (r : Nat) (h : Fits128 t r) :
    sum t r % (2^128) = sum t r ∧ (dec (sum t r)).length ≤ 39 :=
  ⟨Nat.mod_eq_of_lt h,time_width _ h⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def gap := lit ",\n      "
def sectionToTotal (x : Fragment) (r : Nat) :=
  x.text ++ ((marker rendering ++ dec r) ++ gap)

theorem safe_to_total (x : Fragment) (r : Nat) :
    clear (marker total) (sectionToTotal x r) = true := by
  exact clear_append x.safe.2 (clear_append (clear_append
    (show clear (marker total) (marker rendering) = true by decide +kernel)
    (skip_digits total r)) (by decide +kernel))

theorem offset (x : Fragment) (a b : Nat) :
    (sectionToTotal x a).length + (dec b).length =
      (sectionToTotal x b).length + (dec a).length := by
  simp only [sectionToTotal,List.length_append]
  omega

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def assembled (x : Fragment) (r t : Nat) (tail : Text) :=
  x.text ++ ((marker rendering ++ dec r) ++ (gap ++ ((marker total ++ dec t) ++ tail)))

theorem first_patch (x : Fragment) (old new t : Nat) (tail : Text) :
    replaceNumber rendering old new (assembled x old t tail) = some (assembled x new t tail) :=
  substitute rendering old new _ _ x.safe.1

theorem separate_total (x : Fragment) (r t : Nat) (tail : Text) :
    assembled x r t tail = sectionToTotal x r ++ ((marker total ++ dec t) ++ tail) := by
  simp only [assembled,sectionToTotal,List.append_assoc]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem second_patch (x : Fragment) (r old new : Nat) (tail : Text) :
    replaceNumber total old new (assembled x r old tail) = some (assembled x r new tail) := by
  rw [separate_total,separate_total]
  exact substitute total old new _ _ (safe_to_total _ _)

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def finalize (t : Phases) (old new : Nat) (xs : Text) : Option Text := do
  let first ← replaceNumber rendering old new xs
  replaceNumber total (sum t old) (sum t new) first

theorem finalize_eq (x : Fragment) (t : Phases) (old new : Nat) (tail : Text) :
    finalize t old new (assembled x old (sum t old) tail) =
      some (assembled x new (sum t new) tail) := by
  rw [finalize,first_patch,Option.bind_eq_bind,Option.bind_some,second_patch]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def cut (p xs : Text) : Option Text :=
  if xs.take p.length = p then some (xs.drop p.length) else none

theorem cut_exact (p xs tail : Text) : cut p xs = some tail ↔ xs = p ++ tail := by
  constructor
  · unfold cut
    split
    · rename_i h
      intro e
      rw [← Option.some.inj e]
      simpa only [h] using (List.take_append_drop p.length xs).symm
    · simp
  · rintro rfl
    simp [cut]

theorem cut_emit (p xs : Text) : cut p (p ++ xs) = some xs := (cut_exact ..).mpr rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

structure Form (α : Type) where
  emit : α → Text
  read : Text → Option (α × Text)
  inverse : ∀ x rest, read (emit x ++ rest) = some (x,rest)

variable {α : Type}

theorem split_form (f : Form α) {x y : α} {a b : Text}
    (h : f.emit x ++ a = f.emit y ++ b) : x = y ∧ a = b := by
  have e := congrArg f.read h
  simpa only [f.inverse,Option.some.injEq,Prod.mk.injEq] using e

theorem unique_form (f : Form α) {x y : α} (h : f.emit x = f.emit y) : x = y :=
  (split_form f (a := []) (b := []) (by rw [h])).1

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

variable {α β : Type}

def pair (a : Form α) (b : Form β) : Form (α × β) where
  emit x := a.emit x.1 ++ b.emit x.2
  read xs := do
    let (x,t) ← a.read xs
    let (y,u) ← b.read t
    return ((x,y),u)
  inverse x rest := by
    rcases x with ⟨x,y⟩
    simp only [List.append_assoc,a.inverse,b.inverse,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]

theorem product_distinct (a : Form α) (b : Form β) (x y : α × β) :
    (pair a b).emit x = (pair a b).emit y ↔ x.1 = y.1 ∧ x.2 = y.2 := by
  exact ⟨fun h => by cases unique_form (pair a b) h; exact ⟨rfl,rfl⟩,
    fun p => congrArg _ (Prod.ext p.1 p.2)⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

variable {α : Type}

def wrap (pre : Text) (f : Form α) (post : α → Text) : Form α where
  emit x := pre ++ (f.emit x ++ post x)
  read xs := do
    let start ← cut pre xs
    let (x,t) ← f.read start
    let rest ← cut (post x) t
    return (x,rest)
  inverse x rest := by
    simp only [List.append_assoc,cut_emit,f.inverse,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]

theorem wrong_suffix (pre : Text) (f : Form α) (post : α → Text) (x : α)
    (ys : Text) (bad : cut (post x) ys = none) :
    (wrap pre f post).read (pre ++ (f.emit x ++ ys)) = none := by
  simp only [wrap,cut_emit,f.inverse,Option.bind_eq_bind,Option.bind_some,bad,Option.bind_none]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

variable {α β : Type}

def via (f : Form β) (pack : α → β) (unpack : β → α)
    (h : ∀ x, unpack (pack x) = x) : Form α where
  emit x := f.emit (pack x)
  read xs := (f.read xs).map fun p => (unpack p.1,p.2)
  inverse x rest := by rw [f.inverse,Option.map_some]; simp only [h]

theorem via_distinct (f : Form β) (pack : α → β) (unpack : β → α)
    (h : ∀ x, unpack (pack x) = x) {x y : α} (e : f.emit (pack x) = f.emit (pack y)) : x = y :=
  unique_form (via f pack unpack h) e

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def select (a b : Text) (diff : apart a b = true) : Form Bool where
  emit v := if v then a else b
  read xs := match cut a xs with
    | some t => some (true,t)
    | none => (cut b xs).map (false,·)
  inverse x rest := by
    cases x
    · have h : cut a (b ++ rest) = none := by
        unfold cut
        rw [ite_eq_right (no_hit diff _)]
      simp [h,cut_emit]
    · simp [cut_emit]

theorem selected (a b : Text) (diff : apart a b = true) (flag : Bool) (tail : Text) :
    (select a b diff).read ((if flag then a else b) ++ tail) = some (flag,tail) :=
  (select a b diff).inverse flag tail

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def numeric (c : Char) (notDigit : c.isDigit = false) : Form Nat where
  emit n := dec n ++ [c]
  read xs := do
    let (v,t) ← readDec xs
    let rest ← cut [c] t
    return (v,rest)
  inverse n rest := by
    rw [List.append_assoc,List.singleton_append,decimal_inverse _ _ _ notDigit]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [show cut [c] (c::rest) = some rest from cut_emit [c] rest]
    rfl

def commaNat := numeric ',' (by decide)

theorem wrong_separator (n : Nat) (xs : Text) :
    commaNat.read (dec n ++ '\n'::xs) = none := by
  have stop : '\n'.isDigit = false := by decide
  rw [commaNat,numeric]
  simp only [decimal_inverse _ _ _ stop,Option.bind_eq_bind,Option.bind_some]
  rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

variable {α : Type}

def parse (f : Form α) (xs : Text) : Option α := do
  let (x,rest) ← f.read xs
  if rest = [] ∧ f.emit x = xs then some x else none

theorem parse_iff (f : Form α) (xs : Text) (x : α) :
    parse f xs = some x ↔ xs = f.emit x := by
  constructor
  · intro h
    obtain ⟨⟨y,t⟩,_,ok⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at ok
    split at ok
    · rename_i g
      cases ok
      exact g.2.symm
    · contradiction
  · rintro rfl
    have e := f.inverse x []
    rw [List.append_nil] at e
    simp [parse,e]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem no_trailing {α : Type} (f : Form α) (x : α) (tail : Text) (h : tail ≠ []) :
    parse f (f.emit x ++ tail) = none := by
  simp [parse,f.inverse,h]

theorem recognition_unique {α : Type} (f : Form α) (xs : Text) {x y : α}
    (hx : parse f xs = some x) (hy : parse f xs = some y) : x = y :=
  unique_form f (((parse_iff ..).mp hx).symm.trans ((parse_iff ..).mp hy))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def field : Form String where
  emit s := (stringField s).text
  read xs := do
    let (s,t) ← readQuoted xs
    let rest ← cut [','] t
    return (s,rest)
  inverse s t := by
    change (do
      let (v,u) ← readQuoted ((quoted s ++ [',']) ++ t)
      let rest ← cut [','] u
      return (v,rest)) = some (s,t)
    rw [List.append_assoc,quoted_inverse]
    simp only [Option.bind_eq_bind,Option.bind_some,cut_emit,Option.pure_def]

theorem number_clean (n : Nat) : Clean (commaNat.emit n) :=
  clean_append (number n).safe (show Clean [','] by decide +kernel)

theorem field_clean (s : String) : Clean (field.emit s) := (stringField s).safe

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def header := (lit "{\n  \"schema_version\": \"1\",\n  \"tool_version\": \"0.1.2\",\n  \"backend\": {\n    \"name\": \"in_process_automata\",\n    \"version\": \"0.1.2\",\n    \"orientation\": \"forward\"\n  },\n  \"query\": \"match\",\n  \"verdict\": ")

theorem header_safe : Clean header := by decide +kernel

theorem header_version (xs : Text) :
    cut header ((lit "{\n  \"schema_version\": \"1\",\n  \"tool_version\": \"0.1.3\",\n  \"backend\": {\n    \"name\": \"in_process_automata\",\n    \"version\": \"0.1.3\",\n    \"orientation\": \"forward\"\n  },\n  \"query\": \"match\",\n  \"verdict\": ") ++ xs) = none := by
  have h : apart header (lit "{\n  \"schema_version\": \"1\",\n  \"tool_version\": \"0.1.3\",\n  \"backend\": {\n    \"name\": \"in_process_automata\",\n    \"version\": \"0.1.3\",\n    \"orientation\": \"forward\"\n  },\n  \"query\": \"match\",\n  \"verdict\": ") = true := by decide +kernel
  unfold cut
  exact ite_eq_right (no_hit h xs)

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def yesSuffix (s : String) := (lit "\n    \"relation\": \"in_language\",\n    \"codepoints\": ") ++ (dec s.length ++ (lit "\n  },\n  \"diagnostic\": {\n    \"id\": \"match.yes\",\n    \"message\": \"input belongs to the language\",\n"))
def yesForm := wrap (lit "\"YES\",\n  \"witness\": {\n    \"value\": ") field yesSuffix

theorem yes_clean (s : String) : Clean (yesForm.emit s) :=
  clean_append (show Clean (lit "\"YES\",\n  \"witness\": {\n    \"value\": ") by decide +kernel) (clean_append (field_clean s) (clean_append (show Clean (lit "\n    \"relation\": \"in_language\",\n    \"codepoints\": ") by decide +kernel) (clean_append (number s.length).safe ((show Clean (lit "\n  },\n  \"diagnostic\": {\n    \"id\": \"match.yes\",\n    \"message\": \"input belongs to the language\",\n") by decide +kernel)))))

theorem yes_count (s : String) (tail : Text) :
    yesForm.read ((lit "\"YES\",\n  \"witness\": {\n    \"value\": ") ++ (field.emit s ++ (yesSuffix s ++ tail))) = some (s,tail) := by
  have h := yesForm.inverse s tail
  change yesForm.read (((lit "\"YES\",\n  \"witness\": {\n    \"value\": ") ++ (field.emit s ++ yesSuffix s)) ++ tail) = _ at h
  rw [List.append_assoc,List.append_assoc] at h
  exact h

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def noForm := wrap (lit "\"NO\",\n  \"diagnostic\": {\n    \"id\": \"match.no\",\n    \"message\": \"input does not belong to the language\",\n    \"input\": ") field (fun _ => ['\n'])

theorem no_clean (s : String) : Clean (noForm.emit s) :=
  clean_append (show Clean (lit "\"NO\",\n  \"diagnostic\": {\n    \"id\": \"match.no\",\n    \"message\": \"input does not belong to the language\",\n    \"input\": ") by decide +kernel) (clean_append (field_clean s) ((show Clean (lit "\n") by decide +kernel)))

theorem no_input (s : String) (after : Text) :
    noForm.read (noForm.emit s ++ after) = some (s,after) := noForm.inverse s after

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def unknownForm : Form Bool :=
  wrap (lit "\"UNKNOWN\",\n  \"diagnostic\": {\n    \"id\": \"match.") (select (lit "state_limit\",\n    \"message\": \"analysis reached the configured product-state limit\",\n") (lit "timeout\",\n    \"message\": \"analysis reached the configured timeout\",\n") (by decide +kernel)) (fun _ => [])

theorem unknown_clean (b : Bool) : Clean (unknownForm.emit b) := by
  cases b <;> decide +kernel

theorem unique_reason (xs ys : Text) :
    unknownForm.emit true ++ xs ≠ unknownForm.emit false ++ ys := by
  intro h
  exact Bool.noConfusion (split_form unknownForm h).1

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

inductive Decision where
  | yes (witness : String)
  | no (input : String)
  | unknown (stateLimit : Bool)

def decision : Form Decision where
  emit
    | .yes s => yesForm.emit s
    | .no s => noForm.emit s
    | .unknown b => unknownForm.emit b
  read xs :=
    match xs.tail.head? with
    | some 'Y' => (yesForm.read xs).map fun p => (.yes p.1,p.2)
    | some 'N' => (noForm.read xs).map fun p => (.no p.1,p.2)
    | some 'U' => (unknownForm.read xs).map fun p => (.unknown p.1,p.2)
    | _ => none
  inverse x t := by
    cases x with
    | yes s =>
      have h : (yesForm.emit s ++ t).tail.head? = some 'Y' := rfl
      simp only [h,yesForm.inverse,Option.map_some]
    | no s =>
      have h : (noForm.emit s ++ t).tail.head? = some 'N' := rfl
      simp only [h,noForm.inverse,Option.map_some]
    | unknown b =>
      have h : (unknownForm.emit b ++ t).tail.head? = some 'U' := rfl
      simp only [h,unknownForm.inverse,Option.map_some]

theorem decision_clean (d : Decision) : Clean (decision.emit d) := by
  cases d with
  | yes s => exact yes_clean s
  | no s => exact no_clean s
  | unknown b => exact unknown_clean b

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def quantity (pre : Text) (c : Char) (h : c.isDigit = false) (post : Text) :=
  wrap pre (numeric c h) (fun _ => post)

theorem quantity_clean (pre : Text) (c : Char) (h : c.isDigit = false) (post : Text)
    (a : Clean pre) (b : Clean (c::post)) (n : Nat) :
    Clean ((quantity pre c h post).emit n) := by
  change Clean (pre ++ ((dec n ++ [c]) ++ post))
  rw [List.append_assoc (dec n)]
  exact clean_append a (clean_append (number n).safe b)

theorem quantity_parse (pre : Text) (c : Char) (h : c.isDigit = false) (post : Text)
    (n : Nat) (tail : Text) :
    (quantity pre c h post).read (pre ++ (dec n ++ c :: (post ++ tail))) = some (n,tail) := by
  have inv := (quantity pre c h post).inverse n tail
  simpa only [quantity,wrap,numeric,List.append_assoc,List.cons_append,List.nil_append] using inv

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def alphaForm := wrap (lit "    \"assumptions\": [\n      \"regexes use full-string matching semantics\",\n      \"alphabet mode is ")
  (select (lit "ascii\",\n") (lit "unicode\",\n") (by decide +kernel)) (fun _ => [])

theorem alpha_clean (b : Bool) : Clean (alphaForm.emit b) := by
  cases b <;> decide +kernel

theorem alpha_distinct (t : Text) :
    alphaForm.read (alphaForm.emit true ++ t) ≠ some (false,t) := by
  rw [alphaForm.inverse]
  simp

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def stateCap := quantity (lit "      \"NFA and product-state limit is ") '"' (by decide) (lit ",\n")

theorem stateCap_safe (n : Nat) : Clean (stateCap.emit n) :=
  quantity_clean _ _ _ _ (by decide +kernel) (by decide +kernel) n
def deadline := quantity (lit "      \"timeout is ") ' ' (by decide) (lit "ms\",\n")

theorem deadline_safe (n : Nat) : Clean (deadline.emit n) :=
  quantity_clean _ _ _ _ (by decide +kernel) (by decide +kernel) n

theorem limits_unique (x y : Nat × Nat) (t u : Text)
    (h : (pair stateCap deadline).emit x ++ t = (pair stateCap deadline).emit y ++ u) :
    x.1 = y.1 ∧ x.2 = y.2 ∧ t = u := by
  obtain ⟨e,r⟩ := split_form (pair stateCap deadline) h
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e,r⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def repeats := quantity (lit "      \"max_repeat is ") '"' (by decide) (lit ",\n")

theorem repeats_safe (n : Nat) : Clean (repeats.emit n) :=
  quantity_clean _ _ _ _ (by decide +kernel) (by decide +kernel) n

def flag := select (lit "true") (lit "false") (by decide +kernel)
def dot := wrap (lit "      \"dot_matches_newline is ") flag (fun _ => (lit "\"\n    ]\n  },\n"))

theorem dot_clean (b : Bool) : Clean (dot.emit b) := by
  cases b <;> decide +kernel

theorem flag_text (b : Bool) : flag.emit b = lit (toString b) := by
  cases b <;> rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

structure Settings where
  ascii : Bool
  cap : Nat
  timeout : Nat
  repeatBound : Nat
  dotNewline : Bool

def assumptions : Form Settings :=
  via (pair alphaForm (pair stateCap (pair deadline (pair repeats dot))))
    (fun x => (x.ascii,x.cap,x.timeout,x.repeatBound,x.dotNewline))
    (fun (a,b,c,d,e) => ⟨a,b,c,d,e⟩) (by intro x; rfl)

theorem assumptions_clean (x : Settings) : Clean (assumptions.emit x) :=
  clean_append (alpha_clean x.ascii)
    (clean_append (stateCap_safe x.cap) (clean_append (deadline_safe x.timeout)
      (clean_append (repeats_safe x.repeatBound) (dot_clean x.dotNewline))))

theorem settings_round (x : Settings) :
    parse assumptions (assumptions.emit x) = some x := (parse_iff ..).mpr rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def leftCount := wrap (lit "  \"statistics\": {\n    \"left_nfa_states\": ") commaNat (fun _ => [])

theorem leftCount_clean (n : Nat) : Clean (leftCount.emit n) :=
  clean_append (show Clean (lit "  \"statistics\": {\n    \"left_nfa_states\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def visits := wrap (lit "\n    \"visited_product_states\": ") commaNat (fun _ => [])

theorem visits_clean (n : Nat) : Clean (visits.emit n) :=
  clean_append (show Clean (lit "\n    \"visited_product_states\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def moves := wrap (lit "\n    \"generated_transitions\": ") commaNat (fun _ => [])

theorem moves_clean (n : Nat) : Clean (moves.emit n) :=
  clean_append (show Clean (lit "\n    \"generated_transitions\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))

structure Counters where
  left : Nat
  visited : Nat
  generated : Nat

def counts : Form Counters :=
  via (pair leftCount (pair visits moves)) (fun x => (x.left,x.visited,x.generated))
    (fun (a,b,c) => ⟨a,b,c⟩) (by intro x; rfl)

theorem counts_clean (x : Counters) : Clean (counts.emit x) :=
  clean_append (leftCount_clean _) (clean_append (visits_clean _) (moves_clean _))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def maxStates := wrap (lit "\n    \"max_product_states\": ") commaNat (fun _ => [])

theorem maxStates_clean (n : Nat) : Clean (maxStates.emit n) :=
  clean_append (show Clean (lit "\n    \"max_product_states\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def timeoutMs := wrap (lit "\n    \"timeout_ms\": ") commaNat (fun _ => [])

theorem timeoutMs_clean (n : Nat) : Clean (timeoutMs.emit n) :=
  clean_append (show Clean (lit "\n    \"timeout_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))

def mode := select (lit "ascii\",\n") (lit "unicode\",\n") (by decide +kernel)
def alphabet : Form Bool := wrap (lit "\n    \"alphabet\": \"") mode (fun _ => [])

def copied := pair maxStates (pair timeoutMs alphabet)
def limits (s : Settings) := (s.cap,s.timeout,s.ascii)

theorem copied_clean (s : Settings) : Clean (copied.emit (limits s)) := by
  have ha : Clean (alphabet.emit s.ascii) := by cases s.ascii <;> decide +kernel
  exact clean_append (maxStates_clean _) (clean_append (timeoutMs_clean _) ha)

theorem copied_inverse (s : Settings) (t : Text) :
    copied.read (copied.emit (limits s) ++ t) = some ((s.cap,s.timeout,s.ascii),t) :=
  copied.inverse _ _

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def parsing := wrap (lit "    \"timings\": {\n      \"parsing_ms\": ") commaNat (fun _ => [])

theorem parsing_clean (n : Nat) : Clean (parsing.emit n) :=
  clean_append (show Clean (lit "    \"timings\": {\n      \"parsing_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def building := wrap (lit "\n      \"automata_build_ms\": ") commaNat (fun _ => [])

theorem building_clean (n : Nat) : Clean (building.emit n) :=
  clean_append (show Clean (lit "\n      \"automata_build_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))

theorem initialization_unique (x y : Nat × Nat) (xs ys : Text)
    (h : (pair parsing building).emit x ++ xs = (pair parsing building).emit y ++ ys) :
    x = y ∧ xs = ys := split_form _ h

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def backTime := wrap (lit "\n      \"backend_ms\": ") commaNat (fun _ => [])

theorem backTime_clean (n : Nat) : Clean (backTime.emit n) :=
  clean_append (show Clean (lit "\n      \"backend_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def extraction := wrap (lit "\n      \"witness_extraction_ms\": ") commaNat (fun _ => [])

theorem extraction_clean (n : Nat) : Clean (extraction.emit n) :=
  clean_append (show Clean (lit "\n      \"witness_extraction_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))
def validation := wrap (lit "\n      \"witness_validation_ms\": ") commaNat (fun _ => [])

theorem validation_clean (n : Nat) : Clean (validation.emit n) :=
  clean_append (show Clean (lit "\n      \"witness_validation_ms\": ") by decide +kernel) (clean_append (number_clean n) (show Clean [] by decide +kernel))

def times : Form Phases :=
  via (pair parsing (pair building (pair backTime (pair extraction validation))))
    (fun t => (t.parse,t.build,t.backend,t.extract,t.validate))
    (fun (a,b,c,d,e) => ⟨a,b,c,d,e⟩) (by intro t; rfl)

theorem times_clean (t : Phases) : Clean (times.emit t) :=
  clean_append (parsing_clean _) (clean_append (building_clean _)
    (clean_append (backTime_clean _) (clean_append (extraction_clean _) (validation_clean _))))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

structure Front where
  d : Decision
  settings : Settings
  counters : Counters
  phases : Phases

def sections := pair decision (pair assumptions (pair counts (pair copied times)))
def parts (x : Front) := (x.d,x.settings,x.counters,limits x.settings,x.phases)
def contents : Form Front :=
  via sections parts (fun (d,s,c,_,t) => ⟨d,s,c,t⟩) (by intro x; rfl)

theorem consistency (d : Decision) (s : Settings) (c : Counters) (l : Nat × Nat × Bool)
    (t : Phases) (x : Front) :
    parse contents (sections.emit (d,s,c,l,t)) = some x ↔
      (d,s,c,l,t) = parts x := by
  rw [parse_iff]
  exact ⟨fun h => unique_form sections h,fun h => congrArg sections.emit h⟩

theorem bad_copy (d : Decision) (s : Settings) (c : Counters) (l : Nat × Nat × Bool)
    (t : Phases) (h : l ≠ limits s) :
    parse contents (sections.emit (d,s,c,l,t)) = none := by
  cases e : parse contents (sections.emit (d,s,c,l,t)) with
  | none => rfl
  | some x =>
    have eq := (consistency ..).mp e
    simp only [parts,Prod.mk.injEq] at eq
    exact False.elim (h (eq.2.2.2.1.trans (congrArg limits eq.2.1.symm)))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def indent := lit "\n      "
def front := wrap header contents (fun _ => indent)

theorem front_clean (x : Front) : Clean (front.emit x) := by
  have h : Clean (contents.emit x) :=
    clean_append (decision_clean x.d) (clean_append (assumptions_clean x.settings)
      (clean_append (counts_clean x.counters)
        (clean_append (copied_clean x.settings) (times_clean x.phases))))
  exact clean_append header_safe (clean_append h (show Clean indent by decide +kernel))

def fragment (x : Front) : Fragment := ⟨front.emit x,front_clean x⟩

theorem front_split (x y : Front) (t u : Text)
    (e : (fragment x).text ++ t = (fragment y).text ++ u) :
    x = y ∧ t = u := split_form front e

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def semantics := wrap (lit "    }\n  },\n  \"semantics\": {\n    \"match_mode\": \"full_string\",\n    \"witness_order\": \"shortest_codepoint_length_then_lowest_scalar_value\",\n    \"shorthand_classes\": \"ascii_defined\",\n    \"dot_matches_newline\": ") flag (fun _ => (lit ",\n    \"bounded\": false\n  }\n}"))
def ending := wrap [] semantics (fun _ => ['\n'])

set_option maxRecDepth 4096 in
theorem line_end (b : Bool) : ending.emit b = semantics.emit b ++ ['\n'] := rfl

theorem last_byte_char (b : Bool) : (ending.emit b).getLast? = some '\n' := by
  rw [line_end]
  simp

theorem altered_semantics (b : Bool) (rest : Text) :
    ending.read (ending.emit b ++ rest) ≠ some (!b,rest) := by
  rw [ending.inverse]
  cases b <;> simp

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def rField := wrap (marker rendering) commaNat (fun _ => indent)
def tField := wrap (marker total) (numeric '\n' (by decide)) (fun _ => [])
def layout := pair front (pair rField (pair tField ending))
def layoutText (p : Front) (r t : Nat) (b : Bool) :=
  assembled (fragment p) r t ('\n' :: ending.emit b)

theorem layout_eq (p : Front) (r t : Nat) (b : Bool) :
    layout.emit (p,r,t,b) = layoutText p r t b := by
  change front.emit p ++ ((marker rendering ++ ((dec r ++ [',']) ++ indent)) ++
    ((marker total ++ ((dec t ++ ['\n']) ++ [])) ++ ending.emit b)) = _
  simp only [layoutText,assembled,fragment,show gap = ',' :: indent from rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem layout_inverse (p : Front) (r t : Nat) (b : Bool) (xs : Text) :
    layout.read (layoutText p r t b ++ xs) = some ((p,r,t,b),xs) := by
  rw [← layout_eq,layout.inverse]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

structure Document where
  pre : Front
  renderingMs : Nat

def fields (x : Document) :=
  (x.pre,x.renderingMs,sum x.pre.phases x.renderingMs,x.pre.settings.dotNewline)
def document : Form Document :=
  via layout fields (fun (p,r,_,_) => ⟨p,r⟩) (by intro x; rfl)
def pretty (x : Document) :=
  layoutText x.pre x.renderingMs (sum x.pre.phases x.renderingMs) x.pre.settings.dotNewline

theorem emit_pretty (x : Document) : document.emit x = pretty x :=
  layout_eq _ _ _ _

theorem recognize (xs : Text) (x : Document) :
    parse document xs = some x ↔ xs = pretty x :=
  (parse_iff ..).trans (by rw [emit_pretty])

theorem round (x : Document) : parse document (pretty x) = some x :=
  (recognize ..).mpr rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem integrity (p : Front) (r t : Nat) (b : Bool) (x : Document) :
    parse document (layoutText p r t b) = some x ↔
      x = ⟨p,r⟩ ∧ t = sum p.phases r ∧ b = p.settings.dotNewline := by
  rw [parse_iff,← layout_eq]
  constructor
  · intro h
    have e : (p,r,t,b) = fields x := unique_form layout h
    simp only [fields,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem reject_altered (p : Front) (r t : Nat) (b : Bool) (bad :
    t ≠ sum p.phases r ∨ b ≠ p.settings.dotNewline) :
    parse document (layoutText p r t b) = none := by
  cases e : parse document (layoutText p r t b) with
  | none => rfl
  | some x =>
    obtain ⟨_,a,c⟩ := (integrity ..).mp e
    exact False.elim (bad.elim (· a) (· c))

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem split_reports {x y : Document} {a b : Text}
    (e : pretty x ++ a = pretty y ++ b) : x = y ∧ a = b := by
  rw [← emit_pretty,← emit_pretty] at e
  exact split_form document e

theorem reject_trailing (x : Document) (xs : Text) (h : xs ≠ []) :
    parse document (pretty x ++ xs) = none := by
  rw [← emit_pretty]
  exact no_trailing document x xs h

theorem stream (x y : Document) (xs : Text) :
    (document.read (pretty x ++ (pretty y ++ xs))).bind
      (fun a => (document.read a.2).map fun b => (a.1,b.1,b.2)) = some (x,y,xs) := by
  rw [← emit_pretty,← emit_pretty,document.inverse,Option.bind_some,document.inverse]
  rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def beforePrint (p : Front) (old : Nat) :=
  assembled (fragment p) old (sum p.phases old) ('\n' :: semantics.emit p.settings.dotNewline)

def printReport (p : Front) (old r : Nat) :=
  (finalize p.phases old r (beforePrint p old)).map (fun xs => xs ++ ['\n'])

theorem updated (p : Front) (old r : Nat) :
    finalize p.phases old r (beforePrint p old) = some (beforePrint p r) :=
  finalize_eq (fragment p) p.phases old r _

theorem newline (p : Front) (r : Nat) : beforePrint p r ++ ['\n'] = pretty ⟨p,r⟩ := by
  simp only [pretty,layoutText,beforePrint,assembled,line_end,List.append_assoc,List.cons_append]

theorem printed (p : Front) (old r : Nat) :
    printReport p old r = some (pretty ⟨p,r⟩) := by
  rw [printReport,updated,Option.map_some,newline]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem collapse (p : Front) (a b c : Nat) :
    (finalize p.phases a b (beforePrint p a)).bind (finalize p.phases b c) =
      finalize p.phases a c (beforePrint p a) := by
  rw [updated,Option.bind_some,updated,updated]

theorem print_decode (p : Front) (a r : Nat) :
    (printReport p a r).bind (parse document) = some ⟨p,r⟩ := by
  rw [printed,Option.bind_some,round]

theorem print_equal (p q : Front) (a b r t : Nat) :
    printReport p a r = printReport q b t ↔ p = q ∧ r = t := by
  constructor
  · intro eq
    have h := congrArg (fun z => Option.bind z (parse document)) eq
    simpa only [print_decode,Option.some.injEq,Document.mk.injEq] using h
  · rintro ⟨rfl,rfl⟩
    rw [printed,printed]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def available (p : Phases) := 2^128 - sum p 0

theorem rendering_budget (p : Phases) (r : Nat) : Fits128 p r ↔ r < available p := by
  unfold Fits128 available sum
  omega

theorem tight_budget (p : Phases) (h : Fits128 p 0) :
    Fits128 p (available p - 1) ∧ ¬ Fits128 p (available p) := by
  rw [rendering_budget] at h
  rw [rendering_budget,rendering_budget]
  omega

theorem all_times_fit (p : Phases) (r : Nat) (h : Fits128 p r) :
    ∀ n ∈ [p.parse,p.build,p.backend,p.extract,p.validate,r,sum p 0,sum p r],
      n < 2^128 ∧ (dec n).length ≤ 39 := by
  intro n hn
  have ok : n < 2^128 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,sum] at hn
    unfold Fits128 sum at h
    omega
  exact ⟨ok,time_width n ok⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def checked (x : Document) : Option Text :=
  if x.renderingMs < available x.pre.phases then printReport x.pre 0 x.renderingMs else none

theorem checked_success (x : Document) (xs : Text) :
    checked x = some xs ↔ Fits128 x.pre.phases x.renderingMs ∧ xs = pretty x := by
  rw [checked,rendering_budget,printed]
  split <;> rename_i h <;> simp [h,eq_comm]

theorem checked_none (x : Document) :
    checked x = none ↔ 2^128 ≤ sum x.pre.phases x.renderingMs := by
  rw [show 2^128 ≤ sum x.pre.phases x.renderingMs ↔ ¬ Fits128 x.pre.phases x.renderingMs from Nat.not_lt.symm,rendering_budget,checked,printed]
  split <;> simp_all

theorem checked_round (x : Document) (ok : Fits128 x.pre.phases x.renderingMs) :
    (checked x).bind (parse document) = some x := by
  rw [(checked_success ..).mpr ⟨ok,rfl⟩,Option.bind_some,round]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem utf8_iff (a : ByteArray) (s : String) :
    String.fromUTF8? a = some s ↔ a = s.toByteArray := by
  constructor
  · intro h
    unfold String.fromUTF8? at h
    split at h
    · cases h
      rfl
    · contradiction
  · rintro rfl
    rw [String.fromUTF8?,dite_eq_left s.isValidUTF8]
    rfl

def readText (b : ByteArray) := (String.fromUTF8? b).map String.toList

theorem text_iff (b : ByteArray) (xs : Text) :
    readText b = some xs ↔ b = xs.utf8Encode := by
  constructor
  · intro h
    obtain ⟨s,a,rfl⟩ := Option.map_eq_some_iff.mp h
    simpa using (utf8_iff ..).mp a
  · rintro rfl
    rw [readText,← String.toByteArray_ofList,(utf8_iff ..).mpr rfl,Option.map_some,
      String.toList_ofList]

theorem malformed (b : ByteArray) (h : ¬ b.IsValidUTF8) : readText b = none := by
  rw [readText,String.fromUTF8?,dite_eq_right h,Option.map_none]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def encode (x : Document) : ByteArray := (String.ofList (pretty x)).toByteArray

theorem encoding (x : Document) : encode x = (pretty x).utf8Encode := String.toByteArray_ofList
def decode (b : ByteArray) := (readText b).bind (parse document)

theorem decode_iff (b : ByteArray) (x : Document) :
    decode b = some x ↔ b = encode x := by
  constructor
  · intro h
    obtain ⟨t,a,e⟩ := Option.bind_eq_some_iff.mp h
    rw [(recognize ..).mp e] at a
    rw [encoding]
    exact (text_iff ..).mp a
  · rintro rfl
    rw [decode,encoding,(text_iff ..).mpr rfl,Option.bind_some,round]

theorem decode_encode (x : Document) : decode (encode x) = some x :=
  (decode_iff ..).mpr rfl

theorem invalid_report (b : ByteArray) (h : ¬ b.IsValidUTF8) : decode b = none := by
  rw [decode,malformed _ h,Option.bind_none]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem byte_prefix {x y : Document} (tail : ByteArray) (h : encode x ++ tail = encode y) :
    x = y ∧ tail.size = 0 := by
  have he := h
  rw [encoding,encoding] at he
  have hp : (pretty x) <+: (pretty y) :=
    List.isPrefix_of_utf8Encode_append_eq_utf8Encode tail he
  obtain ⟨xs,e⟩ := hp
  have same := (split_reports (x := x) (y := y) (a := xs) (b := [])
    (by rw [e,List.append_nil])).1
  subst y
  have len := congrArg ByteArray.size h
  rw [ByteArray.size_append] at len
  exact ⟨rfl,by omega⟩

theorem appended_bytes (x : Document) (tail : ByteArray) (h : 0 < tail.size) :
    decode (encode x ++ tail) = none := by
  cases e : decode (encode x ++ tail) with
  | none => rfl
  | some y =>
    have len := (byte_prefix tail ((decode_iff ..).mp e)).2
    omega

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem truncated (x : Document) (b rest : ByteArray)
    (e : b ++ rest = encode x) (h : 0 < rest.size) : decode b = none := by
  cases d : decode b with
  | none => rfl
  | some y =>
    rw [(decode_iff ..).mp d] at e
    have z := (byte_prefix rest e).2
    omega

theorem encoded_line (x : Document) :
    encode x = (beforePrint x.pre x.renderingMs).utf8Encode ++ ['\n'].utf8Encode := by
  rw [encoding,← List.utf8Encode_append,newline]

theorem missing_lf (x : Document) :
    decode (beforePrint x.pre x.renderingMs).utf8Encode = none :=
  truncated x _ ['\n'].utf8Encode (encoded_line x).symm (by decide +kernel)

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem least_start {p a : Text} (h : clear p a = true) (t u b : Text)
    (e : a ++ (p ++ t) = b ++ (p ++ u)) :
    a.utf8Encode.size ≤ b.utf8Encode.size := by
  induction a generalizing b with
  | nil => simp
  | cons c a ih =>
    obtain ⟨first,rest⟩ := (clear_cons ..).mp h
    cases b with
    | nil => exact False.elim (clash first u (p ++ t) e.symm)
    | cons d b =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      rw [List.utf8Encode_cons,List.utf8Encode_cons (c := c) (l := b),
        ByteArray.size_append,ByteArray.size_append]
      exact Nat.add_le_add_left (ih rest b eq) _

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def splice (src : ByteArray) (offset width : Nat) (dst : ByteArray) :=
  src.extract 0 offset ++ dst ++ src.extract (offset + width) src.size

theorem splice_eq (a p r t : ByteArray) :
    splice (a ++ (p ++ t)) a.size p.size r = a ++ (r ++ t) := by
  unfold splice
  rw [ByteArray.extract_append_eq_left rfl,← (show a ++ p ++ t = a ++ (p ++ t) from ByteArray.append_assoc),
    ByteArray.extract_append_eq_right (ByteArray.size_append.symm) ByteArray.size_append,
    ByteArray.append_assoc]

def FirstEdit (p r src dst : Text) :=
  ∃ a t : Text, src = a ++ (p ++ t) ∧
    (∀ b u : Text, src = b ++ (p ++ u) → a.utf8Encode.size ≤ b.utf8Encode.size) ∧
    splice src.utf8Encode a.utf8Encode.size p.utf8Encode.size r.utf8Encode = dst.utf8Encode

theorem edit_range {a p : Text} (h : clear p a = true) (r t : Text) :
    FirstEdit p r (a ++ (p ++ t)) (a ++ (r ++ t)) := by
  refine ⟨a,t,rfl,fun b u e => least_start h _ _ b e,?_⟩
  simp only [List.utf8Encode_append,splice_eq]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

theorem both_edits (x : Fragment) (r s t u : Nat) (tail : Text) :
    let first := assembled x r t tail
    let middle := assembled x s t tail
    let last := assembled x s u tail
    FirstEdit (marker rendering ++ dec r) (marker rendering ++ dec s) first middle ∧
    FirstEdit (marker total ++ dec t) (marker total ++ dec u) middle last := by
  constructor
  · exact edit_range (clear_extend x.safe.1 _) _ _
  · rw [separate_total,separate_total]
    exact edit_range (clear_extend (safe_to_total x s) _) _ _

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def stdout (x : Document) := (checked x).map (fun t => (String.ofList t).toByteArray)

theorem output_iff (x : Document) (b : ByteArray) :
    stdout x = some b ↔ Fits128 x.pre.phases x.renderingMs ∧ decode b = some x := by
  rw [decode_iff]
  constructor
  · intro h
    obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ok,rfl⟩ := (checked_success ..).mp hx
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    rw [stdout,(checked_success ..).mpr ⟨ok,rfl⟩]
    rfl

theorem sent (x : Document) (ok : Fits128 x.pre.phases x.renderingMs) :
    stdout x = some (encode x) ∧ (stdout x).bind decode = some x := by
  have h := (output_iff x _).mpr ⟨ok,decode_encode x⟩
  exact ⟨h,by rw [h,Option.bind_some,decode_encode]⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def verdict : Decision → AnalysisReport.Kind
  | .yes _ => .yes
  | .no _ => .no
  | .unknown _ => .unknown

def witness : Decision → Option AnalysisReport.Data
  | .yes s => some ⟨s,"in_language",s.length⟩
  | _ => none

def rejected : Decision → Option String
  | .no s => some s
  | _ => none

def diagnostic : Decision → String
  | .yes _ => "match.yes"
  | .no _ => "match.no"
  | .unknown true => "match.state_limit"
  | .unknown false => "match.timeout"

theorem slots (d : Decision) :
    ((witness d).isSome = true ↔ verdict d = .yes) ∧
    ((rejected d).isSome = true ↔ verdict d = .no) ∧
    (witness d = none ∧ rejected d = none ↔ verdict d = .unknown) := by
  cases d <;> simp [witness,rejected,verdict]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open RustNfaMatch (Stop)

def decideStop (s : String) : Stop → Decision
  | .decided true => .yes s
  | .decided false => .no s
  | .stateLimit _ => .unknown true
  | .timeout => .unknown false

theorem payload (s : String) (k : Stop) :
    (witness (decideStop s k) = some ⟨s,"in_language",s.length⟩ ↔ k = .decided true) ∧
    (rejected (decideStop s k) = some s ↔ k = .decided false) ∧
    (diagnostic (decideStop s k) = "match.timeout" ↔ k = .timeout) ∧
    (diagnostic (decideStop s k) = "match.state_limit" ↔ ∃ key, k = .stateLimit key) := by
  cases k with
  | decided b => cases b <;> simp [decideStop,witness,rejected,diagnostic]
  | timeout => simp [decideStop,witness,rejected,diagnostic]
  | stateLimit key => simp [decideStop,witness,rejected,diagnostic]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

def projection (x : Front) : AnalysisDispatch.Output :=
  ⟨verdict x.d,witness x.d,diagnostic x.d,rejected x.d,x.counters.left,
    x.counters.visited,x.counters.generated,x.settings.cap,x.settings.timeout⟩

theorem gateway (s : String) (z : Settings) (n : Nat) (t : Phases) (r : RustNfaMatch.Report) :
    projection ⟨decideStop s r.stop,z,⟨n,r.position.seen.card,r.transitions⟩,t⟩ =
      AnalysisGateway.project n z.cap z.timeout s r := by
  rcases r with ⟨k,pos,polls,gen⟩
  cases k with
  | decided b =>
    cases b
    · rfl
    · change AnalysisDispatch.Output.mk _ (some ⟨s,"in_language",s.length⟩) _ _ _ _ _ _ _ =
        AnalysisDispatch.Output.mk _ (some ⟨s,"in_language",s.toList.length⟩) _ _ _ _ _ _ _
      rw [String.length_toList]
      rfl
  | timeout => rfl
  | stateLimit key => rfl

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open RegexSourceLanguage (Policy)

def settings (policy : Policy) (cap d : Nat) : Settings :=
  ⟨match policy.alphabet with | .ascii => true | .unicode => false,
   cap,d,policy.maxRepeat,policy.dotMatchesNewline⟩

theorem settings_eq (p q : Policy) (cap d k t : Nat) :
    settings p cap d = settings q k t ↔
    p.alphabet = q.alphabet ∧ cap = k ∧ d = t ∧ p.maxRepeat = q.maxRepeat ∧
      p.dotMatchesNewline = q.dotMatchesNewline := by
  rcases p with ⟨a,_,_,_⟩
  rcases q with ⟨b,_,_,_⟩
  cases a <;> cases b <;> simp [settings]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

structure Measured where
  parsingMs : Nat
  buildMs : Nat
  validationMs : Nat
  renderingMs : Nat

def validationCost (m : Measured) : RustNfaMatch.Stop → Nat
  | .decided _ => m.validationMs
  | _ => 0

def durations (m : Measured) (o : Raw) : Phases :=
  ⟨m.parsingMs,m.buildMs,o.analysisMs,0,validationCost m o.status⟩

theorem accounting (m : Measured) (o : Raw) (s : String) :
    sum (durations m o) m.renderingMs =
      m.parsingMs + m.buildMs + o.analysisMs +
        (if verdict (decideStop s o.status) = .unknown then 0 else m.validationMs) +
          m.renderingMs := by
  simp only [sum,durations,Nat.add_zero]
  cases o.status with
  | decided b => cases b <;> simp [validationCost,decideStop,verdict]
  | timeout | stateLimit => simp [validationCost,decideStop,verdict]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def materialize (p : Policy) (c : Context) (m : Measured) (o : Raw) : Document :=
  ⟨⟨decideStop c.subject o.status,settings p c.cap c.deadline,
    ⟨c.g.states.length,o.visited,o.generated⟩,durations m o⟩,m.renderingMs⟩

theorem public_fields (p : Policy) (c : Context) (m : Measured) (r : Report) :
    projection (materialize p c m (expected c r)).pre =
      AnalysisGateway.project c.g.states.length c.cap c.deadline c.subject r :=
  gateway c.subject (settings p c.cap c.deadline) c.g.states.length (durations m (expected c r)) r

theorem backend_clock (p : Policy) (c : Context) (m : Measured) (r : Report) :
    let x := materialize p c m (expected c r)
    x.pre.phases.backend = c.nanos r.polls / 1000000 ∧
    x.pre.phases.extract = 0 ∧ x.pre.counters.generated = r.transitions ∧
    x.pre.counters.visited = r.position.seen.card := ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def runJSON (text : String) (p : Policy) (c : Context) (m : Measured) :=
  (Outer.interpret text c).bind fun o => stdout (materialize p c m o)

def within (m : Measured) (o : Raw) := Fits128 (durations m o) m.renderingMs

theorem pipeline (text : String) (p : Policy) (c : Context) (m : Measured) (b : ByteArray) :
    runJSON text p c m = some b ↔
    ∃ o, Outer.interpret text c = some o ∧ within m o ∧
      decode b = some (materialize p c m o) := by
  simp only [runJSON,Option.bind_eq_some_iff,output_iff,materialize,within]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

theorem failure (text : String) (p : Policy) (c : Context) (m : Measured) :
    runJSON text p c m = none ↔ Outer.interpret text c = none ∨
      ∃ o, Outer.interpret text c = some o ∧ ¬ within m o := by
  cases e : Outer.interpret text c with
  | none => simp [runJSON,e]
  | some o => simp [runJSON,e,stdout,checked_none,within,materialize,Fits128]

theorem admissible (text : String) (p : Policy) (c : Context) (m : Measured)
    (o : Raw) (h : Outer.interpret text c = some o) :
    (runJSON text p c m).isSome = true ↔ m.renderingMs < available (durations m o) := by
  rw [← rendering_budget]
  rcases e : runJSON text p c m with _ | b
  · have bad := (failure ..).mp e
    simp [h,within] at bad
    simp [bad]
  · obtain ⟨o',ho',ok,_⟩ := (pipeline ..).mp e
    have eq := Option.some.inj (h.symm.trans ho')
    subst o'
    exact iff_of_true rfl ok

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def recover (b : ByteArray) := (decode b).map (fun x => projection x.pre)

theorem recovery (text : String) (p : Policy) (c : Context) (m : Measured) (r : Report)
    (ran : Outer.interpret text c = some (expected c r)) (ok : within m (expected c r)) :
    (runJSON text p c m).bind recover =
      some (AnalysisGateway.project c.g.states.length c.cap c.deadline c.subject r) := by
  let x := materialize p c m (expected c r)
  have e : runJSON text p c m = some (encode x) :=
    (pipeline ..).mpr ⟨_,ran,ok,decode_encode _⟩
  rw [e,Option.bind_some,recover,decode_encode,Option.map_some]
  exact congrArg some (public_fields p c m r)

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def Correct (d : Decision) (s : String) (member fits : Prop) :=
  (∀ y, d = .yes y ↔ y = s ∧ member ∧ fits) ∧
  (∀ y, d = .no y ↔ y = s ∧ ¬ member ∧ fits) ∧
  ((∃ reason, d = .unknown reason) ↔ ¬ fits)

theorem classify (k : RustNfaMatch.Stop) (s : String) (member fits : Prop)
    (h : AnalysisContract.Answers (verdict (decideStop s k)) member fits) :
    Correct (decideStop s k) s member fits := by
  unfold Correct
  rw [← h.1,← h.2.1,← h.2.2]
  cases k with
  | decided b => cases b <;> simp [decideStop,verdict,eq_comm]
  | timeout | stateLimit => simp [decideStop,verdict]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def observe (b : ByteArray) := (decode b).map (fun x => x.pre.d)

def Semantics (b : ByteArray) (s : String) (r : Report) (member fits : Prop) :=
  (∀ y, observe b = some (.yes y) ↔ y = s ∧ member ∧ fits) ∧
  (∀ y, observe b = some (.no y) ↔ y = s ∧ ¬ member ∧ fits) ∧
  ((∃ reason, observe b = some (.unknown reason)) ↔ ¬ fits) ∧
  (observe b = some (.unknown false) ↔ r.stop = .timeout) ∧
  (observe b = some (.unknown true) ↔ ∃ k, r.stop = .stateLimit k)

theorem observed (p : Policy) (c : Context) (m : Measured) (r : Report)
    (b : ByteArray) (e : decode b = some (materialize p c m (expected c r)))
    (member fits : Prop) (h : Correct (decideStop c.subject r.stop) c.subject member fits) :
    Semantics b c.subject r member fits := by
  have v : observe b = some (decideStop c.subject r.stop) := by
    rw [observe,e,Option.map_some]; rfl
  simp only [Semantics,v,Option.some.injEq]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  cases r.stop with
  | decided b => cases b <;> simp [decideStop]
  | timeout | stateLimit => simp [decideStop]

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def Bound (b : ByteArray) (p : Policy) (c : Context) (m : Measured) (r : Report) :=
  ∃ x, decode b = some x ∧
    recover b = some (AnalysisGateway.project c.g.states.length c.cap c.deadline c.subject r) ∧
    x.pre.settings = settings p c.cap c.deadline ∧
    x.pre.counters = ⟨c.g.states.length,r.position.seen.card,r.transitions⟩ ∧
    x.pre.phases = ⟨m.parsingMs,m.buildMs,c.nanos r.polls / 1000000,0,validationCost m r.stop⟩ ∧
    x.renderingMs = m.renderingMs ∧ Fits128 x.pre.phases x.renderingMs

theorem binding (text : String) (p : Policy) (c : Context) (m : Measured) (r : Report)
    (ran : Outer.interpret text c = some (expected c r)) (b : ByteArray)
    (sentBytes : runJSON text p c m = some b) : Bound b p c m r := by
  obtain ⟨o,ret,ok,got⟩ := (pipeline ..).mp sentBytes
  have eq := Option.some.inj (ran.symm.trans ret)
  subst o
  have h := recovery text p c m r ran ok
  rw [sentBytes,Option.bind_some] at h
  exact ⟨_,got,h,rfl,rfl,rfl,rfl,ok⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def Edits (x : Document) (b : ByteArray) :=
  let p := x.pre
  let r := x.renderingMs
  ∃ middle last : Text,
    FirstEdit (marker rendering ++ dec 0) (marker rendering ++ dec r) (beforePrint p 0) middle ∧
    FirstEdit (marker total ++ dec (sum p.phases 0)) (marker total ++ dec (sum p.phases r))
      middle last ∧ b = last.utf8Encode ++ ['\n'].utf8Encode

theorem physical (x : Document) (b : ByteArray) (h : decode b = some x) : Edits x b := by
  let p := x.pre
  let r := x.renderingMs
  have e := both_edits (fragment p) 0 r (sum p.phases 0) (sum p.phases r)
    ('\n' :: semantics.emit p.settings.dotNewline)
  exact ⟨_,beforePrint p r,e.1,e.2,((decode_iff ..).mp h).trans (encoded_line x)⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals (Context Raw)
open MirLoop (expected)
open RegexSourceLanguage (Policy)
open RustNfaMatch (Report)

def Certified (text : String) (p : Policy) (c : Context) (r : Report) (member fits : Prop) :=
  ∀ m : Measured,
    (runJSON text p c m = none ↔ ¬ within m (expected c r)) ∧
    (within m (expected c r) →
      ∃ b, runJSON text p c m = some b ∧
        decode b = some (materialize p c m (expected c r)) ∧
        Bound b p c m r ∧ Edits (materialize p c m (expected c r)) b ∧
        Semantics b c.subject r member fits)

theorem certify (text : String) (p : Policy) (c : Context) (r : Report) (member fits : Prop)
    (ran : Outer.interpret text c = some (expected c r))
    (answers : AnalysisContract.Answers
      (AnalysisGateway.project c.g.states.length c.cap c.deadline c.subject r).verdict member fits) :
    Certified text p c r member fits := by
  intro m
  constructor
  · rw [failure]
    simp [ran]
  · intro ok
    let x := materialize p c m (expected c r)
    have got := decode_encode x
    have emitted : runJSON text p c m = some (encode x) :=
      (pipeline ..).mpr ⟨_,ran,ok,got⟩
    rw [← public_fields p c m r] at answers
    have right := classify r.stop c.subject member fits answers
    exact ⟨_,emitted,got,binding text p c m r ran _ emitted,physical x _ got,
      observed p c m r _ got member fits right⟩

end RegexRel.MatchJSON

namespace RegexRel.MatchJSON

open MirLocals MirLoop MirCost MirContract
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)

open SlicePublic (Fits)

theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (nanos : Nat → Nat) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr)
    (fits : s.length ≤ maxWord) :
    ∃ g start keys r xs,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      (let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
       let o := AnalysisGateway.project g.states.length cap d s r
       Outer.interpret text c = some (expected c r) ∧
       Exact r xs ∧ MirContract.execute text c (cost r) = some (xs,halt (expected c r)) ∧
       (∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r)) ∧
       (∀ n, MirContract.execute text c n =
          if cost r ≤ n then some (xs,halt (expected c r)) else none) ∧
       (∀ n, MirContract.execute text c n = none ↔ n < cost r) ∧
       AnalysisContract.check (extract cs ns a t) debug policy resources pattern s cap d (clock nanos) =
         .ok (some (.returned "in_process_automata" o)) ∧
       Earliest cap d 0 (tests (clock nanos) 0 {start} keys.tail)
         r.position.cursor (AnalysisExecute.reason r.stop) ∧
       MatchExactAdmission.Charges s.length r ∧
       o.visited = (expected c r).visited ∧ o.generated = (expected c r).generated ∧
       (o.witness = some ⟨s,"in_language",s.length⟩ ↔ (expected c r).witness = some s) ∧
       AnalysisContract.Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos)) ∧
       Certified text policy c r (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos))) := by
  obtain ⟨g,start,keys,r,xs,built,firstKey,route,ran,counts,driven,all,bound,below,reported,
    earliest,charges,vis,gen,wit,answers⟩ :=
    Outer.contract cs ns a t text ok image debug policy resources pattern s cap d nanos
      out sameWord positiveWord repeatFits parsed room fits
  let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
  exact ⟨g,start,keys,r,xs,built,firstKey,route,ran,counts,driven,all,bound,below,reported,
    earliest,charges,vis,gen,wit,answers,certify text policy c r _ _ ran answers⟩

end RegexRel.MatchJSON
