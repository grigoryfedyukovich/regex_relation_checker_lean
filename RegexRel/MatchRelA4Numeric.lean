module

public import RegexRel.MatchRelA4NumericArithmetic

@[expose] public section
namespace RegexRel.MatchRelA4Numeric

open MatchJSON (Text dec)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def pad : Nat → Nat → Text
  | 0, _ => []
  | width + 1, n => pad width (n / 10) ++ [Nat.digitChar (n % 10)]

theorem decimal_split (width n : Nat) (hn : 0 < n / 10^width) :
    dec n = dec (n / 10^width) ++ pad width n := by
  induction width generalizing n with
  | zero => simp [pad]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (10^k) 10, ← Nat.div_div_eq_div_mul] at hn ⊢
    have ne : 10 ≤ n := by
      have nz : 0 < n / 10 := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_div] at hn; omega)
      omega
    unfold dec
    rw [Nat.toDigits_of_base_le (by decide : 1 < 10) ne]
    change dec (n / 10) ++ _ = _
    rw [ih _ hn]
    simp [pad, List.append_assoc]
    rfl

def tenthChars : List Char := ['0','1','2','3','4','5','6','7','8','9']

theorem decimal_char (n : Nat) (h : n < 10) :
    tenthChars[n]?.getD '0' = Nat.digitChar n := by
  have finite : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases finite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.digitChar_eq_zero.mpr rfl).symm
  · exact (Nat.digitChar_eq_one.mpr rfl).symm
  · exact (Nat.digitChar_eq_two.mpr rfl).symm
  · exact (Nat.digitChar_eq_three.mpr rfl).symm
  · exact (Nat.digitChar_eq_four.mpr rfl).symm
  · exact (Nat.digitChar_eq_five.mpr rfl).symm
  · exact (Nat.digitChar_eq_six.mpr rfl).symm
  · exact (Nat.digitChar_eq_seven.mpr rfl).symm
  · exact (Nat.digitChar_eq_eight.mpr rfl).symm
  · exact (Nat.digitChar_eq_nine.mpr rfl).symm

theorem pair_exact (n : Nat) (hn : n < 100) :
    pair pinned n = [Nat.digitChar (n / 10), Nat.digitChar (n % 10)] := by
  have table : pinned.digits = List.ofFn (fun i : Fin 200 =>
      tenthChars[(if i.val % 2 = 0 then i.val / 20 else i.val / 2 % 10)]?.getD '0') := rfl
  simp only [pair, table, List.getElem?_ofFn, dite_eq_left (by omega : 2 * n < 200),
    dite_eq_left (by omega : 2 * n + 1 < 200), Option.getD_some]
  rw [ite_eq_left (by omega : 2 * n % 2 = 0),
    ite_eq_right (by omega : ¬(2 * n + 1) % 2 = 0),
    show 2 * n / 20 = n / 10 by omega, show (2 * n + 1) / 2 = n by omega,
    decimal_char _ (by omega : n / 10 < 10), decimal_char _ (by omega : n % 10 < 10)]

theorem pair_indices (n : Nat) (hn : n < 100) :
    2 * n + 1 < pinned.digits.length := by
  rw [compiled_operand_widths.1]
  omega

theorem quad_exact (n : Nat) (hn : n < 10000) :
    quad pinned n = pad 4 n := by
  simp only [quad, div100_exact n hn]
  rw [pair_exact (n / 100) (by omega), pair_exact (n % 100) (by omega)]
  change [Nat.digitChar (n / 100 / 10), Nat.digitChar (n / 100 % 10)] ++ _ =
    [Nat.digitChar (n / 10 / 10 / 10 % 10), Nat.digitChar (n / 10 / 10 % 10),
      Nat.digitChar (n / 10 % 10), Nat.digitChar (n % 10)]
  rw [show n / 100 / 10 = n / 10 / 10 / 10 % 10 by omega,
    show n / 100 % 10 = n / 10 / 10 % 10 by omega,
    show n % 100 / 10 = n / 10 % 10 by omega,
    show n % 100 % 10 = n % 10 by omega]
  rfl

theorem pad_mod (width n : Nat) : pad width (n % 10^width) = pad width n := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    rw [Nat.pow_succ, pad, pad, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, ih]

theorem pad_four (width n : Nat) :
    pad (width + 4) n = pad width (n / 10000) ++ pad 4 (n % 10000) := by
  have a : n / 10 / 10 / 10 / 10 = n / 10000 := by omega
  have b : n / 10 / 10 / 10 % 10 = n % 10000 / 10 / 10 / 10 % 10 := by omega
  have c : n / 10 / 10 % 10 = n % 10000 / 10 / 10 % 10 := by omega
  have d : n / 10 % 10 = n % 10000 / 10 % 10 := by omega
  have e : n % 10 = n % 10000 % 10 := by omega
  change ((((pad width (n / 10 / 10 / 10 / 10) ++ _) ++ _) ++ _) ++ _) = _
  simp only [show pad 4 (n % 10000) =
      [Nat.digitChar (n % 10000 / 10 / 10 / 10 % 10), Nat.digitChar (n % 10000 / 10 / 10 % 10),
        Nat.digitChar (n % 10000 / 10 % 10), Nat.digitChar (n % 10000 % 10)] from rfl,
    a, b, c, d, e, List.append_assoc]
  rfl

theorem quad_blocks_exact (count n : Nat) :
    quadBlocks pinned count n = pad (4 * count) n := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih =>
    calc
      quadBlocks pinned (count + 1) n = pad (4 * count) (n / 10000) ++ pad 4 (n % 10000) := by
        rw [quadBlocks, ih, quad_exact _ (Nat.mod_lt _ (by decide))]
      _ = pad (4 * (count + 1)) n := by rw [Nat.mul_succ]; exact (pad_four _ _).symm

theorem final_digits_exact (n : Nat) (small : n < 1000) (zero : n = 0 → original = true) :
    finalDigits pinned n original = dec n := by
  by_cases below : n < 10
  · have active : (n ≠ 0 || original) = true := by
      by_cases hn : n = 0
      · simp [zero hn]
      · simp [hn]
    simp only [finalDigits, show ¬n > 9 by omega, ite_false, active, ite_true, dec,
      Nat.toDigits_of_lt_base below, Nat.mod_eq_of_lt (show n < 16 by omega)]
  · simp only [finalDigits, show n > 9 by omega, ite_true, div100_exact n (by omega)]
    rw [pair_exact (n % 100) (by omega)]
    by_cases pairOnly : n < 100
    · rw [Nat.div_eq_of_lt pairOnly, ite_eq_left rfl, List.nil_append, Nat.mod_eq_of_lt pairOnly]
      unfold dec
      rw [Nat.toDigits_of_base_le (by decide : 1 < 10) (by omega : 10 ≤ n),
        Nat.toDigits_of_lt_base (by omega : n / 10 < 10)]
      rfl
    · rw [ite_eq_right (by omega : n / 100 ≠ 0),
        Nat.mod_eq_of_lt (by omega : n / 100 < 16)]
      unfold dec
      rw [Nat.toDigits_of_base_le (by decide : 1 < 10) (by omega : 10 ≤ n),
        Nat.toDigits_of_base_le (by decide : 1 < 10) (by omega : 10 ≤ n / 10),
        Nat.toDigits_of_lt_base (by omega : n / 10 / 10 < 10)]
      rw [show n / 10 / 10 = n / 100 by omega,
        show n / 10 % 10 = n % 100 / 10 by omega, show n % 10 = n % 100 % 10 by omega]
      rfl

theorem quad_head_exact (n : Nat) (lo : 1000 ≤ n) (hi : n < 10000) :
    dec n = pad 4 n := by
  rw [decimal_split 3 n (by change 0 < n / 1000; omega)]
  have top : n / 1000 < 10 := by omega
  rw [show dec (n / 10^3) = [Nat.digitChar (n / 1000)] from Nat.toDigits_of_lt_base top]
  change [Nat.digitChar (n / 1000)] ++ _ = _
  simp only [pad, List.nil_append, List.cons_append]
  rw [show n / 10 / 10 / 10 % 10 = n / 1000 by omega]

theorem variable_digits_positive_or_zero (n : Nat) (original : Bool)
    (zero : n = 0 → original = true) :
    variableDigits pinned n original = dec n := by
  induction n using Nat.strong_induction_on generalizing original with
  | ind n ih =>
    rw [variableDigits]
    split
    · rename_i h
      rw [quad_exact _ (Nat.mod_lt _ (by decide))]
      by_cases low : n < 10000
      · have quotient : n / 10000 = 0 := Nat.div_eq_of_lt low
        rw [quotient, variableDigits]
        change finalDigits pinned 0 false ++ pad 4 (n % 10000) = _
        rw [Nat.mod_eq_of_lt low, quad_head_exact n (by omega) low]
        rfl
      · have q : 0 < n / 10000 := by omega
        rw [ih _ (Nat.div_lt_self (by omega) (by decide)) false (by omega)]
        rw [decimal_split 4 n q]
        exact congrArg (List.append (dec (n / 10000))) (pad_mod 4 n)
    · exact final_digits_exact n (by omega) zero

theorem u64_digits_exact (n : Nat) : u64Digits pinned n = dec n := by
  exact variable_digits_positive_or_zero n (n == 0) (by intro h; simp [h])

theorem u128_digits_exact (n : Nat) (bound : n < 2^128) :
    u128Digits pinned n = dec n := by
  have qBound : n / 10^16 < 2^128 := (Nat.div_le_self ..).trans_lt bound
  have topBound : n / 10^16 / 10^16 < radix := by
    change n / 10000000000000000 / 10000000000000000 < 18446744073709551616
    omega
  rw [u128Digits]
  split
  · rename_i h
    subst n
    exact (Nat.toDigits_zero 10).symm
  · rw [div16_exact n bound]
    dsimp only
    split
    · rename_i h
      have small : n < 10^16 := by change n / 10000000000000000 = 0 at h; omega
      rw [Nat.mod_eq_of_lt small]
      exact variable_digits_positive_or_zero n false (by omega)
    · rename_i h1
      rw [div16_exact _ qBound]
      dsimp only
      split
      · rename_i h2
        have small : n / 10^16 < 10^16 := by change n / 10000000000000000 / 10000000000000000 = 0 at h2; omega
        rw [Nat.mod_eq_of_lt small, variable_digits_positive_or_zero _ false (by omega),
          quad_blocks_exact, decimal_split 16 n (by omega)]
        rw [show 4 * 4 = 16 by decide, pad_mod]
      · rename_i h2
        rw [Nat.mod_eq_of_lt topBound, variable_digits_positive_or_zero _ false (by omega),
          quad_blocks_exact, quad_blocks_exact, decimal_split 16 n (by omega),
          decimal_split 16 (n / 10^16) (by omega)]
        rw [show 4 * 4 = 16 by decide, pad_mod, pad_mod]

end RegexRel.MatchRelA4Numeric
