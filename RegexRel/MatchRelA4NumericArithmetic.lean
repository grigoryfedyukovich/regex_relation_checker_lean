module

public import RegexRel.MatchRelA4NumericImage

@[expose] public section
namespace RegexRel.MatchRelA4Numeric

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem mul_high_exact (x y : Nat) : mulHigh x y = x * y / (radix * radix) := by
  let B := radix
  let xl := x % B
  let yl := y % B
  let xh := x / B
  let yh := y / B
  let lo := xl * yl
  let m := xl * yh + lo / B
  let t := xh * yl + m % B
  let high := xh * yh + m / B + t / B
  have b : 0 < B := by decide
  have dx : xh * B + xl = x := Nat.div_add_mod' x B
  have dy : yh * B + yl = y := Nat.div_add_mod' y B
  have dl : lo / B * B + lo % B = lo := Nat.div_add_mod' lo B
  have dm : m / B * B + m % B = m := Nat.div_add_mod' m B
  have dt : t / B * B + t % B = t := Nat.div_add_mod' t B
  have product : x * y = high * (B * B) + (t % B * B + lo % B) := by
    calc
      x * y = (xh * B + xl) * (yh * B + yl) := by rw [dx, dy]
      _ = (xh * yh * B + (xh * yl + xl * yh)) * B + lo := by
        dsimp only [lo]
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
      _ = (xh * yh * B + (xh * yl + xl * yh)) * B + (lo / B * B + lo % B) := by rw [dl]
      _ = (xh * yh * B + (xh * yl + m)) * B + lo % B := by
        dsimp only [m]
        simp only [Nat.add_mul]
        ac_rfl
      _ = (xh * yh * B + (xh * yl + (m / B * B + m % B))) * B + lo % B := by rw [dm]
      _ = ((xh * yh + m / B) * B + t) * B + lo % B := by
        dsimp only [t]
        simp only [Nat.add_mul]
        ac_rfl
      _ = ((xh * yh + m / B) * B + (t / B * B + t % B)) * B + lo % B := by rw [dt]
      _ = high * (B * B) + (t % B * B + lo % B) := by
        dsimp only [high]
        simp only [Nat.add_mul]
        ac_rfl
  have low : t % B * B + lo % B < B * B := by
    have ht := Nat.mod_lt t b
    have hl := Nat.mod_lt lo b
    have hmul := Nat.mul_le_mul_right B (show t % B + 1 ≤ B by omega)
    rw [Nat.add_mul] at hmul
    omega
  change high = x * y / (B * B)
  rw [product]
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul high 1, Nat.one_mul]
    exact Nat.add_lt_add_left low _

theorem div100_exact (n : Nat) (hn : n < 10000) :
    div100 pinned n = (n / 100, n % 100) := by
  change (n * 5243 / 524288, n - n * 5243 / 524288 * 100) = _
  have qr : n / 100 * 100 + n % 100 = n := Nat.div_add_mod' n 100
  have r := Nat.mod_lt n (by decide : 0 < 100)
  have q : n * 5243 / 524288 = n / 100 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [q]
  congr 1
  omega

theorem div100_checked_scale (n : Nat) (hn : n < 10000) :
    n * pinned.reciprocal100 < 2^32 ∧ (div100 pinned n).1 * 100 ≤ n := by
  rw [div100_exact n hn]
  have qr := Nat.div_add_mod' n 100
  change n * 5243 < 4294967296 ∧ n / 100 * 100 ≤ n
  omega

theorem div16_exact (n : Nat) (hn : n < 2^128) :
    div16 pinned n = (n / 10^16, n % 10^16) := by
  let D := 10000000000000000
  let M := 76624777043294442917917351357515459181
  let C := 2^179
  let E := 630438908198912
  change (if n < D then (0, n) else
      let q := mulHigh n M / 2^51
      (q, (n - q * D) % radix)) = (n / D, n % D)
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · rw [mul_high_exact, Nat.div_div_eq_div_mul]
    change (n * M / C, (n - n * M / C * D) % radix) = _
    have q : n * M / C = n / D := by
      have qr : n / D * D + n % D = n := Nat.div_add_mod' n D
      have rr : n % D < D := Nat.mod_lt n (by decide)
      have product : n * M * D = n * C + n * E := by
        rw [Nat.mul_assoc, show M * D = C + E by decide, Nat.mul_add]
      have errorBound : n * E < C := by dsimp [C, E]; omega
      have lo : (n / D * C) * D ≤ (n * M) * D := by
        rw [product, Nat.mul_right_comm]
        exact (Nat.mul_le_mul_right C (Nat.le.intro qr)).trans (Nat.le_add_right _ _)
      have hi : (n * M) * D < ((n / D + 1) * C) * D := by
        rw [product, Nat.mul_right_comm (n / D + 1) C D]
        have narrowed : n + 1 ≤ (n / D + 1) * D := by
          dsimp [D] at *
          omega
        calc
          n * C + n * E < n * C + C := Nat.add_lt_add_left errorBound _
          _ = (n + 1) * C := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ ((n / D + 1) * D) * C := Nat.mul_le_mul_right C narrowed
      apply Nat.div_eq_of_lt_le
      · exact Nat.le_of_mul_le_mul_right lo (by decide)
      · exact Nat.lt_of_mul_lt_mul_right hi
    rw [q]
    have r : n - n / D * D = n % D := by
      have qr := Nat.div_add_mod' n D
      omega
    rw [r, Nat.mod_eq_of_lt]
    exact (Nat.mod_lt n (by decide : 0 < D)).trans (by decide)

theorem div16_checked_remainder (n : Nat) (hn : n < 2^128) :
    (div16 pinned n).1 * 10^16 ≤ n ∧ (div16 pinned n).2 < 2^64 := by
  rw [div16_exact n hn]
  exact ⟨Nat.le.intro (Nat.div_add_mod' n (10^16)), (Nat.mod_lt n (by decide)).trans (by decide)⟩

end RegexRel.MatchRelA4Numeric
