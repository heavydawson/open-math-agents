import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R3
-- Complementary split of step H2 (3 in S, 2 <= S.card, e(3) avoids the 25 round-4 classes):
-- proves two unconditional infinite QR+LTE forcing families (r | n and r in S) on both
-- e = n.factorization 3 (primes r = 5, 7 mod 12) and a = padicValNat 2 n (primes r = 3, 5 mod 8),
-- and splits e into 4 sharp 2-adic branches: Odd e, e % 4 = 2, e % 8 = 4, and 64 | e.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ r : ℕ, r.Prime → (r % 12 = 5 ∨ r % 12 = 7) →
      (n.factorization 3 % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (n.factorization 3 % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    Odd (n.factorization 3) → (3 ∣ n.factorization 3 → 7 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ r : ℕ, r.Prime → (r % 12 = 5 ∨ r % 12 = 7) →
      (n.factorization 3 % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (n.factorization 3 % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ r : ℕ, r.Prime → (r % 12 = 5 ∨ r % 12 = 7) →
      (n.factorization 3 % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (n.factorization 3 % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    n.factorization 3 % 8 = 4 → 41 ∣ n → (41 ∈ S ∨ 7 ∣ n) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ r : ℕ, r.Prime → (r % 12 = 5 ∨ r % 12 = 7) →
      (n.factorization 3 % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (n.factorization 3 % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    64 ∣ n.factorization 3 →
    (n.factorization 3 % 256 = 128 → 257 ∣ n) →
    (n.factorization 3 % 512 = 256 → 12289 ∣ n) →
    padicValNat 2 n ≤ A

theorem zmod_sq {p : ℕ} {a b c : ZMod p} {k k2 : ℕ} (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) :
    a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

theorem dvd_one_add_pow_zmod {b p d : ℕ} (h : 1 + (b : ZMod p) ^ d = 0) : p ∣ 1 + b ^ d := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_257_three_128 : 257 ∣ 1 + 3 ^ 128 := by
  have h1 : (3 : ZMod 257) ^ 1 = 3 := by reduce_mod_char
  have h2 : (3 : ZMod 257) ^ 2 = 9 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (3 : ZMod 257) ^ 4 = 81 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (3 : ZMod 257) ^ 8 = 136 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (3 : ZMod 257) ^ 16 = 249 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (3 : ZMod 257) ^ 32 = 64 := zmod_sq rfl h16 (by reduce_mod_char)
  have h64 : (3 : ZMod 257) ^ 64 = 241 := zmod_sq rfl h32 (by reduce_mod_char)
  have h128 : (3 : ZMod 257) ^ 128 = 256 := zmod_sq rfl h64 (by reduce_mod_char)
  exact dvd_one_add_pow_zmod (by change 1 + (3 : ZMod 257) ^ 128 = 0; rw [h128]; reduce_mod_char)

theorem dvd_12289_three_256 : 12289 ∣ 1 + 3 ^ 256 := by
  have h1 : (3 : ZMod 12289) ^ 1 = 3 := by reduce_mod_char
  have h2 : (3 : ZMod 12289) ^ 2 = 9 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (3 : ZMod 12289) ^ 4 = 81 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (3 : ZMod 12289) ^ 8 = 6561 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (3 : ZMod 12289) ^ 16 = 10643 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (3 : ZMod 12289) ^ 32 = 5736 := zmod_sq rfl h16 (by reduce_mod_char)
  have h64 : (3 : ZMod 12289) ^ 64 = 4043 := zmod_sq rfl h32 (by reduce_mod_char)
  have h128 : (3 : ZMod 12289) ^ 128 = 1479 := zmod_sq rfl h64 (by reduce_mod_char)
  have h256 : (3 : ZMod 12289) ^ 256 = 12288 := zmod_sq rfl h128 (by reduce_mod_char)
  exact dvd_one_add_pow_zmod (by change 1 + (3 : ZMod 12289) ^ 256 = 0; rw [h256]; reduce_mod_char)

theorem sq_dvd_one_add_pow_mul {r b d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1 + b ^ d) :
    r ^ 2 ∣ 1 + b ^ (r * d) := by
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨k, hk⟩ := hd
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hx : (b : ℤ) ^ d = (r : ℤ) * (k : ℤ) - 1 := by
    have hk' : (1 : ℤ) + (b : ℤ) ^ d = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  rw [mul_comm r d, pow_mul, hx, sub_eq_add_neg, add_pow]
  have hr_eq : r = (r - 2) + 2 := by omega
  have hsplit : ∑ m ∈ Finset.range (r + 1), ((r : ℤ) * k) ^ m * (-1) ^ (r - m) * (r.choose m : ℤ) =
      (-1 : ℤ) ^ r + ((r : ℤ) * k) * (-1) ^ (r - 1) * (r : ℤ) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by
    have h1 : r + 1 = (r - 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring_nf
    rw [Nat.choose_one_right]
    ring
  rw [hsplit, hodd.neg_one_pow]
  have hcancel : (1 : ℤ) + (-1 + (r : ℤ) * k * (-1) ^ (r - 1) * r +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ)) =
      (r : ℤ) ^ 2 * (k * (-1) ^ (r - 1)) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by ring
  rw [hcancel]
  apply dvd_add (dvd_mul_right _ _)
  apply Finset.dvd_sum
  intro m _
  have hm : ((r : ℤ) * k) ^ (m + 2) = (r : ℤ) ^ 2 * ((r : ℤ) ^ m * (k : ℤ) ^ (m + 2)) := by
    rw [mul_pow, pow_add]; ring
  rw [hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem qr_three_dvd {r : ℕ} (hr : r.Prime) (hrmod : r % 12 = 5 ∨ r % 12 = 7) :
    r ∣ 1 + 3 ^ ((r - 1) / 2) := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hr3 : r ≠ 3 := by omega
  have hleg : legendreSym r 3 = -1 := by
    have hrec := legendreSym.quadratic_reciprocity (p := 3) (q := r) (by norm_num) hr2 (by omega)
    rcases hrmod with h5 | h7
    · have h3r : legendreSym 3 (r : ℤ) = -1 := by
        rw [legendreSym.mod]
        have : (r : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
        rw [this]; decide
      have hsign : (-1 : ℤ) ^ ((3 / 2) * (r / 2)) = 1 := by
        have : Even (r / 2) := ⟨r / 4, by omega⟩
        have : Even ((3 / 2) * (r / 2)) := this.mul_left _
        exact this.neg_one_pow
      rw [hsign] at hrec
      have hprod : legendreSym r 3 * (-1) = 1 := by simpa [h3r] using hrec
      linarith
    · have h3r : legendreSym 3 (r : ℤ) = 1 := by
        rw [legendreSym.mod]
        have : (r : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
        rw [this]; decide
      have hsign : (-1 : ℤ) ^ ((3 / 2) * (r / 2)) = -1 := by
        have : Odd ((3 / 2) * (r / 2)) := ⟨r / 4, by omega⟩
        exact this.neg_one_pow
      rw [hsign] at hrec
      have hprod : legendreSym r 3 * 1 = -1 := by simpa [h3r] using hrec
      linarith
  have hpow := legendreSym.eq_pow r 3
  rw [hleg] at hpow
  have h1 : ((3 : ℕ) : ZMod r) ^ ((r - 1) / 2) = -1 := by
    have hdiv : r / 2 = (r - 1) / 2 := by omega
    rw [hdiv] at hpow
    simpa using hpow.symm
  apply dvd_one_add_pow_zmod
  rw [h1]
  ring

theorem qr_two_dvd {r : ℕ} (hr : r.Prime) (hrmod : r % 8 = 3 ∨ r % 8 = 5) :
    r ∣ 1 + 2 ^ ((r - 1) / 2) := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hleg : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two hr2]
    rcases hrmod with h3 | h5
    · have hr8 : ((r : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) :=
        (ZMod.natCast_eq_natCast_iff' r 3 8).mpr (by omega)
      rw [hr8]; decide
    · have hr8 : ((r : ℕ) : ZMod 8) = ((5 : ℕ) : ZMod 8) :=
        (ZMod.natCast_eq_natCast_iff' r 5 8).mpr (by omega)
      rw [hr8]; decide
  have hpow := legendreSym.eq_pow r 2
  rw [hleg] at hpow
  have h1 : ((2 : ℕ) : ZMod r) ^ ((r - 1) / 2) = -1 := by
    have hdiv : r / 2 = (r - 1) / 2 := by omega
    rw [hdiv] at hpow
    simpa using hpow.symm
  apply dvd_one_add_pow_zmod
  rw [h1]
  ring

theorem mod_double_zero {a k k2 : ℕ} (hk : 2 * k = k2) (h1 : a % k = 0) (h2 : a % k2 ≠ k) :
    a % k2 = 0 := by
  have hdm := Nat.div_add_mod a k
  rw [h1, add_zero] at hdm
  have hparity := Nat.mod_two_eq_zero_or_one (a / k)
  rcases hparity with hp | hp
  · have hq : a / k = 2 * ((a / k) / 2) := by omega
    have ha : a = k2 * ((a / k) / 2) := by rw [← hk]; nlinarith
    rw [ha, Nat.mul_mod_right]
  · have hq : a / k = 2 * ((a / k) / 2) + 1 := by omega
    have ha : a = k2 * ((a / k) / 2) + k := by rw [← hk]; nlinarith
    have hm : a % k2 = k % k2 := by rw [ha, Nat.mul_add_mod]
    have hlt : k < k2 := by
      have : k ≠ 0 := by intro h0; subst h0; simp at hk; subst hk; simp at hdm; exact h2 (by simp [hdm.symm])
      omega
    rw [Nat.mod_eq_of_lt hlt] at hm
    exact absurd hm h2

theorem dvd_sq_of_dvd_two_mul {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h : r ^ 2 ∣ 2 * n) : r ^ 2 ∣ n := by
  have hcop : Nat.Coprime (r ^ 2) 2 := (cop2 hr hr2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left h

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n hn S hS hcard hna h3 hD3 h5S h7S => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp h3).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hqr3 : ∀ r : ℕ, r.Prime → (r % 12 = 5 ∨ r % 12 = 7) →
      (n.factorization 3 % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (n.factorization 3 % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S) := by
    intro r hr hrmod
    have hr2 : r ≠ 2 := by omega
    have h2d : 2 * ((r - 1) / 2) = r - 1 := by omega
    have h2rd : 2 * (r * ((r - 1) / 2)) = r * (r - 1) := by
      rw [← mul_assoc, mul_comm 2 r, mul_assoc, h2d]
    constructor
    · intro hmod
      have hmod' : n.factorization 3 % (2 * ((r - 1) / 2)) = (r - 1) / 2 := by rwa [h2d]
      have hdvd : r ∣ 1 + 3 ^ n.factorization 3 :=
        (qr_three_dvd hr hrmod).trans (one_add_pow_dvd_of_odd_mul hmod')
      exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn h3pf hdvd)
    · intro hmod
      have hmod' : n.factorization 3 % (2 * (r * ((r - 1) / 2))) = r * ((r - 1) / 2) := by rwa [h2rd]
      have hdvd : r ^ 2 ∣ 1 + 3 ^ n.factorization 3 :=
        (sq_dvd_one_add_pow_mul hr hr2 (qr_three_dvd hr hrmod)).trans
          (one_add_pow_dvd_of_odd_mul hmod')
      have hsq : r ^ 2 ∣ n := dvd_sq_of_dvd_two_mul hr hr2 (dvd_two_mul_of_src hn h3pf hdvd)
      exact (hS r).mpr ⟨hr, hr2, hsq⟩
  have hqr2 : ∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S) := by
    intro r hr hrmod
    have hr2 : r ≠ 2 := by omega
    have h2d : 2 * ((r - 1) / 2) = r - 1 := by omega
    have h2rd : 2 * (r * ((r - 1) / 2)) = r * (r - 1) := by
      rw [← mul_assoc, mul_comm 2 r, mul_assoc, h2d]
    constructor
    · intro hmod
      have hmod' : n.factorization 2 % (2 * ((r - 1) / 2)) = (r - 1) / 2 := by rwa [h2d, h2fac]
      have hdvd : r ∣ 1 + 2 ^ n.factorization 2 :=
        (qr_two_dvd hr hrmod).trans (one_add_pow_dvd_of_odd_mul hmod')
      exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn h2pf hdvd)
    · intro hmod
      have hmod' : n.factorization 2 % (2 * (r * ((r - 1) / 2))) = r * ((r - 1) / 2) := by rwa [h2rd, h2fac]
      have hdvd : r ^ 2 ∣ 1 + 2 ^ n.factorization 2 :=
        (sq_dvd_one_add_pow_mul hr hr2 (qr_two_dvd hr hrmod)).trans
          (one_add_pow_dvd_of_odd_mul hmod')
      have hsq : r ^ 2 ∣ n := dvd_sq_of_dvd_two_mul hr hr2 (dvd_two_mul_of_src hn h2pf hdvd)
      exact (hS r).mpr ⟨hr, hr2, hsq⟩
  by_cases hodd : Odd (n.factorization 3)
  · have h37 : 3 ∣ n.factorization 3 → 7 ∣ n := by
      intro h3e
      obtain ⟨k, hk⟩ := h3e
      have hkodd : Odd k := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ho
        · exfalso; rw [hm] at hk; obtain ⟨t, ht⟩ := hodd; omega
        · exact ho
      have hmod6 : n.factorization 3 % 6 = 3 := by
        obtain ⟨m, rfl⟩ := hkodd; omega
      have hdvd : 7 ∣ 1 + 3 ^ n.factorization 3 :=
        (by norm_num : 7 ∣ 1 + 3 ^ 3).trans (one_add_pow_dvd_of_odd_mul (e0 := 3) hmod6)
      exact dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) (dvd_two_mul_of_src hn h3pf hdvd)
    exact (hA1 n hn S hS hcard hna h3 hD3 h5S h7S hqr3 hqr2 hodd h37).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have he2 : n.factorization 3 % 2 = 0 := by
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨k, hk⟩ := hodd
      omega
    by_cases h4 : n.factorization 3 % 4 = 2
    · have h5n : 5 ∣ n := by
        have hdvd : 5 ∣ 1 + 3 ^ n.factorization 3 :=
          (by norm_num : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) h4)
        exact dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) (dvd_two_mul_of_src hn h3pf hdvd)
      exact (hA2 n hn S hS hcard hna h3 hD3 h5S h7S hqr3 hqr2 h4 h5n).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have he4 : n.factorization 3 % 4 = 0 := mod_double_zero rfl he2 h4
      by_cases h8 : n.factorization 3 % 8 = 4
      · have h41n : 41 ∣ n := by
          have hdvd : 41 ∣ 1 + 3 ^ n.factorization 3 :=
            (by norm_num : 41 ∣ 1 + 3 ^ 4).trans (one_add_pow_dvd_of_odd_mul (e0 := 4) h8)
          exact dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) (dvd_two_mul_of_src hn h3pf hdvd)
        have h41or7 : 41 ∈ S ∨ 7 ∣ n := by
          by_cases h41S : 41 ∈ S
          · exact Or.inl h41S
          · apply Or.inr
            have h41pf : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h41n, hn0⟩
            have h41e : n.factorization 41 = 1 := by
              have hpos := (by norm_num : Nat.Prime 41).factorization_pos_of_dvd hn0 h41n
              have hle : ¬ 2 ≤ n.factorization 41 := fun hge =>
                h41S ((hS 41).mpr ⟨by norm_num, by norm_num,
                  ((by norm_num : Nat.Prime 41).pow_dvd_iff_le_factorization hn0).mpr hge⟩)
              omega
            have h7src : 7 ∣ 1 + 41 ^ n.factorization 41 := by rw [h41e]; norm_num
            exact dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
              (dvd_two_mul_of_src hn h41pf h7src)
        exact (hA3 n hn S hS hcard hna h3 hD3 h5S h7S hqr3 hqr2 h8 h41n h41or7).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have he8 : n.factorization 3 % 8 = 0 := mod_double_zero rfl he4 h8
        have he16 : n.factorization 3 % 16 = 0 :=
          mod_double_zero rfl he8 (hD3 8 (by simp))
        have he32 : n.factorization 3 % 32 = 0 :=
          mod_double_zero rfl he16 (hD3 16 (by simp))
        have he64 : n.factorization 3 % 64 = 0 :=
          mod_double_zero rfl he32 (hD3 32 (by simp))
        have h64d : 64 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero he64
        have h257 : n.factorization 3 % 256 = 128 → 257 ∣ n := fun hmod =>
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h3pf (dvd_257_three_128.trans (one_add_pow_dvd_of_odd_mul (e0 := 128) hmod)))
        have h12289 : n.factorization 3 % 512 = 256 → 12289 ∣ n := fun hmod =>
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h3pf (dvd_12289_three_256.trans (one_add_pow_dvd_of_odd_mul (e0 := 256) hmod)))
        exact (hA4 n hn S hS hcard hna h3 hD3 h5S h7S hqr3 hqr2 h64d h257 h12289).trans
          ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3
