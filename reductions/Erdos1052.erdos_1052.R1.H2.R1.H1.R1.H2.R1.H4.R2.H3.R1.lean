import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1
-- Credit: @heavydawson
-- Splits the five-prime residual bundle z in {7, 11, 17, 19, 31} into four branches:
--   H1: z = 7, with the infinite quadratic-reciprocity square-kill family on a.
--   H2: z = 11, with exponent exclusions d in {3, 5, 8, 11, 13} and the infinite QR family on a.
--   H3: z = 17 or z = 19, proving 4 | e and e % 16 != 8 for z = 17, and d in {2, 3, 4, 5, 7, 16}
--       excluded for z = 19, plus the infinite QR family on a.
--   H4: z = 31, with exponent exclusions d in {3, 8, 10, 14, 16} and the infinite QR family on a.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 7) →
    41 ≤ n.factorization 7 →
    (∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
      n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 → padicValNat 2 n % 6 ≠ 5 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 8 ≠ 4 → padicValNat 2 n % 16 ≠ 8 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 7 → r.Prime → r ≠ 7 →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    (Odd (n.factorization 11) → n.factorization 11 % 6 = 1) →
    (∀ d ∈ ({3, 5, 8, 11, 13} : Finset ℕ), n.factorization 11 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 8 ≠ 4 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → r.Prime → r ≠ 11 →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 17 → n.factorization 17 % 4 = 0 ∧ n.factorization 17 % 16 ≠ 8) →
    (z = 19 → ∀ d ∈ ({2, 3, 4, 5, 7, 16} : Finset ℕ), n.factorization 19 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 → (z = 19 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (z = 19 → padicValNat 2 n % 8 ≠ 4) → padicValNat 2 n % 16 ≠ 8 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ z → r.Prime → r ≠ z →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 31) →
    (∀ d ∈ ({3, 8, 10, 14, 16} : Finset ℕ), n.factorization 31 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 → padicValNat 2 n % 6 ≠ 5 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 8 ≠ 4 → padicValNat 2 n % 16 ≠ 8 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 31 → r.Prime → r ≠ 31 →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

-- Section 1: Generic balance equation and quadratic-reciprocity helper.

theorem balance_of_unique {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hz := (hiff z).mpr rfl
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hrz ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : z ∣ n := (dvd_pow_self z (by norm_num)).trans hz.2.2
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz.1, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz.2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨_, hP, E⟩

theorem dvd_pow_add_one_zmod {p b d : ℕ}
    (h : ((b : ZMod p) ^ d + 1) = 0) : p ∣ 1 + b ^ d := by
  rw [add_comm, ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_two_pow_half_add_one {r : ℕ} (hr : r.Prime) (h8 : r % 8 = 3 ∨ r % 8 = 5) :
    r ∣ 2 ^ ((r - 1) / 2) + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have hdiv : r / 2 = (r - 1) / 2 := by omega
  have hleg : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two hr2]
    have hmod : (r : ZMod 8) = 3 ∨ (r : ZMod 8) = 5 := by
      rcases h8 with h | h
      · left; rw [← ZMod.natCast_mod, h]; rfl
      · right; rw [← ZMod.natCast_mod, h]; rfl
    rcases hmod with h | h <;> rw [h] <;> decide
  have hpow : ((2 : ZMod r) ^ (r / 2)) = (-1 : ZMod r) := by
    have h1 := legendreSym.eq_pow r (2 : ℤ)
    rw [hleg] at h1
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h1.symm
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← hdiv, hpow]
  ring

theorem excl_a_sq_family {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hr : r.Prime) (hrz : r ≠ z) (hsq : q ^ 2 ∣ r + 1) (h8 : r % 8 = 3 ∨ r % 8 = 5)
    (hmod : m % (r - 1) = (r - 1) / 2) : False := by
  have hr2 : r ≠ 2 := by omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hd_eq : 2 * ((r - 1) / 2) = r - 1 := by
    have := hr.eq_two_or_odd.resolve_left hr2
    omega
  have hdiv : 2 ^ ((r - 1) / 2) + 1 ∣ 2 ^ m + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := (r - 1) / 2) (by rw [hd_eq]; exact hmod)
    rwa [add_comm 1 (2 ^ ((r - 1) / 2)), add_comm 1 (2 ^ m)] at h
  have hrP : r ∈ P := S2 r hr hr2 (hnz hrz) ((dvd_two_pow_half_add_one hr h8).trans hdiv)
  exact S6 q hq hq2 (hnz hqz) r hrP (by simpa only [sq] using hsq)

-- Generic kill helpers for 1 + z^d | 1 + z^e.

theorem kill_sq_direct {m z e d q : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hmod : e % (2 * d) = d) (hqd : q * q ∣ 1 + z ^ d) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hd : 1 + z ^ d ∣ 1 + z ^ e := one_add_pow_dvd_of_odd_mul hmod
  exact S_sq hP hK E hq hq2 (hnz hqz) (((hqd.trans hd).mul_left _).mul_right _)

theorem kill_S6_direct {m z e d p q : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hmod : e % (2 * d) = d) (hpd : p ∣ 1 + z ^ d) (hqsq : q * q ∣ p + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, -, -, -, -, S6, S7, -⟩ := facts hP hK E
  have gp : p ∈ P := S7 p hp hp2 (hnz hpz) (hpd.trans (one_add_pow_dvd_of_odd_mul hmod))
  exact S6 q hq hq2 (hnz hqz) p gp hqsq

theorem kill_S8_direct {m z e d p q : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hmod : e % (2 * d) = d) (hpd : p ∣ 1 + z ^ d) (hqd : q ∣ 1 + z ^ d) (hqp : q ∣ p + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, -, -, -, -, -, S7, S8⟩ := facts hP hK E
  have hd : 1 + z ^ d ∣ 1 + z ^ e := one_add_pow_dvd_of_odd_mul hmod
  have gp : p ∈ P := S7 p hp hp2 (hnz hpz) (hpd.trans hd)
  exact S8 q hq hq2 (hnz hqz) (hqd.trans hd) p gp hqp

-- Section 2: Exponent kills for z = 11, 17, 19, 31.

theorem kills_z11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({3, 5, 8, 11, 13} : Finset ℕ), e % (2 * d) ≠ d := by
  intro d hd hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact kill_sq_direct (q := 3) (by norm_num) hP E (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num)
  · exact kill_S8_direct (by norm_num) hP E (p := 13421) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num) (by norm_num) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 17) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 89) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 53) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)

theorem kills_z17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p) :
    e % 4 = 0 ∧ e % 16 ≠ 8 := by
  have h1 : e % 2 ≠ 1 := fun hmod =>
    kill_sq_direct (by norm_num) hP E (d := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num)
  have h2 : e % 4 ≠ 2 := fun hmod =>
    kill_S8_direct (by norm_num) hP E (d := 2) (p := 29) (q := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num) (by norm_num) (by norm_num)
  have h8 : e % 16 ≠ 8 := fun hmod =>
    kill_S6_direct (by norm_num) hP E (d := 8) (p := 18913) (q := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  exact ⟨by omega, h8⟩

theorem kills_z19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({2, 3, 4, 5, 7, 16} : Finset ℕ), e % (2 * d) ≠ d := by
  intro d hd hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hK : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ ({19} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
    have hnz : ∀ {c : ℕ}, c ≠ 19 → c ∉ ({19} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, -, S3, -, -, -, S7, -⟩ := facts hP hK E
    have g181 : 181 ∈ P := S7 181 (by norm_num) (by norm_num) (hnz (by norm_num))
      ((by norm_num : 181 ∣ 1 + 19 ^ 2).trans (one_add_pow_dvd_of_odd_mul hmod))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    have := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)
    omega
  · exact kill_sq_direct (q := 7) (by norm_num) hP E (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 17) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_sq_direct (q := 5) (by norm_num) hP E (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 197) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 97) (q := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)

theorem kills_z31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({3, 8, 10, 14, 16} : Finset ℕ), e % (2 * d) ≠ d := by
  intro d hd hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact kill_sq_direct (q := 7) (by norm_num) hP E (by norm_num) (by norm_num) (by norm_num) hmod (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 17) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S8_direct (by norm_num) hP E (p := 181) (q := 13) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char))
      (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 7253) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)
  · exact kill_S6_direct (by norm_num) hP E (p := 1889) (q := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmod (dvd_pow_add_one_zmod (by reduce_mod_char)) (by norm_num)

-- Section 3: Main reduction.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h z hz hiff hodd h7 h63 h105 h147 h65 h20 h28 h84 h168 h4096 hr => ?_⟩
  obtain ⟨P, hP, E⟩ := balance_of_unique h hiff
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h7le, h7d⟩ := h7 rfl
    have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 7 → r.Prime → r ≠ 7 →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family (by norm_num) hP E hq hq2 hqz hrr hrz hsq h8 hm
    exact (h1 n h hiff h7le h7d h63 (h105 (by norm_num)) (h147 (by norm_num) (by norm_num))
      (h65 (by norm_num)) h20 (h28 (by norm_num)) (h84 (by norm_num))
      (h168 (by norm_num) (by norm_num) (by norm_num)) (h4096 (by norm_num)) hr ha_inf).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → r.Prime → r ≠ 11 →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family (by norm_num) hP E hq hq2 hqz hrr hrz hsq h8 hm
    exact (h2 n h hiff (hodd (by norm_num)) (kills_z11 hP E) h63 h20 (h28 (by norm_num))
      (h84 (by norm_num)) (h4096 (by norm_num)) hr ha_inf).trans
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → r.Prime → r ≠ 17 →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family (by norm_num) hP E hq hq2 hqz hrr hrz hsq h8 hm
    exact (h3 n h 17 (by simp) hiff (fun _ => kills_z17 hP E) (fun h' => by norm_num at h')
      h63 (h105 (by norm_num)) (h147 (by norm_num) (by norm_num)) (fun h' => by norm_num at h')
      h20 (h28 (by norm_num)) (fun h' => by norm_num at h')
      (h168 (by norm_num) (by norm_num) (by norm_num)) (h4096 (by norm_num)) hr ha_inf).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 19 → r.Prime → r ≠ 19 →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family (by norm_num) hP E hq hq2 hqz hrr hrz hsq h8 hm
    exact (h3 n h 19 (by simp) hiff (fun h' => by norm_num at h') (fun _ => kills_z19 hP E)
      h63 (h105 (by norm_num)) (h147 (by norm_num) (by norm_num)) (fun _ => h65 (by norm_num))
      h20 (h28 (by norm_num)) (fun _ => h84 (by norm_num))
      (h168 (by norm_num) (by norm_num) (by norm_num)) (h4096 (by norm_num)) hr ha_inf).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 31 → r.Prime → r ≠ 31 →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family (by norm_num) hP E hq hq2 hqz hrr hrz hsq h8 hm
    exact (h4 n h hiff (kills_z31 hP E) h63 (h105 (by norm_num)) (h147 (by norm_num) (by norm_num))
      (h65 (by norm_num)) h20 (h28 (by norm_num)) (h84 (by norm_num))
      (h168 (by norm_num) (by norm_num) (by norm_num)) (h4096 (by norm_num)) hr ha_inf).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
