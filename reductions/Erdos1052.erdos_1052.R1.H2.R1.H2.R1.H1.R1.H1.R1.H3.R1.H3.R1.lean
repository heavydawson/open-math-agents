import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1
-- Splits step H3 (128 | a, |S| >= 2, 223/991/1783 thick branch) into 4 sharper branches
-- by extending the parent's Fermat-kernel forcing from F_4, F_6 to F_7..F_12.
-- Credits @MechaNuggan (note #192122) for the F_7 two-factor kernel forcing observation.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 2 ∣ n → 5704689200685129054721 ^ 2 ∣ n → 3 ≤ S.card →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    1024 ∣ padicValNat 2 n →
    (padicValNat 2 n % 2048 = 1024 → 45592577 ^ 2 ∣ n ∧ 6487031809 ^ 2 ∣ n ∧ 3 ≤ S.card) →
    (padicValNat 2 n % 4096 = 2048 → 319489 ^ 2 ∣ n ∧ 974849 ^ 2 ∣ n ∧ 3 ≤ S.card) →
    (padicValNat 2 n % 8192 = 4096 → 114689 ^ 2 ∣ n ∧ 26017793 ^ 2 ∣ n ∧ 63766529 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    padicValNat 2 n ≤ A

theorem zmod_ne_one {p v : ℕ} (hv1 : 1 < v) (hvp : v < p) : (v : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem prime_dvd_pow_eq {q r k : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)

theorem dvd_pow_add_one_zmod {p d : ℕ} (h : (2 : ZMod p) ^ d + 1 = 0) : p ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_fermat_of_mod {p c m : ℕ} (hc : 0 < c) (hm : m % (2 * c) = c)
    (hp : p ∣ 2 ^ c + 1) : p ∣ 2 ^ m + 1 := by
  have e : m = c * (2 * (m / (2 * c)) + 1) := by
    have hdm := Nat.div_add_mod m (2 * c)
    rw [hm] at hdm
    linarith
  rw [e]
  exact hp.trans (odd_mult ⟨m / (2 * c), rfl⟩)

theorem dvd_1024_of_cases {a : ℕ} (h128 : 128 ∣ a) (h256 : a % 256 ≠ 128)
    (h512 : a % 512 ≠ 256) (h1024 : a % 1024 ≠ 512) : 1024 ∣ a := by
  omega

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_primality 1896229 (2 : ZMod 1896229)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 1896229 - 1 = 2 ^ 2 * 3 ^ 2 * 52673 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 2) = (1896228 : ZMod 1896229) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 3) = (1634291 : ZMod 1896229) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 52673 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 52673) = (137776 : ZMod 1896229) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 (6 : ZMod 18533742247)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 18533742247 - 1 = 2 * 3 ^ 3 * 181 * 1896229 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 2) = (18533742246 : ZMod 18533742247) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
          subst hq_eq
          have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 3) = (17436423204 : ZMod 18533742247) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 181) = (4318986892 : ZMod 18533742247) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 1896229 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp hright
      subst hq_eq
      have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 1896229) = (16378712013 : ZMod 18533742247) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 (2 : ZMod 116503103764643)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 116503103764643 - 1 = 2 * 7 * 449 * 18533742247 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 2) = (116503103764642 : ZMod 116503103764643) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 7) = (10593569056013 : ZMod 116503103764643) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 449 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 449) = (12829831376547 : ZMod 116503103764643) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 18533742247 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp hright
      subst hq_eq
      have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 18533742247) = (65489195555553 : ZMod 116503103764643) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 (3 : ZMod 59649589127497217)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 59649589127497217 - 1 = 2 ^ 9 * 116503103764643 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 59649589127497217) ^ ((59649589127497217 - 1) / 2) = (59649589127497216 : ZMod 59649589127497217) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 116503103764643 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp hright
      subst hq_eq
      have hv : (3 : ZMod 59649589127497217) ^ ((59649589127497217 - 1) / 116503103764643) = (20416608684428934 : ZMod 59649589127497217) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_primality 6939437 (2 : ZMod 6939437)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 6939437 - 1 = 2 ^ 2 * 7 * 139 * 1783 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 2) = (6939436 : ZMod 6939437) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 7) = (4173844 : ZMod 6939437) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 139) = (4771566 : ZMod 6939437) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 1783 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 1783) = (1814079 : ZMod 6939437) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_primality 55515497 (3 : ZMod 55515497)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 55515497 - 1 = 2 ^ 3 * 6939437 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 55515497) ^ ((55515497 - 1) / 2) = (55515496 : ZMod 55515497) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 6939437 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp hright
      subst hq_eq
      have hv : (3 : ZMod 55515497) ^ ((55515497 - 1) / 6939437) = (6561 : ZMod 55515497) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_primality 733803839347 (2 : ZMod 733803839347)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 733803839347 - 1 = 2 * 3 * 2203 * 55515497 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 2) = (733803839346 : ZMod 733803839347) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 3) = (401179229705 : ZMod 733803839347) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 2203 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 2203) = (589562106673 : ZMod 733803839347) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 55515497 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp hright
      subst hq_eq
      have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 55515497) = (232562832822 : ZMod 733803839347) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 5704689200685129054721 - 1 = 2 ^ 9 * 3 ^ 5 * 5 * 12497 * 733803839347 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          rcases hq.dvd_mul.mp hqd with hqd | hright
          ·
            have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
            subst hq_eq
            have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 2) = (5704689200685129054720 : ZMod 5704689200685129054721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
          · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
            subst hq_eq
            have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 3) = (2079877874432748107725 : ZMod 5704689200685129054721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 5) = (10029027896913374990 : ZMod 5704689200685129054721) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 12497 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 12497) = (1509085296944985134886 : ZMod 5704689200685129054721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 733803839347 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp hright
      subst hq_eq
      have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 733803839347) = (5188443542004454288865 : ZMod 5704689200685129054721) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_primality 3853149761 (6 : ZMod 3853149761)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 3853149761 - 1 = 2 ^ 6 * 5 * 719 * 16747 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (6 : ZMod 3853149761) ^ ((3853149761 - 1) / 2) = (3853149760 : ZMod 3853149761) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (6 : ZMod 3853149761) ^ ((3853149761 - 1) / 5) = (2694843562 : ZMod 3853149761) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 719 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (6 : ZMod 3853149761) ^ ((3853149761 - 1) / 719) = (803003822 : ZMod 3853149761) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 16747 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (6 : ZMod 3853149761) ^ ((3853149761 - 1) / 16747) = (3140195378 : ZMod 3853149761) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_primality 1238926361552897 (3 : ZMod 1238926361552897)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 1238926361552897 - 1 = 2 ^ 11 * 157 * 3853149761 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (3 : ZMod 1238926361552897) ^ ((1238926361552897 - 1) / 2) = (1238926361552896 : ZMod 1238926361552897) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 157 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (3 : ZMod 1238926361552897) ^ ((1238926361552897 - 1) / 157) = (196133765836405 : ZMod 1238926361552897) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 3853149761 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp hright
      subst hq_eq
      have hv : (3 : ZMod 1238926361552897) ^ ((1238926361552897 - 1) / 3853149761) = (437771075092802 : ZMod 1238926361552897) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_primality 2424833 (3 : ZMod 2424833)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 2424833 - 1 = 2 ^ 16 * 37 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 2424833) ^ ((2424833 - 1) / 2) = (2424832 : ZMod 2424833) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 2424833) ^ ((2424833 - 1) / 37) = (2139377 : ZMod 2424833) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_45592577 : Nat.Prime 45592577 := by
  apply lucas_primality 45592577 (3 : ZMod 45592577)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 45592577 - 1 = 2 ^ 12 * 11131 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 45592577) ^ ((45592577 - 1) / 2) = (45592576 : ZMod 45592577) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 11131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 45592577) ^ ((45592577 - 1) / 11131) = (6181419 : ZMod 45592577) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas_primality 6487031809 (7 : ZMod 6487031809)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 6487031809 - 1 = 2 ^ 14 * 3 ^ 2 * 29 * 37 * 41 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          rcases hq.dvd_mul.mp hqd with hqd | hright
          ·
            have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
            subst hq_eq
            have hv : (7 : ZMod 6487031809) ^ ((6487031809 - 1) / 2) = (6487031808 : ZMod 6487031809) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
          · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
            subst hq_eq
            have hv : (7 : ZMod 6487031809) ^ ((6487031809 - 1) / 3) = (370700344 : ZMod 6487031809) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (7 : ZMod 6487031809) ^ ((6487031809 - 1) / 29) = (1706837087 : ZMod 6487031809) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (7 : ZMod 6487031809) ^ ((6487031809 - 1) / 37) = (2803872759 : ZMod 6487031809) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (7 : ZMod 6487031809) ^ ((6487031809 - 1) / 41) = (2843121849 : ZMod 6487031809) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_319489 : Nat.Prime 319489 := by
  apply lucas_primality 319489 (23 : ZMod 319489)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 319489 - 1 = 2 ^ 13 * 3 * 13 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (23 : ZMod 319489) ^ ((319489 - 1) / 2) = (319488 : ZMod 319489) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (23 : ZMod 319489) ^ ((319489 - 1) / 3) = (288206 : ZMod 319489) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (23 : ZMod 319489) ^ ((319489 - 1) / 13) = (26620 : ZMod 319489) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_974849 : Nat.Prime 974849 := by
  apply lucas_primality 974849 (3 : ZMod 974849)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 974849 - 1 = 2 ^ 13 * 7 * 17 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (3 : ZMod 974849) ^ ((974849 - 1) / 2) = (974848 : ZMod 974849) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (3 : ZMod 974849) ^ ((974849 - 1) / 7) = (487579 : ZMod 974849) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 974849) ^ ((974849 - 1) / 17) = (190050 : ZMod 974849) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_114689 : Nat.Prime 114689 := by
  apply lucas_primality 114689 (3 : ZMod 114689)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 114689 - 1 = 2 ^ 14 * 7 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 114689) ^ ((114689 - 1) / 2) = (114688 : ZMod 114689) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 114689) ^ ((114689 - 1) / 7) = (72185 : ZMod 114689) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_26017793 : Nat.Prime 26017793 := by
  apply lucas_primality 26017793 (3 : ZMod 26017793)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 26017793 - 1 = 2 ^ 16 * 397 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 26017793) ^ ((26017793 - 1) / 2) = (26017792 : ZMod 26017793) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 397 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 26017793) ^ ((26017793 - 1) / 397) = (6782830 : ZMod 26017793) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_63766529 : Nat.Prime 63766529 := by
  apply lucas_primality 63766529 (13 : ZMod 63766529)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 63766529 - 1 = 2 ^ 16 * 7 * 139 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (13 : ZMod 63766529) ^ ((63766529 - 1) / 2) = (63766528 : ZMod 63766529) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (13 : ZMod 63766529) ^ ((63766529 - 1) / 7) = (59264981 : ZMod 63766529) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (13 : ZMod 63766529) ^ ((63766529 - 1) / 139) = (36823255 : ZMod 63766529) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem card_ge_three_of_two {S : Finset ℕ} {p1 p2 : ℕ} (h1 : p1 ∈ S) (h2 : p2 ∈ S) (hne : p1 ≠ p2)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hle : (1 + 5 / (p1 : ℚ)) * (1 + 5 / (p2 : ℚ)) ≤ 2501 / 2500) : 3 ≤ S.card := by
  have hsub : ({p1, p2} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  by_contra hc
  have hS : S = {p1, p2} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)).symm
  rw [hS, Finset.prod_pair hne] at hthick
  linarith

theorem card_ge_four_of_three {S : Finset ℕ} {p1 p2 p3 : ℕ}
    (h1 : p1 ∈ S) (h2 : p2 ∈ S) (h3 : p3 ∈ S)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hle : (1 + 5 / (p1 : ℚ)) * ((1 + 5 / (p2 : ℚ)) * (1 + 5 / (p3 : ℚ))) ≤ 2501 / 2500) :
    4 ≤ S.card := by
  have hsub : ({p1, p2, p3} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({p1, p2, p3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hcard : 3 ≤ S.card := by
    have := Finset.card_le_card hsub
    omega
  by_contra hc
  have hS : S = {p1, p2, p3} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hS, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at hthick
  linarith

theorem fermat_high_forcing {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    (padicValNat 2 n % 256 = 128 →
      59649589127497217 ^ 2 ∣ n ∧ 5704689200685129054721 ^ 2 ∣ n ∧ 3 ≤ S.card) ∧
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 2048 = 1024 → 45592577 ^ 2 ∣ n ∧ 6487031809 ^ 2 ∣ n ∧ 3 ≤ S.card) ∧
    (padicValNat 2 n % 4096 = 2048 → 319489 ^ 2 ∣ n ∧ 974849 ^ 2 ∣ n ∧ 3 ≤ S.card) ∧
    (padicValNat 2 n % 8192 = 4096 →
      114689 ^ 2 ∣ n ∧ 26017793 ^ 2 ∣ n ∧ 63766529 ^ 2 ∣ n ∧ 4 ≤ S.card) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have toSq : ∀ q, q ∈ S → q ^ 2 ∣ n := fun q hq => ((hS q).mp hq).2.2
  have force_of_bad : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ n → q ∣ p + 1 → p ∈ S := by
    intro p q hp hp2 hpd hq hq2 hqlt hqnd hqp
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    have hqP := S1 q hq hq2 (big_notMem hNb (lt_trans hqlt (by norm_num))) p hpP hqp
    exact hqnd ((hmem q).mp hqP).2.2.1
  have force_of_S2 : ∀ (p q r : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 2100 → r ∈ P → p ≠ r → q ∣ p + 1 → q ∣ r + 1 → p ∈ S := by
    intro p q r hp hp2 hpd hq hq2 hqlt hrP hne hqp hqr
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    have := S2 q hq hq2 (big_notMem hNb hqlt) p hpP r hrP hqp hqr
    exact hne this
  have not_dvd : ∀ q : ℕ, q.Prime → q < 1899 →
      q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 991 → q ≠ 1783 → ¬ q ∣ n := by
    intro q hq hqlt h2' h3' h5' h7' h19' h31' h223' h991' h1783' hqd
    rcases hl q hq hqd hqlt with e | e | e | e | e | e | e | e | e
    · exact h2' e
    · exact h3' e
    · exact h5' e
    · exact h7' e
    · exact h19' e
    · exact h31' e
    · exact h223' e
    · exact h991' e
    · exact h1783' e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have h1d : 59649589127497217 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 128) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h2d : 5704689200685129054721 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 128) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h1S : 59649589127497217 ∈ S :=
      force_of_bad 59649589127497217 733 prime_59649589127497217 (by norm_num) h1d
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have h2S : 5704689200685129054721 ∈ S :=
      force_of_S2 5704689200685129054721 7 223 prime_5704689200685129054721 (by norm_num) h2d
        (by norm_num) (by norm_num) (by norm_num) m223 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨toSq _ h1S, toSq _ h2S, card_ge_three_of_two h1S h2S (by norm_num) hthick (by norm_num)⟩
  · intro hm
    have hd : 1238926361552897 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 256) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    exact toSq _ (force_of_S2 1238926361552897 3 5 prime_1238926361552897 (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num) m5 (by norm_num) (by norm_num) (by norm_num))
  · intro hm
    have hd : 2424833 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 512) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    exact toSq _ (force_of_bad 2424833 107 prime_2424833 (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num)
      (not_dvd 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num))
  · intro hm
    have h1d : 45592577 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 1024) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h2d : 6487031809 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 1024) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h1S : 45592577 ∈ S :=
      force_of_bad 45592577 23 prime_45592577 (by norm_num) h1d
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have h2S : 6487031809 ∈ S :=
      force_of_S2 6487031809 5 19 prime_6487031809 (by norm_num) h2d
        (by norm_num) (by norm_num) (by norm_num) m19 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨toSq _ h1S, toSq _ h2S, card_ge_three_of_two h1S h2S (by norm_num) hthick (by norm_num)⟩
  · intro hm
    have h1d : 319489 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 2048) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h2d : 974849 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 2048) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h1S : 319489 ∈ S :=
      force_of_bad 319489 43 prime_319489 (by norm_num) h1d
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have h2S : 974849 ∈ S :=
      force_of_bad 974849 67 prime_974849 (by norm_num) h2d
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ h1S, toSq _ h2S, card_ge_three_of_two h1S h2S (by norm_num) hthick (by norm_num)⟩
  · intro hm
    have h1d : 114689 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 4096) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h2d : 26017793 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 4096) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h3d : 63766529 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_fermat_of_mod (c := 4096) (by norm_num) hm (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h1S : 114689 ∈ S :=
      force_of_S2 114689 3 5 prime_114689 (by norm_num) h1d
        (by norm_num) (by norm_num) (by norm_num) m5 (by norm_num) (by norm_num) (by norm_num)
    have h2S : 26017793 ∈ S :=
      force_of_bad 26017793 11 prime_26017793 (by norm_num) h2d
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have h3S : 63766529 ∈ S :=
      force_of_S2 63766529 3 5 prime_63766529 (by norm_num) h3d
        (by norm_num) (by norm_num) (by norm_num) m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨toSq _ h1S, toSq _ h2S, toSq _ h3S,
      card_ge_four_of_three h1S h2S h3S (by norm_num) (by norm_num) (by norm_num) hthick (by norm_num)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hk hc h128 => ?_⟩
  obtain ⟨hF7, hF8, hF9, hF10, hF11, hF12⟩ :=
    fermat_high_forcing h hS hadm1 hadm2 h3 h5 h7 h19 h223 hl h48 hk
  by_cases h256 : padicValNat 2 n % 256 = 128
  · obtain ⟨hp1, hp2, hc3⟩ := hF7 h256
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hk hc h128 h256 hp1 hp2 hc3).trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases h512 : padicValNat 2 n % 512 = 256
    · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
        h223 h991 h1783 h48 hk hc h128 h512 (hF8 h512)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · by_cases h1024 : padicValNat 2 n % 1024 = 512
      · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
          h223 h991 h1783 h48 hk hc h128 h1024 (hF9 h1024)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hd1024 : 1024 ∣ padicValNat 2 n := dvd_1024_of_cases h128 h256 h512 h1024
        exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
          h223 h991 h1783 h48 hk hc h128 hd1024 hF10 hF11 hF12).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
