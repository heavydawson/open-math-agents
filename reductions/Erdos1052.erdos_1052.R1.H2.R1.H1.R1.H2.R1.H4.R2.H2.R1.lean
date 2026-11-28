import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1
-- Credit: @heavydawson (building on @MechaNuggan's core-residue observation in note #197649)
-- Splits the 43-prime residual H2 into three branches:
--   H1: a % 4 = 2, proving:
--       (1) no odd prime r = 2 mod 3 divides 1 + z^e (since 5 | 2^a + 1 forces 5 in P and 3 | 5 + 1),
--       (2) z % 3 = 1 -> z % 8 = 3 -> Even (n.factorization z),
--       (3) infinite QR family: every prime r != 5, z with r % 3 = 2 and (r % 8 = 3 or r % 8 = 5)
--           satisfies a % (r - 1) != (r - 1) / 2.
--   H2: z = 43 and a % 16 = 8 (the sole v2(a) = 3 survivor), with the infinite QR square-kill family.
--   H3: 1048576 | a (2^20 | a, proved by stepping through all excluded v2(a) in {2..19}),
--       with the infinite QR square-kill family.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({13, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
      109, 113, 127, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 307, 331, 337,
      367, 379, 439, 499, 619} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 →
    (z % 3 = 2 → Even (n.factorization z)) →
    (z % 3 = 1 → z % 8 = 3 → Even (n.factorization z)) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → ¬ r ∣ 1 + z ^ n.factorization z) →
    (∀ r : ℕ, r.Prime → r ≠ 5 → r ≠ z → r % 3 = 2 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 43) →
    padicValNat 2 n % 16 = 8 →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ 43 → r.Prime → r ≠ 43 →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({13, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
      109, 113, 127, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 307, 331, 337,
      367, 379, 439, 499, 619} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 1048576 = 0 →
    (z % 3 = 2 → Even (n.factorization z)) →
    (∀ r ∈ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ z → r.Prime → r ≠ z →
      q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    padicValNat 2 n ≤ A

-- Section 1: Balance equation and modular helpers.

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

theorem mod_double_zero {a k k2 : ℕ} (hk : 2 * k = k2) (h1 : a % k = 0) (h2 : a % k2 ≠ k) :
    a % k2 = 0 := by
  subst hk
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h1
  have hmul : k * q % (2 * k) = k * (q % 2) := by
    rw [mul_comm 2 k, Nat.mul_mod_mul_left]
  rw [hmul] at h2 ⊢
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [hq] at h2 ⊢

theorem mod_pow2_step {a r : ℕ} (h1 : a % 2 ^ r = 0) (h2 : a % 2 ^ (r + 1) ≠ 2 ^ r) :
    a % 2 ^ (r + 1) = 0 :=
  mod_double_zero (by rw [pow_succ, mul_comm]) h1 h2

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

-- Section 2: Core-residue exclusion and parity consequence for a % 4 = 2.

theorem five_dvd_two_pow {m : ℕ} (hm4 : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  have h1 : 5 ∣ 1 + 2 ^ 2 := by norm_num
  have h2 : 1 + 2 ^ 2 ∣ 1 + 2 ^ m := one_add_pow_dvd_of_odd_mul (by omega : m % (2 * 2) = 2)
  rw [add_comm]
  exact h1.trans h2

theorem no_mod3_prime_dvd_core {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (he0 : 0 < e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hrd : r ∣ 1 + z ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, -, -, -, S7, -⟩ := facts hP hK E
  have h5a : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow hm4
  by_cases hr5 : r = 5
  · subst hr5
    exact S_sq hP hK E (by norm_num) (by norm_num) (hnz hz5.symm)
      ((mul_dvd_mul h5a hrd).mul_right _)
  · have hrz : r ≠ z := by
      rintro rfl
      have h1 : r ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self r he0.ne')).mpr hrd
      exact hr.not_dvd_one h1
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz hz5.symm) h5a
    have gr : r ∈ P := S7 r hr hr2 (hnz hrz) hrd
    have := S3 3 (by norm_num) (by norm_num) (hnz hz3.symm) 5 g5 r gr (by norm_num) (by omega)
    omega

theorem exists_odd_prime_mod3_two {k : ℕ} (hkodd : k % 2 = 1) (hk3 : k % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk1 : 1 < k := by omega
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hp2 : p ≠ 2 := by
      rintro heq
      rw [heq] at hpk
      omega
    have hp3 : p ≠ 3 := by
      rintro heq
      rw [heq] at hpk
      omega
    by_cases hpm : p % 3 = 2
    · exact ⟨p, hp, hp2, hpm, hpk⟩
    · have hp3ne0 : p % 3 ≠ 0 := by
        intro h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hp1 : p % 3 = 1 := by omega
      obtain ⟨q, hq⟩ := hpk
      have hqlt : q < k := by
        have := hp.two_le
        nlinarith
      have hqodd : q % 2 = 1 := by
        have : (p * q) % 2 = 1 := by rw [← hq]; exact hkodd
        rw [Nat.mul_mod] at this
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · simp [h0] at this
        · exact h1
      have hq3 : q % 3 = 2 := by
        have : (p * q) % 3 = 2 := by rw [← hq]; exact hk3
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨r, hr, hr2, hr3, hrq⟩ := ih q hqlt hqodd hq3
      exact ⟨r, hr, hr2, hr3, hrq.trans ⟨p, by rw [hq, mul_comm]⟩⟩

theorem pow_mod_of_mod {a b m : ℕ} (h : a % m = b) : ∀ e : ℕ, a ^ e % m = b ^ e % m
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, pow_succ, Nat.mul_mod, pow_mod_of_mod h e, h, Nat.mod_mul_mod]

theorem even_e_of_mod3_mod8 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (he0 : 0 < e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hz31 : z % 3 = 1) (hz83 : z % 8 = 3) : Even e := by
  by_contra hnot
  have heodd : e % 2 = 1 := by
    rw [Nat.even_iff] at hnot
    omega
  have hz3pow : z ^ e % 3 = 1 := by
    rw [pow_mod_of_mod hz31 e, one_pow]
    norm_num
  have hz8pow : z ^ e % 8 = 3 := by
    rw [pow_mod_of_mod hz83 e]
    have hsplit : e = 2 * (e / 2) + 1 := by omega
    rw [hsplit, pow_succ, pow_mul, Nat.mul_mod, pow_mod_of_mod (show 3 ^ 2 % 8 = 1 by norm_num), one_pow]
    norm_num
  have h4dvd : 4 ∣ 1 + z ^ e := by omega
  set k := (1 + z ^ e) / 4
  have hk4 : 4 * k = 1 + z ^ e := Nat.mul_div_cancel' h4dvd
  have hkodd : k % 2 = 1 := by omega
  have hk3 : k % 3 = 2 := by omega
  obtain ⟨r, hr, hr2, hr3, hrk⟩ := exists_odd_prime_mod3_two hkodd hk3
  have hrd : r ∣ 1 + z ^ e := hrk.trans ⟨4, by rw [← hk4, mul_comm]⟩
  exact no_mod3_prime_dvd_core hz hz3 hz5 he0 hP E hm4 hr hr2 hr3 hrd

theorem excl_a_mod3_family {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5) (hrz : r ≠ z) (hr3 : r % 3 = 2)
    (h8 : r % 8 = 3 ∨ r % 8 = 5) (hmod : m % (r - 1) = (r - 1) / 2) : False := by
  have hr2 : r ≠ 2 := by omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := prime_dvd_prime_pow hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz hz5.symm) (five_dvd_two_pow hm4)
  have hd_eq : 2 * ((r - 1) / 2) = r - 1 := by
    have := hr.eq_two_or_odd.resolve_left hr2
    omega
  have hdiv : 2 ^ ((r - 1) / 2) + 1 ∣ 2 ^ m + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := (r - 1) / 2) (by rw [hd_eq]; exact hmod)
    rwa [add_comm 1 (2 ^ ((r - 1) / 2)), add_comm 1 (2 ^ m)] at h
  have gr : r ∈ P := S2 r hr hr2 (hnz hrz) ((dvd_two_pow_half_add_one hr h8).trans hdiv)
  have := S3 3 (by norm_num) (by norm_num) (hnz hz3.symm) 5 g5 r gr (by norm_num) (by omega)
  omega

-- Section 3: Main reduction.

theorem z_ge_13 {z : ℕ}
    (hz : z ∈ ({13, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
      109, 113, 127, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 307, 331, 337,
      367, 379, 439, 499, 619} : Finset ℕ)) : 13 ≤ z := by
  fin_cases hz <;> norm_num

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h z hz hiff ha2 hzeven h20 h28 h84 h168 h4096 hr => ?_⟩
  obtain ⟨P, hP, E⟩ := balance_of_unique h hiff
  have hzinfo := (hiff z).mpr rfl
  have hz13 := z_ge_13 hz
  have hz3 : z ≠ 3 := by omega
  have hz5 : z ≠ 5 := by omega
  have he0 : 0 < n.factorization z := by
    have hn0 : n ≠ 0 := h.2.ne'
    have h2le := (hzinfo.1.pow_dvd_iff_le_factorization hn0).mp hzinfo.2.2
    omega
  by_cases ha4 : padicValNat 2 n % 4 = 2
  · have hno : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → ¬ r ∣ 1 + z ^ n.factorization z :=
      fun r hr hr2 hr3 hrd => no_mod3_prime_dvd_core hzinfo.1 hz3 hz5 he0 hP E ha4 hr hr2 hr3 hrd
    have hev : z % 3 = 1 → z % 8 = 3 → Even (n.factorization z) :=
      fun h31 h83 => even_e_of_mod3_mod8 hzinfo.1 hz3 hz5 he0 hP E ha4 h31 h83
    have hqr : ∀ r : ℕ, r.Prime → r ≠ 5 → r ≠ z → r % 3 = 2 → (r % 8 = 3 ∨ r % 8 = 5) →
        padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun r hrr hr5 hrz hr3 h8 hm => excl_a_mod3_family hzinfo.1 hz3 hz5 hP E ha4 hrr hr5 hrz hr3 h8 hm
    exact (h1 n h z hz hiff ha4 hzeven hev hno hqr h20 h28).trans (le_max_left _ _)
  · have ha_inf : ∀ q r : ℕ, q.Prime → q ≠ 2 → q ≠ z → r.Prime → r ≠ z →
        q ^ 2 ∣ r + 1 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2 :=
      fun q r hq hq2 hqz hrr hrz hsq h8 hm =>
        excl_a_sq_family hzinfo.1 hP E hq hq2 hqz hrr hrz hsq h8 hm
    by_cases h43 : z = 43 ∧ padicValNat 2 n % 16 = 8
    · rcases h43 with ⟨rfl, ha16⟩
      exact (h2 n h hiff ha16 ha_inf).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · set a := padicValNat 2 n
      have h4 : a % 4 = 0 := mod_double_zero rfl ha2 ha4
      have h8 : a % 8 = 0 := mod_double_zero rfl h4 h84
      have h16ne : a % 16 ≠ 8 := by
        intro hm
        by_cases hz43 : z = 43
        · exact h43 ⟨hz43, hm⟩
        · exact h168 hz43 hm
      have h16 : a % 2 ^ 4 = 0 := mod_double_zero rfl h8 h16ne
      have h5 : a % 2 ^ 5 = 0 := mod_pow2_step h16 (hr 4 (by simp))
      have h6 : a % 2 ^ 6 = 0 := mod_pow2_step h5 (hr 5 (by simp))
      have h7 : a % 2 ^ 7 = 0 := mod_pow2_step h6 (hr 6 (by simp))
      have h8' : a % 2 ^ 8 = 0 := mod_pow2_step h7 (hr 7 (by simp))
      have h9 : a % 2 ^ 9 = 0 := mod_pow2_step h8' (hr 8 (by simp))
      have h10 : a % 2 ^ 10 = 0 := mod_pow2_step h9 (hr 9 (by simp))
      have h11 : a % 2 ^ 11 = 0 := mod_pow2_step h10 (hr 10 (by simp))
      have h12 : a % 2 ^ 12 = 0 := mod_pow2_step h11 h4096
      have h13 : a % 2 ^ 13 = 0 := mod_pow2_step h12 (hr 12 (by simp))
      have h14 : a % 2 ^ 14 = 0 := mod_pow2_step h13 (hr 13 (by simp))
      have h15 : a % 2 ^ 15 = 0 := mod_pow2_step h14 (hr 14 (by simp))
      have h16' : a % 2 ^ 16 = 0 := mod_pow2_step h15 (hr 15 (by simp))
      have h17 : a % 2 ^ 17 = 0 := mod_pow2_step h16' (hr 16 (by simp))
      have h18 : a % 2 ^ 18 = 0 := mod_pow2_step h17 (hr 17 (by simp))
      have h19 : a % 2 ^ 19 = 0 := mod_pow2_step h18 (hr 18 (by simp))
      have h20' : a % 2 ^ 20 = 0 := mod_pow2_step h19 (hr 19 (by simp))
      have hr' : ∀ r ∈ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
          a % 2 ^ (r + 1) ≠ 2 ^ r := fun r hrm => hr r (by
            fin_cases hrm <;> simp)
      exact (h3 n h z hz hiff h20' hzeven hr' ha_inf).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1
