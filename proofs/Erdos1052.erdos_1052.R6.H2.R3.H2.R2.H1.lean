import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2
import Mathlib

/-!
# Subbarao-Warren finiteness at bounded 2-adic valuation for `5 ≤ ω(n)`

Every unitary perfect number `n` with `5 ≤ n.primeFactors.card` is even (`1 ≤ padicValNat 2 n`),
since otherwise all prime powers dividing `n` would be odd and at least two distinct primes in
`n.primeFactors` would contribute factors of `2` to `∏ p, (1 + p ^ v_p(n)) = 2 * n`, forcing
`4 ∣ 2 * n`. By the 2-adic excess inequality `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`,
bounding `padicValNat 2 n ≤ A` forces `n.primeFactors.card ≤ A + 2`, and Subbarao-Warren
fixed-rank finiteness yields the desired finite set.
-/

namespace SubbaraoWarrenBoundedV2

open scoped BigOperators

lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

lemma finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  have hs := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula h
  have hn0 : n ≠ 0 := h.2.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

lemma one_le_padicValNat_two_of_card_ge_five {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ≤ n.primeFactors.card) :
    1 ≤ padicValNat 2 n := by
  by_contra h0
  have hz : padicValNat 2 n = 0 := by omega
  have h2ndvd : ¬ 2 ∣ n := by
    intro hd
    have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp hd
    rw [Nat.factorization_def n Nat.prime_two] at h1
    omega
  have h2not : 2 ∉ n.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
  have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
  have hq2 : q ≠ 2 := fun h => h2not (h ▸ hq)
  have hp_odd : Odd (p ^ n.factorization p) :=
    ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
  have hq_odd : Odd (q ^ n.factorization q) :=
    ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
  have hpeven : 2 ∣ 1 + p ^ n.factorization p := by
    have hmod := Nat.odd_iff.mp hp_odd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hqeven : 2 ∣ 1 + q ^ n.factorization q := by
    have hmod := Nat.odd_iff.mp hq_odd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hupc := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula hn
  have hqer : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [← Finset.mul_prod_erase n.primeFactors _ hp,
    ← Finset.mul_prod_erase (n.primeFactors.erase p) _ hqer, ← mul_assoc] at hupc
  have h4 : 4 ∣ 2 * n := by
    rw [← hupc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hpeven hqeven) _
  obtain ⟨t, ht⟩ := h4
  exact h2ndvd ⟨t, by omega⟩

end SubbaraoWarrenBoundedV2

open SubbaraoWarrenBoundedV2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H1 := by
  intro A
  refine (Set.Finite.biUnion (s := (↑(Finset.range (A + 3)) : Set ℕ))
    (Finset.range (A + 3)).finite_toSet (fun k _ => finite_card_primeFactors k)).subset ?_
  rintro n ⟨hn, _, h5, hA⟩
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two_of_card_ge_five hn h5
  have hex := OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.upc_mod4_three_excess_bound hn ha1
  have hcard_le : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_add_one h2]
    · rw [Finset.erase_eq_of_notMem h2]; omega
  have hlt : n.primeFactors.card < A + 3 := by omega
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, by simpa using hlt, hn, rfl⟩
