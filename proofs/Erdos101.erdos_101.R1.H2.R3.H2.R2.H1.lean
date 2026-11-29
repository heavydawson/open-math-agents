import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

/-! Irreducible factorization cover for Erdős Problem 101 `R1.H2.R3.H2.R2.H1`. -/

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem irred_deg_pos {F : MvPolynomial (Fin 2) ℝ} (hF : Irreducible F) :
    1 ≤ F.totalDegree := by
  by_contra! h0
  have hdeg0 : F.totalDegree = 0 := by omega
  have hC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hc0 : F.coeff 0 ≠ 0 := fun h => hF.ne_zero (by rw [hC, h, map_zero])
  exact hF.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)

theorem count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hF.ne_zero hn]
    have hdegF := irred_deg_pos hF
    have hih := ih hr
    omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H1 := by
  intro d F hF hFd
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, ?_, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
      ((MvPolynomial.totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF).trans hFd))
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    have hdvd : G ∣ F := (Multiset.dvd_prod hm).trans hassoc.dvd
    exact ⟨hirr G hm, hdvd, (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hF).trans hFd⟩
  · intro p hp
    let e := MvPolynomial.eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩
