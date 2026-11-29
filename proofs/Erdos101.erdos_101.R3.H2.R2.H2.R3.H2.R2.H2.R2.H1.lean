import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2

/-! Linear-minimum-degree four-point-line core extraction for `R3.H2.R2.H2.R3.H2.R2.H2.R2.H1`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem four_pts_card {S : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hl : l ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ l)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hl.2

theorem line_eq_of_mem {S : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hl : l ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) : line[ℝ, p, q] = l := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem pencil_bound_core {U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²))
    {p : ℝ²} (hp : p ∈ U) :
    3 * (L.filter (fun l => p ∈ l)).card ≤ U.card := by
  let P := L.filter (fun l => p ∈ l)
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun l => (U.filter (fun q => q ∈ l)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨hl₁L, hpl₁⟩ := Finset.mem_filter.mp hl₁
    obtain ⟨hl₂L, hpl₂⟩ := Finset.mem_filter.mp hl₂
    apply Finset.disjoint_left.mpr
    intro q hq₁ hq₂
    obtain ⟨hqp, hq₁'⟩ := Finset.mem_erase.mp hq₁
    have hq₂' := (Finset.mem_erase.mp hq₂).2
    exact hne ((line_eq_of_mem (hL l₁ hl₁L) hpl₁ (Finset.mem_filter.mp hq₁').2 hqp.symm).symm.trans
      (line_eq_of_mem (hL l₂ hl₂L) hpl₂ (Finset.mem_filter.mp hq₂').2 hqp.symm))
  have hcard : ∀ l ∈ P, (others l).card = 3 := by
    intro l hl
    obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpl⟩), four_pts_card (hL l hlL)]
  have hsub : P.biUnion others ⊆ U := by
    intro q hq
    obtain ⟨l, _, hql⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hql).2).1
  calc
    3 * P.card = ∑ l ∈ P, (others l).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

theorem pair_bound_core {U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * L.card ≤ U.card ^ 2 := by
  have hbip : ∑ l ∈ L, (U.filter (fun p => p ∈ l)).card =
      ∑ p ∈ U, (L.filter (fun l => p ∈ l)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l p => p ∈ l)
  have hsum4 : ∑ l ∈ L, (U.filter (fun p => p ∈ l)).card = 4 * L.card := by
    rw [Finset.sum_congr rfl (fun l hl => four_pts_card (hL l hl)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * L.card = 3 * (4 * L.card) := by ring
    _ = 3 * ∑ p ∈ U, (L.filter (fun l => p ∈ l)).card := by rw [← hbip, hsum4]
    _ = ∑ p ∈ U, 3 * (L.filter (fun l => p ∈ l)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ U, U.card := Finset.sum_le_sum (fun p hp => pencil_bound_core hL hp)
    _ = U.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]

theorem lines_in_subset {T U : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hUT : U ⊆ T) (hl : l ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hcov : ∀ p ∈ T, p ∈ l → p ∈ U) :
    l ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hset : (l : Set ℝ²) ∩ (U : Set ℝ²) = (l : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hUT h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcov p h2 h1⟩⟩
  have hflt : U.filter (fun p => p ∈ l) = T.filter (fun p => p ∈ l) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hUT h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hcov p h1 h2, h2⟩⟩
  have hcardU : 1 < (U.filter (fun p => p ∈ l)).card := by
    rw [hflt, four_pts_card hl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcardU
  obtain ⟨haU, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbU, hbl⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨a, haU, b, hbU, hab, line_eq_of_mem hl hal hbl hab⟩, ?_⟩
  rw [hset]
  exact hl.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1 := by
  intro m hm T A hA hTA
  let Lof : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun U => A.filter (fun l => ∀ p ∈ T, p ∈ l → p ∈ U)
  let ψ : Finset ℝ² → ℤ :=
    fun U => (2 * m : ℤ) * ((Lof U).card : ℤ) - (T.card : ℤ) * (U.card : ℤ)
  obtain ⟨U, hUmem, hUmax⟩ :=
    Finset.exists_max_image T.powerset ψ ⟨T, Finset.mem_powerset.mpr Subset.rfl⟩
  have hUT : U ⊆ T := Finset.mem_powerset.mp hUmem
  let L := Lof U
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    intro l hl
    obtain ⟨hlA, hcov⟩ := Finset.mem_filter.mp hl
    exact lines_in_subset hUT (hA l hlA) hcov
  have hLT : Lof T = A := by
    ext l
    simp only [Lof, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ p hp _; exact hp
  have hψT : (T.card : ℤ) ^ 2 ≤ ψ U := by
    have h1 : ψ T ≤ ψ U := hUmax T (Finset.mem_powerset.mpr Subset.rfl)
    have hTAZ : (T.card : ℤ) ^ 2 ≤ (m : ℤ) * (A.card : ℤ) := by exact_mod_cast hTA
    have hψT_eq : ψ T = (2 * m : ℤ) * (A.card : ℤ) - (T.card : ℤ) ^ 2 := by
      dsimp only [ψ]
      rw [hLT, sq]
    linarith
  have hTL : T.card ^ 2 ≤ 2 * m * L.card := by
    have hTLZ : (T.card : ℤ) ^ 2 ≤ (2 * m : ℤ) * (L.card : ℤ) := by
      have hTU0 : (0 : ℤ) ≤ (T.card : ℤ) * (U.card : ℤ) := by positivity
      dsimp only [ψ, L] at hψT ⊢
      linarith
    exact_mod_cast hTLZ
  have hTU : T.card ≤ 2 * m * U.card := by
    have hpair : 12 * L.card ≤ U.card ^ 2 := pair_bound_core hL4
    have h12 : 12 * T.card ^ 2 ≤ 12 * (2 * m * U.card) ^ 2 := by
      have hm1 : 1 ≤ m := hm
      have hsq : 2 * m * U.card ^ 2 ≤ 12 * (2 * m * U.card) ^ 2 := by
        have : 1 ≤ 24 * m := by omega
        nlinarith
      nlinarith
    have hsq2 : T.card ^ 2 ≤ (2 * m * U.card) ^ 2 := by omega
    by_contra! hlt
    have hlt2 : (2 * m * U.card) ^ 2 < T.card ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
    omega
  have hdeg : ∀ p ∈ U, T.card ≤ 2 * m * (L.filter (p ∈ ·)).card := by
    intro p hp
    by_contra! hlt
    let U' := U.erase p
    have hU'mem : U' ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset p U).trans hUT)
    have hmax' : ψ U' ≤ ψ U := hUmax U' hU'mem
    have hsub : L ⊆ Lof U' ∪ L.filter (p ∈ ·) := by
      intro l hl
      by_cases hpl : p ∈ l
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA hl, ?_⟩)
        intro q hqT hql
        have hqU : q ∈ U := (Finset.mem_filter.mp hl).2 q hqT hql
        have hqp : q ≠ p := fun h => hpl (h ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqp, hqU⟩
    have hLcard : L.card ≤ (Lof U').card + (L.filter (p ∈ ·)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hU'card : U'.card + 1 = U.card := by
      rw [Finset.card_erase_of_mem hp]
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    have hLcardZ : (L.card : ℤ) ≤ ((Lof U').card : ℤ) + ((L.filter (p ∈ ·)).card : ℤ) := by
      exact_mod_cast hLcard
    have hU'cardZ : (U'.card : ℤ) + 1 = (U.card : ℤ) := by exact_mod_cast hU'card
    have hltZ : (2 * m : ℤ) * ((L.filter (p ∈ ·)).card : ℤ) < (T.card : ℤ) := by
      exact_mod_cast hlt
    dsimp only [ψ, L] at hmax'
    nlinarith
  exact ⟨U, L, hUT, hLA, hTU, hTL, hL4, hdeg⟩
