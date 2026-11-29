import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

/-! Perspective apex pencil bijection for Erdős Problem 101 `R1.H1.R2.H2.R3.H2`. -/

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

theorem shadow_card_eq {S Wi W3 : Finset ℝ²} (hdisj : Disjoint Wi W3)
    {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (Wi.filter (fun p => p ∈ L)).card = 1)
    {r₀ : ℝ²} (hr₀ : r₀ ∈ W3) :
    (Wi.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card = (B.filter (fun L => r₀ ∈ L)).card := by
  let P := B.filter (fun L => r₀ ∈ L)
  have hset : Wi.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L) =
      P.biUnion (fun L => Wi.filter (fun p => p ∈ L)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, P]
    constructor
    · rintro ⟨hp, L, hLB, hrL, hpL⟩
      exact ⟨L, ⟨hLB, hrL⟩, hp, hpL⟩
    · rintro ⟨L, ⟨hLB, hrL⟩, hp, hpL⟩
      exact ⟨hp, L, hLB, hrL, hpL⟩
  have hpdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => Wi.filter (fun p => p ∈ L)) := by
    intro L hLP M hMP hne
    obtain ⟨hLB, hrL⟩ := Finset.mem_filter.mp hLP
    obtain ⟨hMB, hrM⟩ := Finset.mem_filter.mp hMP
    apply Finset.disjoint_left.mpr
    intro p hpL hpM
    obtain ⟨hpW, hpL'⟩ := Finset.mem_filter.mp hpL
    have hpM' := (Finset.mem_filter.mp hpM).2
    have hpr : r₀ ≠ p := fun h => Finset.disjoint_left.mp hdisj (h ▸ hpW) hr₀
    have hLline : line[ℝ, r₀, p] = L :=
      OMA.R_Erdos101_erdos_101_R1.line_through (hB L hLB).1 hrL hpL' hpr
    have hMline : line[ℝ, r₀, p] = M :=
      OMA.R_Erdos101_erdos_101_R1.line_through (hB M hMB).1 hrM hpM' hpr
    exact hne (hLline.symm.trans hMline)
  rw [hset, Finset.card_biUnion hpdisj]
  have h1 : ∀ L ∈ P, (Wi.filter (fun p => p ∈ L)).card = 1 :=
    fun L hL => (hB L (Finset.mem_filter.mp hL).1).2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H2 := by
  intro η hη S W0 W1 W3 hS1 s0 s1 s3 d03 d13 B hBcard hB
  have hcount : ∑ r ∈ W3, (B.filter (fun L => r ∈ L)).card = B.card := by
    have hbip : ∑ L ∈ B, (W3.filter (fun r => r ∈ L)).card =
        ∑ r ∈ W3, (B.filter (fun L => r ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L r => r ∈ L)
    have hRHS : ∑ L ∈ B, (W3.filter (fun r => r ∈ L)).card = B.card := by
      rw [Finset.sum_congr rfl (fun L hL => (hB L hL).2.2.2)]
      simp
    exact hbip.symm.trans hRHS
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS1
  have hBpos_real : (0 : ℝ) < B.card := by
    have : 0 < η * (S.card : ℝ) ^ 2 := by positivity
    linarith
  have hW3ne : W3.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, Finset.sum_empty] at hcount
    have hBpos : 0 < B.card := by exact_mod_cast hBpos_real
    omega
  have hex : ∃ r₀ ∈ W3, η * (S.card : ℝ) ≤ ((B.filter (fun L => r₀ ∈ L)).card : ℝ) := by
    by_contra! hall
    have hsumlt : (∑ r ∈ W3, ((B.filter (fun L => r ∈ L)).card : ℝ)) <
        ∑ _r ∈ W3, (η * (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hW3ne hall
    have hsum_cast : (∑ r ∈ W3, ((B.filter (fun L => r ∈ L)).card : ℝ)) = (B.card : ℝ) := by
      exact_mod_cast hcount
    rw [hsum_cast, Finset.sum_const, nsmul_eq_mul] at hsumlt
    have hW3le : (W3.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card s3
    have : (W3.card : ℝ) * (η * (S.card : ℝ)) ≤ η * (S.card : ℝ) ^ 2 := by nlinarith
    linarith
  obtain ⟨r₀, hr₀, hr₀deg⟩ := hex
  refine ⟨r₀, hr₀, hr₀deg, ?_, ?_⟩
  · exact shadow_card_eq d03 (fun L hL => ⟨(hB L hL).1, (hB L hL).2.1⟩) hr₀
  · exact shadow_card_eq d13 (fun L hL => ⟨(hB L hL).1, (hB L hL).2.2.1⟩) hr₀
