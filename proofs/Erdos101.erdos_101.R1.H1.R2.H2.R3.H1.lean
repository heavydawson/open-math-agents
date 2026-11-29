import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

/-! Four-part saturation for Erdős Problem 101 `R1.H1.R2.H2.R3.H1`. -/

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H1 := by
  intro S W0 W1 W2 W3 h0S h1S h2S h3S d01 d02 d03 d12 d13 d23 B hB L hLB x hxS hxL
  obtain ⟨hL4, hW0, hW1, hW2, hW3⟩ := hB L hLB
  let P : Finset ℝ² → Finset ℝ² := fun T => T.filter (fun p => p ∈ L)
  have hS4 : (P S).card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hL4
  have hsub : P (W0 ∪ W1 ∪ W2 ∪ W3) ⊆ P S := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hpL⟩
    refine Finset.mem_filter.mpr ⟨?_, hpL⟩
    rcases Finset.mem_union.mp hpU with hp012 | hp3
    · rcases Finset.mem_union.mp hp012 with hp01 | hp2
      · rcases Finset.mem_union.mp hp01 with hp0 | hp1
        · exact h0S hp0
        · exact h1S hp1
      · exact h2S hp2
    · exact h3S hp3
  have hP_union : ∀ A C : Finset ℝ², Disjoint A C → (P (A ∪ C)).card = (P A).card + (P C).card := by
    intro A C hAC
    have hdisj : Disjoint (P A) (P C) :=
      hAC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [show P (A ∪ C) = P A ∪ P C from Finset.filter_union (fun p => p ∈ L) A C,
      Finset.card_union_of_disjoint hdisj]
  have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hU4 : (P (W0 ∪ W1 ∪ W2 ∪ W3)).card = 4 := by
    rw [hP_union _ _ h0123, hP_union _ _ h012, hP_union _ _ d01]
    dsimp [P]
    rw [hW0, hW1, hW2, hW3]
  have heq : P (W0 ∪ W1 ∪ W2 ∪ W3) = P S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxP : x ∈ P (W0 ∪ W1 ∪ W2 ∪ W3) := heq ▸ Finset.mem_filter.mpr ⟨hxS, hxL⟩
  exact (Finset.mem_filter.mp hxP).1
