import OMAReductions.R_Erdos101_erdos_101_R30

/-!
# Off-`S` ghost crossing extraction and Solymosi–Tardos multiplicity accounting

For any finite family `B` of four-point lines of `S`, let `Cross ⊆ B ×ˢ B` consist of all pairs
`(L₁, L₂)` (`L₁ ≠ L₂`) whose unique intersection point `z = g (L₁, L₂)` lies outside `S`, and set
`Ghost = Cross.image g`. By Euclidean parallelism in `ℝ²`, the lines in `B` disjoint from a fixed
`L₁ ∈ B` together with `L₁` are pairwise disjoint (`4 * B_par.card ≤ S.card`), while lines meeting
`L₁` inside `S` satisfy `3 * B_onS.card ≤ 4 * (S.card - 4)`. Combining these yields the sharp
per-line crossing bound `12 * B.card + 64 ≤ 19 * S.card + 12 * |{L₂ ∈ B | (L₁, L₂) ∈ Cross}|`,
and partitioning `Cross` by ghost intersection point yields `∑_{z ∈ Ghost} deg_B(z) * (deg_B(z) - 1) = Cross.card`.
-/

namespace GhostCrossingSpectrum

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma lineMap_coord (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap a b t i = (1 - t) * a i + t * b i := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma distinct_lines_disjoint_or_unique_inter {S : Finset ℝ²}
    {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h1 : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hne : L₁ ≠ L₂) :
    (∀ w : ℝ², ¬ (w ∈ L₁ ∧ w ∈ L₂)) ∨ (∃ z : ℝ², ∀ w : ℝ², (w ∈ L₁ ∧ w ∈ L₂) ↔ w = z) := by
  by_cases hinter : ∃ z : ℝ², z ∈ L₁ ∧ z ∈ L₂
  · right
    obtain ⟨z, hz1, hz2⟩ := hinter
    refine ⟨z, fun w => ⟨fun hw => ?_, fun heq => heq ▸ ⟨hz1, hz2⟩⟩⟩
    by_contra hwz
    have e1 := OMA.R_Erdos101_erdos_101_R30.line_through h1 hw.1 hz1 hwz
    have e2 := OMA.R_Erdos101_erdos_101_R30.line_through h2 hw.2 hz2 hwz
    exact hne (e1.symm.trans e2)
  · left
    push Not at hinter
    exact fun w hw => hinter w hw.1 hw.2

lemma disjoint_implies_det_zero {a b c d : ℝ²}
    (hdisj : ∀ w : ℝ², ¬ (w ∈ line[ℝ, a, b] ∧ w ∈ line[ℝ, c, d])) :
    (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = 0 := by
  by_contra hdet
  let det : ℝ := (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)
  let t₁ : ℝ := ((c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0)) / det
  let t₂ : ℝ := ((c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0)) / det
  have ht1 : t₁ * det = (c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0) :=
    div_mul_cancel₀ _ hdet
  have ht2 : t₂ * det = (c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0) :=
    div_mul_cancel₀ _ hdet
  have heq : AffineMap.lineMap a b t₁ = AffineMap.lineMap c d t₂ := by
    ext i
    rw [lineMap_coord, lineMap_coord]
    fin_cases i
    · change (1 - t₁) * a 0 + t₁ * b 0 = (1 - t₂) * c 0 + t₂ * d 0
      have hmul : ((1 - t₁) * a 0 + t₁ * b 0 - ((1 - t₂) * c 0 + t₂ * d 0)) * det = 0 := by
        dsimp only [det]
        linear_combination (b 0 - a 0) * ht1 - (d 0 - c 0) * ht2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet)
    · change (1 - t₁) * a 1 + t₁ * b 1 = (1 - t₂) * c 1 + t₂ * d 1
      have hmul : ((1 - t₁) * a 1 + t₁ * b 1 - ((1 - t₂) * c 1 + t₂ * d 1)) * det = 0 := by
        dsimp only [det]
        linear_combination (b 1 - a 1) * ht1 - (d 1 - c 1) * ht2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet)
  have hm1 : AffineMap.lineMap a b t₁ ∈ line[ℝ, a, b] :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t₁, rfl⟩
  have hm2 : AffineMap.lineMap a b t₁ ∈ line[ℝ, c, d] := by
    rw [heq]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t₂, rfl⟩
  exact hdisj (AffineMap.lineMap a b t₁) ⟨hm1, hm2⟩

lemma mem_line_det_zero {a b u w : ℝ²} (hdet : (u 0 - w 0) * (b 1 - a 1) - (u 1 - w 1) * (b 0 - a 0) = 0)
    (hab : a ≠ b) (hw : w ∈ line[ℝ, a, b]) : u ∈ line[ℝ, a, b] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
  have hw0 : w 0 = (1 - t) * a 0 + t * b 0 := by
    simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v 0) ht.symm
  have hw1 : w 1 = (1 - t) * a 1 + t * b 1 := by
    simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v 1) ht.symm
  have hne_coord : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith [h0.1]
    · change a 1 = b 1; linarith [h0.2]
  rcases hne_coord with h0 | h1
  · let s : ℝ := t + (u 0 - w 0) / (b 0 - a 0)
    have hs : (s - t) * (b 0 - a 0) = u 0 - w 0 := by
      dsimp only [s]
      rw [add_sub_cancel_left]
      exact div_mul_cancel₀ _ h0
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨s, ?_⟩
    ext i
    rw [lineMap_coord]
    fin_cases i
    · change (1 - s) * a 0 + s * b 0 = u 0
      linear_combination -hw0 + hs
    · change (1 - s) * a 1 + s * b 1 = u 1
      have hmul : ((1 - s) * a 1 + s * b 1 - u 1) * (b 0 - a 0) = 0 := by
        linear_combination -(b 0 - a 0) * hw1 + (b 1 - a 1) * hs + hdet
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h0)
  · let s : ℝ := t + (u 1 - w 1) / (b 1 - a 1)
    have hs : (s - t) * (b 1 - a 1) = u 1 - w 1 := by
      dsimp only [s]
      rw [add_sub_cancel_left]
      exact div_mul_cancel₀ _ h1
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨s, ?_⟩
    ext i
    rw [lineMap_coord]
    fin_cases i
    · change (1 - s) * a 0 + s * b 0 = u 0
      have hmul : ((1 - s) * a 0 + s * b 0 - u 0) * (b 1 - a 1) = 0 := by
        linear_combination -(b 1 - a 1) * hw0 + (b 0 - a 0) * hs - hdet
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h1)
    · change (1 - s) * a 1 + s * b 1 = u 1
      linear_combination -hw1 + hs

lemma parallel_lines_pairwise_disjoint {S : Finset ℝ²}
    {L₀ L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h0 : L₀ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h1 : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h01 : ∀ w : ℝ², ¬ (w ∈ L₀ ∧ w ∈ L₁))
    (h02 : ∀ w : ℝ², ¬ (w ∈ L₀ ∧ w ∈ L₂))
    (h12 : L₁ ≠ L₂) :
    ∀ w : ℝ², ¬ (w ∈ L₁ ∧ w ∈ L₂) := by
  intro w ⟨hw1, hw2⟩
  obtain ⟨⟨a₀, _, b₀, _, hab0, rfl⟩, _⟩ := h0
  obtain ⟨⟨a₁, _, b₁, _, hab1, rfl⟩, _⟩ := h1
  obtain ⟨⟨a₂, _, b₂, _, hab2, rfl⟩, _⟩ := h2
  have hd01 := disjoint_implies_det_zero h01
  have hd02 := disjoint_implies_det_zero h02
  have hne0 : b₀ 0 - a₀ 0 ≠ 0 ∨ b₀ 1 - a₀ 1 ≠ 0 := by
    by_contra hbot
    push Not at hbot
    apply hab0
    ext i
    fin_cases i
    · change a₀ 0 = b₀ 0; linarith [hbot.1]
    · change a₀ 1 = b₀ 1; linarith [hbot.2]
  have hd12 : (b₁ 0 - a₁ 0) * (b₂ 1 - a₂ 1) - (b₁ 1 - a₁ 1) * (b₂ 0 - a₂ 0) = 0 := by
    rcases hne0 with hnz | hnz
    · have hm : (b₀ 0 - a₀ 0) * ((b₁ 0 - a₁ 0) * (b₂ 1 - a₂ 1) - (b₁ 1 - a₁ 1) * (b₂ 0 - a₂ 0)) = 0 := by
        linear_combination (b₁ 0 - a₁ 0) * hd02 - (b₂ 0 - a₂ 0) * hd01
      exact (mul_eq_zero.mp hm).resolve_left hnz
    · have hm : (b₀ 1 - a₀ 1) * ((b₁ 0 - a₁ 0) * (b₂ 1 - a₂ 1) - (b₁ 1 - a₁ 1) * (b₂ 0 - a₂ 0)) = 0 := by
        linear_combination (b₁ 1 - a₁ 1) * hd02 - (b₂ 1 - a₂ 1) * hd01
      exact (mul_eq_zero.mp hm).resolve_left hnz
  let u : ℝ² := if a₁ = w then b₁ else a₁
  have huw : u ≠ w := by
    dsimp only [u]
    split_ifs with heq
    · exact fun h => hab1 (heq.trans h.symm)
    · exact heq
  have huL1 : u ∈ line[ℝ, a₁, b₁] := by
    dsimp only [u]
    split_ifs
    · exact right_mem_affineSpan_pair ℝ a₁ b₁
    · exact left_mem_affineSpan_pair ℝ a₁ b₁
  have hdet_uw1 : (u 0 - w 0) * (b₁ 1 - a₁ 1) - (u 1 - w 1) * (b₁ 0 - a₁ 0) = 0 := by
    obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw1
    have hw0 : w 0 = (1 - t₁) * a₁ 0 + t₁ * b₁ 0 := by
      simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v 0) ht₁.symm
    have hw1_c : w 1 = (1 - t₁) * a₁ 1 + t₁ * b₁ 1 := by
      simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v 1) ht₁.symm
    dsimp only [u]
    split_ifs <;> rw [hw0, hw1_c] <;> ring
  have hne1 : b₁ 0 - a₁ 0 ≠ 0 ∨ b₁ 1 - a₁ 1 ≠ 0 := by
    by_contra hbot
    push Not at hbot
    apply hab1
    ext i
    fin_cases i
    · change a₁ 0 = b₁ 0; linarith [hbot.1]
    · change a₁ 1 = b₁ 1; linarith [hbot.2]
  have hdet_uw2 : (u 0 - w 0) * (b₂ 1 - a₂ 1) - (u 1 - w 1) * (b₂ 0 - a₂ 0) = 0 := by
    rcases hne1 with hnz | hnz
    · have hm : (b₁ 0 - a₁ 0) * ((u 0 - w 0) * (b₂ 1 - a₂ 1) - (u 1 - w 1) * (b₂ 0 - a₂ 0)) = 0 := by
        linear_combination (u 0 - w 0) * hd12 + (b₂ 0 - a₂ 0) * hdet_uw1
      exact (mul_eq_zero.mp hm).resolve_left hnz
    · have hm : (b₁ 1 - a₁ 1) * ((u 0 - w 0) * (b₂ 1 - a₂ 1) - (u 1 - w 1) * (b₂ 0 - a₂ 0)) = 0 := by
        linear_combination (u 1 - w 1) * hd12 + (b₂ 1 - a₂ 1) * hdet_uw1
      exact (mul_eq_zero.mp hm).resolve_left hnz
  have huL2 : u ∈ line[ℝ, a₂, b₂] := mem_line_det_zero hdet_uw2 hab2 hw2
  have e1 : line[ℝ, u, w] = line[ℝ, a₁, b₁] := affineSpan_pair_eq_of_mem_of_mem_of_ne huL1 hw1 huw
  have e2 : line[ℝ, u, w] = line[ℝ, a₂, b₂] := affineSpan_pair_eq_of_mem_of_mem_of_ne huL2 hw2 huw
  exact h12 (e1.symm.trans e2)

lemma pencil_bound_3 {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S) :
    3 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let A := B.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1F⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hq2F⟩ := Finset.mem_erase.mp hq2
    have hL1B : L1 ∈ B := (Finset.mem_filter.mp hL1).1
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hL2B : L2 ∈ B := (Finset.mem_filter.mp hL2).1
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have e1 := OMA.R_Erdos101_erdos_101_R30.line_through (hB L1 hL1B) hpL1 (Finset.mem_filter.mp hq1F).2 hqp.symm
    have e2 := OMA.R_Erdos101_erdos_101_R30.line_through (hB L2 hL2B) hpL2 (Finset.mem_filter.mp hq2F).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : A.biUnion fib ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqf⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hqf
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqF).1⟩
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have hL4 := OMA.R_Erdos101_erdos_101_R30.four_points (hB L (Finset.mem_filter.mp hL).1)
    have hpF : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL).2⟩
    have hdrop := Finset.card_erase_add_one hpF
    dsimp only [fib]
    omega
  have hle : 3 * A.card ≤ (S.erase p).card := by
    calc 3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ = ∑ L ∈ A, (fib L).card := Finset.sum_congr rfl fun L hL => (hcard3 L hL).symm
      _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
  have hp_drop := Finset.card_erase_add_one hp
  have hA_eq : A.card = (B.filter (fun L => p ∈ L)).card := rfl
  rw [← hA_eq]
  omega

end GhostCrossingSpectrum

open EuclideanGeometry Finset GhostCrossingSpectrum
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R30.H1 := by
  intro S B hB
  let hasOffInter : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Prop := fun lm =>
    ∃ z : ℝ², z ∉ S ∧ ∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = z
  let Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    (B ×ˢ B).filter (fun lm => lm.1 ≠ lm.2 ∧ hasOffInter lm)
  let g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ² := fun lm =>
    if h : hasOffInter lm then Classical.choose h else 0
  let Ghost : Finset ℝ² := Cross.image g
  have hg_spec : ∀ lm ∈ Cross, g lm ∉ S ∧ ∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm := by
    intro lm hlm
    have hoff : hasOffInter lm := (Finset.mem_filter.mp hlm).2.2
    dsimp only [g]
    rw [dif_pos hoff]
    exact Classical.choose_spec hoff
  have hCross_sub : Cross ⊆ B ×ˢ B := Finset.filter_subset _ _
  have hdisj_GS : Disjoint Ghost S := by
    refine Finset.disjoint_left.mpr fun z hzG hzS => ?_
    obtain ⟨lm, hlm, rfl⟩ := Finset.mem_image.mp hzG
    exact (hg_spec lm hlm).1 hzS
  have hCross_spec : ∀ lm ∈ Cross, lm.1 ≠ lm.2 ∧ g lm ∈ Ghost ∧
      ∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm := by
    intro lm hlm
    exact ⟨(Finset.mem_filter.mp hlm).2.1, Finset.mem_image_of_mem g hlm, (hg_spec lm hlm).2⟩
  have hline_bound : ∀ L₁ ∈ B, 12 * B.card + 64 ≤
      19 * S.card + 12 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card := by
    intro L₁ hL₁
    let B_par : Finset (AffineSubspace ℝ ℝ²) :=
      B.filter (fun L₂ => L₂ = L₁ ∨ ∀ w : ℝ², ¬ (w ∈ L₁ ∧ w ∈ L₂))
    let B_onS : Finset (AffineSubspace ℝ ℝ²) :=
      (S.filter (fun p => p ∈ L₁)).biUnion (fun p => B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂))
    let B_cross : Finset (AffineSubspace ℝ ℝ²) :=
      B.filter (fun L₂ => (L₁, L₂) ∈ Cross)
    have hcov : B ⊆ B_par ∪ B_onS ∪ B_cross := by
      intro L₂ hL₂
      by_cases heq : L₂ = L₁
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hL₂, Or.inl heq⟩))))
      · rcases distinct_lines_disjoint_or_unique_inter (hB L₁ hL₁) (hB L₂ hL₂) (Ne.symm heq) with
          hdisj | ⟨z, hz⟩
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨hL₂, Or.inr hdisj⟩))))
        · by_cases hzS : z ∈ S
          · have hz12 := (hz z).mpr rfl
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
              (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hz12.1⟩,
                Finset.mem_filter.mpr ⟨hL₂, heq, hz12.2⟩⟩))))
          · have hmemC : (L₁, L₂) ∈ Cross := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hL₁, hL₂⟩, Ne.symm heq, ⟨z, hzS, hz⟩⟩
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL₂, hmemC⟩))
    have hB_le : B.card ≤ B_par.card + B_onS.card + B_cross.card :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hpar_bound : 4 * B_par.card ≤ S.card := by
      let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
      have hdisjP : (B_par : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
        intro L hL M hM hLM
        refine Finset.disjoint_left.mpr fun p hpL hpM => ?_
        have hp_inL : p ∈ L := (Finset.mem_filter.mp hpL).2
        have hp_inM : p ∈ M := (Finset.mem_filter.mp hpM).2
        have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
        have hMB : M ∈ B := (Finset.mem_filter.mp hM).1
        have hLc := (Finset.mem_filter.mp hL).2
        have hMc := (Finset.mem_filter.mp hM).2
        rcases hLc with rfl | h01
        · rcases hMc with rfl | h02
          · exact hLM rfl
          · exact h02 p ⟨hp_inL, hp_inM⟩
        · rcases hMc with rfl | h02
          · exact h01 p ⟨hp_inM, hp_inL⟩
          · exact parallel_lines_pairwise_disjoint (hB L₁ hL₁) (hB L hLB) (hB M hMB)
              h01 h02 hLM p ⟨hp_inL, hp_inM⟩
      have hcard4 : ∀ L ∈ B_par, (fib L).card = 4 := fun L hL =>
        OMA.R_Erdos101_erdos_101_R30.four_points (hB L (Finset.mem_filter.mp hL).1)
      have hsubP : B_par.biUnion fib ⊆ S := by
        intro p hp
        obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hpL).1
      calc 4 * B_par.card = ∑ _L ∈ B_par, 4 := by simp [mul_comm]
        _ = ∑ L ∈ B_par, (fib L).card := Finset.sum_congr rfl fun L hL => (hcard4 L hL).symm
        _ = (B_par.biUnion fib).card := (Finset.card_biUnion hdisjP).symm
        _ ≤ S.card := Finset.card_le_card hsubP
    have hL₁_4 : (S.filter (fun p => p ∈ L₁)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R30.four_points (hB L₁ hL₁)
    have hS4 : 4 ≤ S.card := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun p => p ∈ L₁) S)
      omega
    have honS_bound : 3 * B_onS.card ≤ 4 * (S.card - 4) := by
      have h1 : B_onS.card ≤ ∑ p ∈ S.filter (fun p => p ∈ L₁),
          (B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂)).card := Finset.card_biUnion_le
      have hpt : ∀ p ∈ S.filter (fun p => p ∈ L₁),
          3 * (B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂)).card ≤ S.card - 4 := by
        intro p hp
        obtain ⟨hpS, hpL₁⟩ := Finset.mem_filter.mp hp
        have hpen := pencil_bound_3 hB hpS (p := p)
        have hdrop : (B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂)).card + 1 ≤
            (B.filter (fun L₂ => p ∈ L₂)).card := by
          have hsub : B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂) ⊆ (B.filter (fun L₂ => p ∈ L₂)).erase L₁ := by
            intro L₂ hL₂
            obtain ⟨hL₂B, hne, hpL₂⟩ := Finset.mem_filter.mp hL₂
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hL₂B, hpL₂⟩⟩
          have hmem : L₁ ∈ B.filter (fun L₂ => p ∈ L₂) := Finset.mem_filter.mpr ⟨hL₁, hpL₁⟩
          have heq := Finset.card_erase_add_one hmem
          have hle := Finset.card_le_card hsub
          omega
        omega
      calc 3 * B_onS.card
          ≤ 3 * ∑ p ∈ S.filter (fun p => p ∈ L₁),
              (B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂)).card := Nat.mul_le_mul_left 3 h1
        _ = ∑ p ∈ S.filter (fun p => p ∈ L₁),
              3 * (B.filter (fun L₂ => L₂ ≠ L₁ ∧ p ∈ L₂)).card := Finset.mul_sum ..
        _ ≤ ∑ _p ∈ S.filter (fun p => p ∈ L₁), (S.card - 4) := Finset.sum_le_sum hpt
        _ = 4 * (S.card - 4) := by rw [Finset.sum_const, hL₁_4, smul_eq_mul]
    dsimp only [B_cross] at hB_le
    omega
  have hGhost_deg : ∀ z ∈ Ghost, 2 ≤ (B.filter (fun L => z ∈ L)).card := by
    intro z hz
    obtain ⟨lm, hlm, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlmB, hne, _, hspec⟩ := Finset.mem_filter.mp hlm
    obtain ⟨h1B, h2B⟩ := Finset.mem_product.mp hlmB
    have hmem := ((hg_spec lm hlm).2 (g lm)).mpr rfl
    have hsub : ({lm.1, lm.2} : Finset (AffineSubspace ℝ ℝ²)) ⊆ B.filter (fun L => g lm ∈ L) := by
      intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1B, hmem.1⟩
      · exact Finset.mem_filter.mpr ⟨h2B, hmem.2⟩
    have hpair2 : ({lm.1, lm.2} : Finset (AffineSubspace ℝ ℝ²)).card = 2 := Finset.card_pair hne
    exact le_trans hpair2.ge (Finset.card_le_card hsub)
  have hGhost_sum : ∑ z ∈ Ghost,
      (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) = Cross.card := by
    let P : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
      fun z => (B.filter (fun L => z ∈ L)).offDiag
    have hCross_eq : Cross = Ghost.biUnion P := by
      ext ⟨L₁, L₂⟩
      constructor
      · intro hlm
        refine Finset.mem_biUnion.mpr ⟨g (L₁, L₂), Finset.mem_image_of_mem g hlm, ?_⟩
        obtain ⟨hlmB, hne, _⟩ := Finset.mem_filter.mp hlm
        obtain ⟨h1B, h2B⟩ := Finset.mem_product.mp hlmB
        have hmem := ((hg_spec (L₁, L₂) hlm).2 (g (L₁, L₂))).mpr rfl
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨h1B, hmem.1⟩,
          Finset.mem_filter.mpr ⟨h2B, hmem.2⟩, hne⟩
      · intro hmem
        obtain ⟨z, hzG, hlmP⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨h1F, h2F, hne⟩ := Finset.mem_offDiag.mp hlmP
        obtain ⟨h1B, hz1⟩ := Finset.mem_filter.mp h1F
        obtain ⟨h2B, hz2⟩ := Finset.mem_filter.mp h2F
        have hz_not_S : z ∉ S := Finset.disjoint_left.mp hdisj_GS hzG
        rcases distinct_lines_disjoint_or_unique_inter (hB L₁ h1B) (hB L₂ h2B) hne with
          hdisj | ⟨z', hz'⟩
        · exact absurd ⟨hz1, hz2⟩ (hdisj z)
        · have heqz : z = z' := (hz' z).mp ⟨hz1, hz2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, hne, z, hz_not_S, ?_⟩
          rw [heqz]
          exact hz'
    have hdisjG : (Ghost : Set ℝ²).PairwiseDisjoint P := by
      intro z₁ _ z₂ _ hzne
      refine Finset.disjoint_left.mpr fun ⟨L₁, L₂⟩ h1 h2 => ?_
      obtain ⟨h1F, h2F, hneL⟩ := Finset.mem_offDiag.mp h1
      obtain ⟨h3F, h4F, _⟩ := Finset.mem_offDiag.mp h2
      have e1 := OMA.R_Erdos101_erdos_101_R30.line_through (hB L₁ (Finset.mem_filter.mp h1F).1)
        (Finset.mem_filter.mp h1F).2 (Finset.mem_filter.mp h3F).2 hzne
      have e2 := OMA.R_Erdos101_erdos_101_R30.line_through (hB L₂ (Finset.mem_filter.mp h2F).1)
        (Finset.mem_filter.mp h2F).2 (Finset.mem_filter.mp h4F).2 hzne
      exact hneL (e1.symm.trans e2)
    rw [hCross_eq, Finset.card_biUnion hdisjG]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [P]
    rw [Finset.offDiag_card]
    cases h : (B.filter (fun L => z ∈ L)).card with
    | zero => simp
    | succ c =>
      have : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this.symm
  exact ⟨Cross, g, Ghost, hCross_sub, hdisj_GS, hCross_spec, hline_bound, hGhost_deg, hGhost_sum⟩
