import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R2 (four_finite four_card)
open scoped Classical

lemma cap_secant_card (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨W, hW, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (W : Set ℝ²) (Finset.coe_subset.mpr (hW.trans (Finset.filter_subset ..)))
    W.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hW hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply a b t)⟩

lemma lines_through_point_le_card (T : Finset ℝ²) (b : ℝ²) :
    ((four_finite T).toFinset.filter (fun L => b ∈ L)).card ≤ T.card := by
  set F := (four_finite T).toFinset.filter (fun L => b ∈ L)
  have hne : ∀ L ∈ F, ((T.filter (fun p => p ∈ L)).erase b).Nonempty := by
    intro L hLF
    have hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      (four_finite T).mem_toFinset.mp (Finset.mem_filter.mp hLF).1
    have h4 : (T.filter (fun p => p ∈ L)).card = 4 := four_card hL
    have hge : 0 < ((T.filter (fun p => p ∈ L)).erase b).card := by
      have := Finset.pred_card_le_card_erase (s := T.filter (fun p => p ∈ L)) (a := b)
      omega
    exact Finset.card_pos.mp hge
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ((T.filter (fun p => p ∈ L)).erase b).Nonempty then h.choose else b
  have hmaps : Set.MapsTo f (F : Set (AffineSubspace ℝ ℝ²)) (T : Set ℝ²) := by
    intro L hLF
    have hneL := hne L hLF
    have hmem : f L ∈ (T.filter (fun p => p ∈ L)).erase b := by
      dsimp [f]
      rw [dif_pos hneL]
      exact hneL.choose_spec
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).1
  have hinj : Set.InjOn f (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have hne1 := hne L₁ hL₁
    have hne2 := hne L₂ hL₂
    have hm1 : f L₁ ∈ (T.filter (fun p => p ∈ L₁)).erase b := by
      dsimp [f]; rw [dif_pos hne1]; exact hne1.choose_spec
    have hm2 : f L₂ ∈ (T.filter (fun p => p ∈ L₂)).erase b := by
      dsimp [f]; rw [dif_pos hne2]; exact hne2.choose_spec
    have hxb : f L₁ ≠ b := Finset.ne_of_mem_erase hm1
    have hxL1 : f L₁ ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm1)).2
    have hxL2 : f L₁ ∈ L₂ := by
      rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm2)).2
    have hbL1 : b ∈ L₁ := (Finset.mem_filter.mp hL₁).2
    have hbL2 : b ∈ L₂ := (Finset.mem_filter.mp hL₂).2
    have h1 : L₁ ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      (four_finite T).mem_toFinset.mp (Finset.mem_filter.mp hL₁).1
    have h2 : L₂ ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      (four_finite T).mem_toFinset.mp (Finset.mem_filter.mp hL₂).1
    obtain ⟨⟨p₁, _, q₁, _, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨p₂, _, q₂, _, _, rfl⟩, _⟩ := h2
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL1 hbL1 hxb
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL2 hbL2 hxb
    exact e1.symm.trans e2
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

lemma four_line_mem_of_disjoint {T B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hdisj : ∀ b ∈ B, b ∉ L) :
    L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard4⟩ := hL
  have hpL : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ line[ℝ, p, q] := right_mem_affineSpan_pair ℝ p q
  have hpU : p ∈ ((T \ B : Finset ℝ²) : Set ℝ²) :=
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hp, fun h => hdisj p h hpL⟩)
  have hqU : q ∈ ((T \ B : Finset ℝ²) : Set ℝ²) :=
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hq, fun h => hdisj q h hqL⟩)
  refine ⟨⟨p, hpU, q, hqU, hpq, rfl⟩, ?_⟩
  have hinter : ((line[ℝ, p, q] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²) =
      ((line[ℝ, p, q] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxL, hxT, _⟩; exact ⟨hxL, hxT⟩
    · rintro ⟨hxL, hxT⟩; exact ⟨hxL, hxT, fun hxB => hdisj x hxB hxL⟩
  rw [hinter]
  exact hcard4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1 := by
  intro s C hs
  refine ⟨max (4 * C + 1) (16 * s ^ 2 * C + 1), fun T B hNT hcap hBT hBcard hgen hdense => ?_⟩
  dsimp only
  set U := T \ B
  have hNT1 : 4 * C + 1 ≤ T.card := (le_max_left _ _).trans hNT
  have hNT2 : 16 * s ^ 2 * C + 1 ≤ T.card := (le_max_right _ _).trans hNT
  have hUsum : U.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  have h2B : 2 * B.card ≤ T.card := by
    by_contra! hlt
    have hlt1 : T.card + 1 ≤ 2 * B.card := hlt
    nlinarith
  have h4sB : 4 * s * B.card ≤ T.card := by
    by_contra! hlt
    have hlt1 : T.card + 1 ≤ 4 * s * B.card := hlt
    nlinarith
  refine ⟨by omega, ?_, ?_, ?_⟩
  · set LT := (four_finite T).toFinset
    set LU := (four_finite U).toFinset
    have hdiff_sub : LT \ LU ⊆ B.biUnion (fun b => LT.filter (fun L => b ∈ L)) := by
      intro L hL
      rw [Finset.mem_sdiff] at hL
      by_contra hnot
      have hdisj : ∀ b ∈ B, b ∉ L := fun b hbB hbL =>
        hnot (Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hL.1, hbL⟩⟩)
      exact hL.2 ((four_finite U).mem_toFinset.mpr
        (four_line_mem_of_disjoint ((four_finite T).mem_toFinset.mp hL.1) hdisj))
    have hdiff_card : (LT \ LU).card ≤ B.card * T.card := by
      calc (LT \ LU).card
        _ ≤ (B.biUnion (fun b => LT.filter (fun L => b ∈ L))).card := Finset.card_le_card hdiff_sub
        _ ≤ ∑ b ∈ B, (LT.filter (fun L => b ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b _ => lines_through_point_le_card T b
        _ = B.card * T.card := by simp
    have hLT_le : LT.card ≤ LU.card + (LT \ LU).card := by
      have hsub : LT ⊆ LU ∪ (LT \ LU) := fun L hL => by
        by_cases h : L ∈ LU
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    rw [Set.ncard_eq_toFinset_card _ (four_finite T)] at hdense
    rw [Set.ncard_eq_toFinset_card _ (four_finite U)]
    change T.card ^ 2 ≤ s * LT.card at hdense
    change 3 * T.card ^ 2 ≤ 4 * s * LU.card
    nlinarith
  · intro a haB b hbB hab
    have h4 := cap_secant_card T hcap a b
    set F := U.filter (fun p => p ∈ line[ℝ, a, b])
    have haF : a ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 haB
    have hbF : b ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hbB
    have hsub : insert a (insert b F) ⊆ T.filter (fun p => p ∈ line[ℝ, a, b]) := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with hxa | hxb | hxF
      · rw [hxa]; exact Finset.mem_filter.mpr ⟨hBT haB, left_mem_affineSpan_pair ℝ a b⟩
      · rw [hxb]; exact Finset.mem_filter.mpr ⟨hBT hbB, right_mem_affineSpan_pair ℝ a b⟩
      · have hx := Finset.mem_filter.mp hxF
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx.1).1, hx.2⟩
    have hle := Finset.card_le_card hsub
    have hbF' : a ∉ insert b F := by simp [hab, haF]
    rw [Finset.card_insert_of_notMem hbF', Finset.card_insert_of_notMem hbF] at hle
    omega
  · intro p hpU
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hpU
    rcases hgen p hpT with hpB' | ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hcd, hLne, hp1, hp2⟩
    · exact absurd hpB' hpB
    · have hnot_both : ∀ x ∈ B, x ∈ line[ℝ, a, b] → x ∈ line[ℝ, c, d] → False := by
        intro x hxB hx1 hx2
        have hxp : x ≠ p := fun h => hpB (h ▸ hxB)
        have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hx1 hp1 hxp
        have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hx2 hp2 hxp
        exact hLne (e1.symm.trans e2)
      have hac : a ≠ c := fun h =>
        hnot_both a haB (left_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c d)
      have had : a ≠ d := fun h =>
        hnot_both a haB (left_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c d)
      have hbc : b ≠ c := fun h =>
        hnot_both b hbB (right_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c d)
      have hbd : b ≠ d := fun h =>
        hnot_both b hbB (right_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c d)
      exact ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hac, had, hbc, hbd, hcd, hLne, hp1, hp2⟩
