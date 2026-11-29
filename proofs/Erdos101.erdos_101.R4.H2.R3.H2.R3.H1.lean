import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R3

/-!
# Three common vertical cuts in dense ordered 4-relations

Given `ε > 0`, pick `K = max 4 (⌈6 / ε⌉₊ + 1)` and `δ = ε / (2 * K ^ 4)`. For any finite set
`V` of size `m ≥ 1` and key map `x : α → ℝ`, partition `V` by cumulative rank
`bIdx r = (|{p ∈ V | x p < r}| * K) / m`. Even when `x` has ties, the ordered within-block pairs
`{(p, q) ∈ blk c ×ˢ blk c | x p < x q}` satisfy `K * |WithinPairs c| ≤ |blk c| * m`, so at most
`m ^ 2 / K` ordered pairs lie within the same block. By the three pairwise projection injectivity
hypotheses, at most `3 * m ^ 2 / K ≤ (ε / 2) * m ^ 2` quadruples in `Q` repeat a block at an
adjacent step. Averaging the surviving quadruples over strictly increasing block quadruples
`σ : Fin 4 → Fin K` and placing the midpoints between adjacent extreme key values gives `s < t < u`.
-/

open Finset
open scoped Classical BigOperators

lemma fin4_strict_of_chain {K : ℕ} (c0 c1 c2 c3 : Fin K)
    (h01 : c0 < c1) (h12 : c1 < c2) (h23 : c2 < c3) :
    ∀ i j : Fin 4, i < j →
      (match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3) <
      (match j with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact h01
    | exact h01.trans h12
    | exact (h01.trans h12).trans h23
    | exact h12
    | exact h12.trans h23
    | exact h23

lemma pigeonhole_fin4 {β : Type*} [DecidableEq β] {K : ℕ}
    (G : Finset (Fin 4 → Fin K)) (c : (Fin 4 → Fin K) → Finset β)
    (Q : Finset β) (hsub : Q ⊆ G.biUnion c) (hGne : G.Nonempty)
    (hGcard : G.card ≤ K ^ 4) (t : ℝ) (ht : 0 ≤ t)
    (hQ : ((K : ℝ) ^ 4) * t ≤ (Q.card : ℝ)) :
    ∃ σ ∈ G, t ≤ ((c σ).card : ℝ) := by
  by_contra hno
  push Not at hno
  have hsum_lt : (∑ σ ∈ G, ((c σ).card : ℝ)) < (G.card : ℝ) * t := by
    calc ∑ σ ∈ G, ((c σ).card : ℝ)
        < ∑ _σ ∈ G, t := Finset.sum_lt_sum_of_nonempty hGne fun σ hσ => hno σ hσ
      _ = (G.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_R : (G.card : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hGcard
  have hmul_le : (G.card : ℝ) * t ≤ (K : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_right hG_R ht
  have hQ_le : (Q.card : ℝ) ≤ ∑ σ ∈ G, ((c σ).card : ℝ) := by
    have hnat : Q.card ≤ ∑ σ ∈ G, (c σ).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3.H1 := by
  intro ε hε
  let K : ℕ := max 4 (Nat.ceil (6 / ε) + 1)
  have hK_ge4 : 4 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_eps : (6 : ℝ) ≤ (K : ℝ) * ε := by
    have h1 : 6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil (6 / ε)
    have h2 : (Nat.ceil (6 / ε) : ℝ) ≤ (K : ℝ) := by
      have : Nat.ceil (6 / ε) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    exact (div_le_iff₀ hε).mp (h1.trans h2)
  refine ⟨ε / (2 * (K : ℝ) ^ 4), by positivity, 1, ?_⟩
  intro α V x Q hV1 hDense hQ hInj12 hInj23 hInj34
  set m : ℕ := V.card
  have hm_pos : 0 < m := by omega
  let cum (r : ℝ) : ℕ := (V.filter (fun p => x p < r)).card
  have hcum_lt : ∀ p ∈ V, cum (x p) < m := by
    intro p hp
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : p ∈ V.filter (fun q => x q < x p) := heq.symm ▸ hp
    exact lt_irrefl (x p) (Finset.mem_filter.mp hmem).2
  have hcum_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → cum r₁ ≤ cum r₂ := by
    intro r₁ r₂ hr
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpV, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpV, lt_of_lt_of_le hpr hr⟩
  let bIdx (r : ℝ) : ℕ := cum r * K / m
  have hbIdx_lt : ∀ p ∈ V, bIdx (x p) < K := by
    intro p hp
    dsimp [bIdx]
    exact (Nat.div_lt_iff_lt_mul hm_pos).mpr
      (by rw [mul_comm K m]; exact Nat.mul_lt_mul_of_pos_right (hcum_lt p hp) hK_pos)
  have hbIdx_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → bIdx r₁ ≤ bIdx r₂ := by
    intro r₁ r₂ hr
    exact Nat.div_le_div_right (Nat.mul_le_mul_right K (hcum_mono r₁ r₂ hr))
  have hr_of_bIdx_lt : ∀ r₁ r₂ : ℝ, bIdx r₁ < bIdx r₂ → r₁ < r₂ := by
    intro r₁ r₂ hlt
    by_contra hle
    push Not at hle
    have := hbIdx_mono r₂ r₁ hle
    omega
  let blk (c : Fin K) : Finset α := V.filter (fun p => bIdx (x p) = c.1)
  have hblk_sub : ∀ c : Fin K, blk c ⊆ V := fun _ => Finset.filter_subset _ _
  have hblk_sum : ∑ c : Fin K, (blk c).card = m := by
    have hunion : Finset.univ.biUnion blk = V := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
      constructor
      · rintro ⟨_, hpV, _⟩; exact hpV
      · intro hpV; exact ⟨⟨bIdx (x p), hbIdx_lt p hpV⟩, hpV, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) blk := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne (Fin.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))
    rw [← Finset.card_biUnion hdisj, hunion]
  let WithinPairs (c : Fin K) : Finset (α × α) :=
    (blk c ×ˢ blk c).filter (fun pq => x pq.1 < x pq.2)
  have hWithin_bound : ∀ c : Fin K, K * (WithinPairs c).card ≤ (blk c).card * m := by
    intro c
    by_cases hne : (blk c).Nonempty
    · let Xvals : Finset ℝ := (blk c).image x
      have hXne : Xvals.Nonempty := hne.image x
      set vmin := Xvals.min' hXne
      set vmax := Xvals.max' hXne
      have hvmin_mem : vmin ∈ Xvals := Finset.min'_mem Xvals hXne
      have hvmax_mem : vmax ∈ Xvals := Finset.max'_mem Xvals hXne
      obtain ⟨pmin, hpmin_blk, hpmin_eq⟩ := Finset.mem_image.mp hvmin_mem
      obtain ⟨pmax, hpmax_blk, hpmax_eq⟩ := Finset.mem_image.mp hvmax_mem
      have hmin_div : bIdx vmin = c.1 := by
        rw [← hpmin_eq]
        exact (Finset.mem_filter.mp hpmin_blk).2
      have hmax_div : bIdx vmax = c.1 := by
        rw [← hpmax_eq]
        exact (Finset.mem_filter.mp hpmax_blk).2
      have hmin_le : c.1 * m ≤ cum vmin * K := by
        have := Nat.div_mul_le_self (cum vmin * K) m
        change bIdx vmin * m ≤ cum vmin * K at this
        rw [hmin_div] at this
        exact this
      have hmax_lt : cum vmax * K < (c.1 + 1) * m := by
        have hlt : bIdx vmax < c.1 + 1 := by omega
        exact (Nat.div_lt_iff_lt_mul hm_pos).mp hlt
      have hv_le : vmin ≤ vmax := Finset.min'_le Xvals vmax hvmax_mem
      have hcum_le : cum vmin ≤ cum vmax := hcum_mono vmin vmax hv_le
      let Small : Finset α := (blk c).filter (fun p => x p < vmax)
      have hWP_sub : WithinPairs c ⊆ Small ×ˢ blk c := by
        intro pq hpq
        obtain ⟨hpq_prod, hlt⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hp_blk, hq_blk⟩ := Finset.mem_product.mp hpq_prod
        have hqx : x pq.2 ∈ Xvals := Finset.mem_image.mpr ⟨pq.2, hq_blk, rfl⟩
        have hq_le : x pq.2 ≤ vmax := Finset.le_max' Xvals (x pq.2) hqx
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp_blk, lt_of_lt_of_le hlt hq_le⟩, hq_blk⟩
      have hSmall_le : Small.card ≤ cum vmax - cum vmin := by
        let Prefix : Finset α := V.filter (fun r => x r < vmin)
        have hdisjSP : Disjoint Small Prefix := by
          rw [Finset.disjoint_left]
          intro p hpS hpP
          have hp_blk : p ∈ blk c := (Finset.mem_filter.mp hpS).1
          have hpx_mem : x p ∈ Xvals := Finset.mem_image.mpr ⟨p, hp_blk, rfl⟩
          have hpx_ge : vmin ≤ x p := Finset.min'_le Xvals (x p) hpx_mem
          have hpx_lt : x p < vmin := (Finset.mem_filter.mp hpP).2
          exact (not_lt_of_ge hpx_ge) hpx_lt
        have hunion_sub : Small ∪ Prefix ⊆ V.filter (fun r => x r < vmax) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hpS | hpP
          · obtain ⟨hp_blk, hlt⟩ := Finset.mem_filter.mp hpS
            exact Finset.mem_filter.mpr ⟨hblk_sub c hp_blk, hlt⟩
          · obtain ⟨hpV, hlt⟩ := Finset.mem_filter.mp hpP
            exact Finset.mem_filter.mpr ⟨hpV, lt_of_lt_of_le hlt hv_le⟩
        have hsum_le : Small.card + Prefix.card ≤ cum vmax := by
          rw [← Finset.card_union_of_disjoint hdisjSP]
          exact Finset.card_le_card hunion_sub
        have hPre_eq : Prefix.card = cum vmin := rfl
        omega
      have hWP_card : (WithinPairs c).card ≤ (cum vmax - cum vmin) * (blk c).card := by
        calc (WithinPairs c).card
            ≤ (Small ×ˢ blk c).card := Finset.card_le_card hWP_sub
          _ = Small.card * (blk c).card := Finset.card_product Small (blk c)
          _ ≤ (cum vmax - cum vmin) * (blk c).card := Nat.mul_le_mul_right _ hSmall_le
      have hdiffK : (cum vmax - cum vmin) * K ≤ m := by
        rw [Nat.sub_mul]
        have : (c.1 + 1) * m = c.1 * m + m := by ring
        omega
      calc K * (WithinPairs c).card
          ≤ K * ((cum vmax - cum vmin) * (blk c).card) := Nat.mul_le_mul_left K hWP_card
        _ = (blk c).card * ((cum vmax - cum vmin) * K) := by ring
        _ ≤ (blk c).card * m := Nat.mul_le_mul_left (blk c).card hdiffK
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hWP0 : WithinPairs c = ∅ := by
        simp [WithinPairs, hne]
      rw [hWP0]
      simp
  let AllWithin : Finset (α × α) := Finset.univ.biUnion WithinPairs
  have hAll_bound : K * AllWithin.card ≤ m ^ 2 := by
    calc K * AllWithin.card
        ≤ K * ∑ c : Fin K, (WithinPairs c).card := Nat.mul_le_mul_left K Finset.card_biUnion_le
      _ = ∑ c : Fin K, K * (WithinPairs c).card := Finset.mul_sum Finset.univ _ K
      _ ≤ ∑ c : Fin K, (blk c).card * m := Finset.sum_le_sum fun c _ => hWithin_bound c
      _ = (∑ c : Fin K, (blk c).card) * m := by rw [← Finset.sum_mul]
      _ = m ^ 2 := by rw [hblk_sum, pow_two]
  let Q1 : Finset (α × α × α × α) := Q.filter (fun q => bIdx (x q.1) = bIdx (x q.2.1))
  let Q2 : Finset (α × α × α × α) := Q.filter (fun q => bIdx (x q.2.1) = bIdx (x q.2.2.1))
  let Q3 : Finset (α × α × α × α) := Q.filter (fun q => bIdx (x q.2.2.1) = bIdx (x q.2.2.2))
  let Q_bad : Finset (α × α × α × α) := Q1 ∪ Q2 ∪ Q3
  let Q_good : Finset (α × α × α × α) := Q.filter (fun q =>
    bIdx (x q.1) ≠ bIdx (x q.2.1) ∧
    bIdx (x q.2.1) ≠ bIdx (x q.2.2.1) ∧
    bIdx (x q.2.2.1) ≠ bIdx (x q.2.2.2))
  have hQ1_le : Q1.card ≤ AllWithin.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.1)) ?_ (hInj12.mono (Finset.filter_subset _ _))
    intro q hq
    obtain ⟨hqQ, hEq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hq1, hq2, _, _, hx12, _⟩ := hQ q hqQ
    let c : Fin K := ⟨bIdx (x q.1), hbIdx_lt q.1 hq1⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hq1, rfl⟩, Finset.mem_filter.mpr ⟨hq2, hEq.symm⟩⟩, hx12⟩⟩)
  have hQ2_le : Q2.card ≤ AllWithin.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.2.1, q.2.2.1)) ?_
      (hInj23.mono (Finset.filter_subset _ _))
    intro q hq
    obtain ⟨hqQ, hEq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨_, hq2, hq3, _, _, hx23, _⟩ := hQ q hqQ
    let c : Fin K := ⟨bIdx (x q.2.1), hbIdx_lt q.2.1 hq2⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hq2, rfl⟩, Finset.mem_filter.mpr ⟨hq3, hEq.symm⟩⟩, hx23⟩⟩)
  have hQ3_le : Q3.card ≤ AllWithin.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.2.2.1, q.2.2.2)) ?_
      (hInj34.mono (Finset.filter_subset _ _))
    intro q hq
    obtain ⟨hqQ, hEq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨_, _, hq3, hq4, _, _, hx34⟩ := hQ q hqQ
    let c : Fin K := ⟨bIdx (x q.2.2.1), hbIdx_lt q.2.2.1 hq3⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hq3, rfl⟩, Finset.mem_filter.mpr ⟨hq4, hEq.symm⟩⟩, hx34⟩⟩)
  have hQbad_le : Q_bad.card ≤ 3 * AllWithin.card := by
    dsimp only [Q_bad]
    have h1 : (Q1 ∪ Q2 ∪ Q3).card ≤ (Q1 ∪ Q2).card + Q3.card := Finset.card_union_le _ _
    have h2 : (Q1 ∪ Q2).card ≤ Q1.card + Q2.card := Finset.card_union_le _ _
    omega
  have hQgood_ge : (ε / 2) * (m : ℝ) ^ 2 ≤ (Q_good.card : ℝ) := by
    have hsub : Q ⊆ Q_bad ∪ Q_good := by
      intro q hq
      by_cases h1 : bIdx (x q.1) = bIdx (x q.2.1)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hq, h1⟩))))))
      · by_cases h2 : bIdx (x q.2.1) = bIdx (x q.2.2.1)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hq, h2⟩))))))
        · by_cases h3 : bIdx (x q.2.2.1) = bIdx (x q.2.2.2)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
              (Or.inr (Finset.mem_filter.mpr ⟨hq, h3⟩))))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, h1, h2, h3⟩))
    have hsplit : Q.card ≤ Q_bad.card + Q_good.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKbad : K * Q_bad.card ≤ 3 * m ^ 2 := by
      calc K * Q_bad.card ≤ K * (3 * AllWithin.card) := Nat.mul_le_mul_left K hQbad_le
        _ = 3 * (K * AllWithin.card) := by ring
        _ ≤ 3 * m ^ 2 := Nat.mul_le_mul_left 3 hAll_bound
    have hKbad_R : (K : ℝ) * (Q_bad.card : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by exact_mod_cast hKbad
    have hbad_R : (Q_bad.card : ℝ) ≤ (ε / 2) * (m : ℝ) ^ 2 := by
      have h2 : (K : ℝ) * (Q_bad.card : ℝ) ≤ ((K : ℝ) * (ε / 2)) * (m : ℝ) ^ 2 := by
        nlinarith [hK_eps, sq_nonneg (m : ℝ)]
      have h3 : (K : ℝ) * (Q_bad.card : ℝ) ≤ (K : ℝ) * ((ε / 2) * (m : ℝ) ^ 2) := by
        linarith [h2]
      exact (mul_le_mul_iff_right₀ hK_real_pos).mp h3
    have hsplit_R : (Q.card : ℝ) ≤ (Q_bad.card : ℝ) + (Q_good.card : ℝ) := by exact_mod_cast hsplit
    linarith
  let GoodTuples : Finset (Fin 4 → Fin K) :=
    Finset.univ.filter (fun σ => ∀ i j : Fin 4, i < j → σ i < σ j)
  let capQ (σ : Fin 4 → Fin K) : Finset (α × α × α × α) :=
    Q.filter (fun q =>
      bIdx (x q.1) = (σ 0).1 ∧ bIdx (x q.2.1) = (σ 1).1 ∧
      bIdx (x q.2.2.1) = (σ 2).1 ∧ bIdx (x q.2.2.2) = (σ 3).1)
  have hQgood_sub : Q_good ⊆ GoodTuples.biUnion capQ := by
    intro q hq
    obtain ⟨hqQ, hne12, hne23, hne34⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2, hq3, hq4, hx12, hx23, hx34⟩ := hQ q hqQ
    let c0 : Fin K := ⟨bIdx (x q.1), hbIdx_lt q.1 hq1⟩
    let c1 : Fin K := ⟨bIdx (x q.2.1), hbIdx_lt q.2.1 hq2⟩
    let c2 : Fin K := ⟨bIdx (x q.2.2.1), hbIdx_lt q.2.2.1 hq3⟩
    let c3 : Fin K := ⟨bIdx (x q.2.2.2), hbIdx_lt q.2.2.2 hq4⟩
    have hc01 : c0 < c1 := lt_of_le_of_ne (hbIdx_mono _ _ hx12.le) (Fin.ne_of_val_ne hne12)
    have hc12 : c1 < c2 := lt_of_le_of_ne (hbIdx_mono _ _ hx23.le) (Fin.ne_of_val_ne hne23)
    have hc23 : c2 < c3 := lt_of_le_of_ne (hbIdx_mono _ _ hx34.le) (Fin.ne_of_val_ne hne34)
    let σ : Fin 4 → Fin K := fun i => match i with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
    have hσ_mem : σ ∈ GoodTuples :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fin4_strict_of_chain c0 c1 c2 c3 hc01 hc12 hc23⟩
    exact Finset.mem_biUnion.mpr ⟨σ, hσ_mem,
      Finset.mem_filter.mpr ⟨hqQ, rfl, rfl, rfl, rfl⟩⟩
  have hGT_card : GoodTuples.card ≤ K ^ 4 := by
    calc GoodTuples.card
        ≤ (Finset.univ : Finset (Fin 4 → Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K ^ 4 := by simp
  have hGT_ne : GoodTuples.Nonempty := by
    refine ⟨fun i => ⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => hij⟩⟩
  have hex_σ : ∃ σ ∈ GoodTuples, (ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 ≤ ((capQ σ).card : ℝ) := by
    have ht : 0 ≤ (ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg hε.le (mul_nonneg zero_le_two (pow_nonneg hK_real_pos.le 4))) (sq_nonneg _)
    have hQ_bound : (K : ℝ) ^ 4 * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) ≤ (Q_good.card : ℝ) := by
      have hk4 : (K : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hK_real_pos.ne'
      have heq : (K : ℝ) ^ 4 * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) = (ε / 2) * (m : ℝ) ^ 2 := by
        field_simp [hk4]
      rw [heq]
      exact hQgood_ge
    exact pigeonhole_fin4 GoodTuples capQ Q_good hQgood_sub hGT_ne hGT_card _ ht hQ_bound
  obtain ⟨σ, hσG, hF_card⟩ := hex_σ
  have hσ_inc : ∀ i j : Fin 4, i < j → σ i < σ j := (Finset.mem_filter.mp hσG).2
  set F : Finset (α × α × α × α) := capQ σ
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hF_pos : (0 : ℝ) < (F.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos hε (mul_pos zero_lt_two (pow_pos hK_real_pos 4)))
      (pow_pos hm_real_pos 2)) hF_card
  have hF_ne : F.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hF_pos)
  let S0 : Finset ℝ := F.image (fun q => x q.1)
  let S1 : Finset ℝ := F.image (fun q => x q.2.1)
  let S2 : Finset ℝ := F.image (fun q => x q.2.2.1)
  let S3 : Finset ℝ := F.image (fun q => x q.2.2.2)
  have hS0_ne : S0.Nonempty := hF_ne.image (fun q => x q.1)
  have hS1_ne : S1.Nonempty := hF_ne.image (fun q => x q.2.1)
  have hS2_ne : S2.Nonempty := hF_ne.image (fun q => x q.2.2.1)
  have hS3_ne : S3.Nonempty := hF_ne.image (fun q => x q.2.2.2)
  set M0 : ℝ := S0.max' hS0_ne
  set m1 : ℝ := S1.min' hS1_ne
  set M1 : ℝ := S1.max' hS1_ne
  set m2 : ℝ := S2.min' hS2_ne
  set M2 : ℝ := S2.max' hS2_ne
  set m3 : ℝ := S3.min' hS3_ne
  have hM0_lt : M0 < m1 := by
    obtain ⟨q₀, hq₀, hM0⟩ := Finset.mem_image.mp (Finset.max'_mem S0 hS0_ne)
    obtain ⟨q₁, hq₁, hm1⟩ := Finset.mem_image.mp (Finset.min'_mem S1 hS1_ne)
    have hb0 : bIdx M0 = (σ 0).1 := by
      change bIdx (S0.max' hS0_ne) = (σ 0).1
      rw [← hM0]
      exact (Finset.mem_filter.mp hq₀).2.1
    have hb1 : bIdx m1 = (σ 1).1 := by
      change bIdx (S1.min' hS1_ne) = (σ 1).1
      rw [← hm1]
      exact (Finset.mem_filter.mp hq₁).2.2.1
    exact hr_of_bIdx_lt M0 m1 (by rw [hb0, hb1]; exact hσ_inc 0 1 (by decide))
  have hM1_lt : M1 < m2 := by
    obtain ⟨q₀, hq₀, hM1⟩ := Finset.mem_image.mp (Finset.max'_mem S1 hS1_ne)
    obtain ⟨q₁, hq₁, hm2⟩ := Finset.mem_image.mp (Finset.min'_mem S2 hS2_ne)
    have hb1 : bIdx M1 = (σ 1).1 := by
      change bIdx (S1.max' hS1_ne) = (σ 1).1
      rw [← hM1]
      exact (Finset.mem_filter.mp hq₀).2.2.1
    have hb2 : bIdx m2 = (σ 2).1 := by
      change bIdx (S2.min' hS2_ne) = (σ 2).1
      rw [← hm2]
      exact (Finset.mem_filter.mp hq₁).2.2.2.1
    exact hr_of_bIdx_lt M1 m2 (by rw [hb1, hb2]; exact hσ_inc 1 2 (by decide))
  have hM2_lt : M2 < m3 := by
    obtain ⟨q₀, hq₀, hM2⟩ := Finset.mem_image.mp (Finset.max'_mem S2 hS2_ne)
    obtain ⟨q₁, hq₁, hm3⟩ := Finset.mem_image.mp (Finset.min'_mem S3 hS3_ne)
    have hb2 : bIdx M2 = (σ 2).1 := by
      change bIdx (S2.max' hS2_ne) = (σ 2).1
      rw [← hM2]
      exact (Finset.mem_filter.mp hq₀).2.2.2.1
    have hb3 : bIdx m3 = (σ 3).1 := by
      change bIdx (S3.min' hS3_ne) = (σ 3).1
      rw [← hm3]
      exact (Finset.mem_filter.mp hq₁).2.2.2.2
    exact hr_of_bIdx_lt M2 m3 (by rw [hb2, hb3]; exact hσ_inc 2 3 (by decide))
  refine ⟨(M0 + m1) / 2, (M1 + m2) / 2, (M2 + m3) / 2, F, Finset.filter_subset _ _, hF_card, ?_⟩
  intro q hq
  have hx0_le : x q.1 ≤ M0 := Finset.le_max' S0 (x q.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hx1_ge : m1 ≤ x q.2.1 := Finset.min'_le S1 (x q.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hx1_le : x q.2.1 ≤ M1 := Finset.le_max' S1 (x q.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hx2_ge : m2 ≤ x q.2.2.1 := Finset.min'_le S2 (x q.2.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hx2_le : x q.2.2.1 ≤ M2 := Finset.le_max' S2 (x q.2.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hx3_ge : m3 ≤ x q.2.2.2 := Finset.min'_le S3 (x q.2.2.2) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
