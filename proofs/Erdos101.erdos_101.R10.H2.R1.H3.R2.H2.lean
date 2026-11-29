import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2

/-!
# Ordered four-block transversal extraction for planar four-point lines

Given `ε > 0`, pick `K = max 4 (⌈1 / ε⌉₊ + 1)` and `δ = ε / (2 * K ^ 4)`. For any finite set
`S ⊆ ℝ × ℝ` of size `m ≥ 1` with distinct first coordinates, rank points by
`rank p = (S.filter (fun q => q.1 < p.1)).card ∈ {0, ..., m - 1}` and partition `S` into `K`
ordered blocks `blk c = {p ∈ S | rank p * K / m = c}`. Each block satisfies
`((blk c).card - 1) * K ≤ m`, so the total number of within-block unordered pairs is at most
`m ^ 2 / (2 * K) ≤ (ε / 2) * m ^ 2`. Because distinct points in `S` have distinct first
coordinates, at most one affine line passes through any pair, so at least `(ε / 2) * m ^ 2`
lines in `L` meet four distinct blocks. Averaging over strictly increasing quadruples in
`Fin 4 → Fin K` (at most `K ^ 4` of them) yields four ordered blocks capturing at least
`δ * m ^ 2` lines.
-/

namespace BlockTransversalExtract

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

lemma affine_line_unique {p q l₁ l₂ : ℝ × ℝ} (hx : p.1 ≠ q.1)
    (h1p : p.2 = l₁.1 * p.1 + l₁.2) (h1q : q.2 = l₁.1 * q.1 + l₁.2)
    (h2p : p.2 = l₂.1 * p.1 + l₂.2) (h2q : q.2 = l₂.1 * q.1 + l₂.2) :
    l₁ = l₂ := by
  have hsub : (l₁.1 - l₂.1) * (p.1 - q.1) = 0 := by linarith
  have hdx : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  have h1 : l₁.1 = l₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdx)
  have h2 : l₁.2 = l₂.2 := by rw [h1] at h1p; linarith
  exact Prod.ext h1 h2

end BlockTransversalExtract

open BlockTransversalExtract in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H2 := by
  intro ε hε
  let K : ℕ := max 4 (Nat.ceil (1 / ε) + 1)
  have hK_ge4 : 4 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_eps : (1 : ℝ) ≤ (K : ℝ) * ε := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ (K : ℝ) := by
      have : Nat.ceil (1 / ε) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    have h3 : 1 / ε ≤ (K : ℝ) := h1.trans h2
    exact (div_le_iff₀ hε).mp h3
  refine ⟨ε / (2 * (K : ℝ) ^ 4), by positivity, 1, ?_⟩
  intro S L hS_ge1 hInj hL4 hDense
  set m : ℕ := S.card
  have hm_pos : 0 < m := by omega
  let rank (p : ℝ × ℝ) : ℕ := (S.filter (fun q => q.1 < p.1)).card
  have hrank_lt : ∀ p ∈ S, rank p < m := by
    intro p hp
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : p ∈ S.filter (fun q => q.1 < p.1) := heq.symm ▸ hp
    exact lt_irrefl p.1 (Finset.mem_filter.mp hmem).2
  have hrank_mono : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → rank p < rank q := by
    intro p hp q hq hpq
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      obtain ⟨hrS, hrp⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrS, hrp.trans hpq⟩
    · intro heq
      have hmem : p ∈ S.filter (fun r => r.1 < p.1) :=
        heq ▸ Finset.mem_filter.mpr ⟨hp, hpq⟩
      exact lt_irrefl p.1 (Finset.mem_filter.mp hmem).2
  have hrank_inj : Set.InjOn rank (S : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    have hpS : p ∈ S := Finset.mem_coe.mp hp
    have hqS : q ∈ S := Finset.mem_coe.mp hq
    rcases lt_trichotomy p.1 q.1 with hlt | hEq | hgt
    · exact absurd heq (ne_of_lt (hrank_mono p hpS q hqS hlt))
    · exact hInj hp hq hEq
    · exact absurd heq.symm (ne_of_lt (hrank_mono q hqS p hpS hgt))
  have hfst_of_rank_lt : ∀ p ∈ S, ∀ q ∈ S, rank p < rank q → p.1 < q.1 := by
    intro p hp q hq hr
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | hEq
    · have := hrank_mono q hq p hp hlt; omega
    · have hpq : p = q := hInj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hEq.symm
      subst hpq; omega
  let bIdx (p : ℝ × ℝ) : ℕ := rank p * K / m
  have hbIdx_lt : ∀ p ∈ S, bIdx p < K := by
    intro p hp
    dsimp [bIdx]
    exact (Nat.div_lt_iff_lt_mul hm_pos).mpr
      (by rw [mul_comm K m]; exact Nat.mul_lt_mul_of_pos_right (hrank_lt p hp) hK_pos)
  let blk (c : Fin K) : Finset (ℝ × ℝ) := S.filter (fun p => bIdx p = c.1)
  have hblk_sub : ∀ c : Fin K, blk c ⊆ S := fun _ => Finset.filter_subset _ _
  have hblk_ord : ∀ c₁ c₂ : Fin K, c₁ < c₂ → ∀ p ∈ blk c₁, ∀ q ∈ blk c₂, p.1 < q.1 := by
    intro c₁ c₂ hlt p hp q hq
    obtain ⟨hpS, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqb⟩ := Finset.mem_filter.mp hq
    have hr : rank p < rank q := by
      by_contra hle
      push Not at hle
      have hdiv : rank q * K / m ≤ rank p * K / m :=
        Nat.div_le_div_right (Nat.mul_le_mul_right K hle)
      dsimp only [bIdx] at hpb hqb
      rw [hpb, hqb] at hdiv
      have hc : c₁.1 < c₂.1 := hlt
      omega
    exact hfst_of_rank_lt p hpS q hqS hr
  have hblk_sum : ∑ c : Fin K, (blk c).card = m := by
    have hunion : Finset.univ.biUnion blk = S := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
      constructor
      · rintro ⟨_, hpS, _⟩; exact hpS
      · intro hpS; exact ⟨⟨bIdx p, hbIdx_lt p hpS⟩, hpS, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) blk := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (Fin.ext (h1.symm.trans h2))
    rw [← Finset.card_biUnion hdisj, hunion]
  have hblk_size : ∀ c : Fin K, ((blk c).card - 1) * K ≤ m := by
    intro c
    by_cases hle1 : (blk c).card ≤ 1
    · have : (blk c).card - 1 = 0 := by omega
      rw [this, zero_mul]; exact Nat.zero_le m
    · let R : Finset ℕ := (blk c).image rank
      have hR_card : R.card = (blk c).card :=
        Finset.card_image_of_injOn (hrank_inj.mono (by exact_mod_cast hblk_sub c))
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      set rmin := R.min' hR_ne
      set rmax := R.max' hR_ne
      have hrmin_mem : rmin ∈ R := Finset.min'_mem R hR_ne
      have hrmax_mem : rmax ∈ R := Finset.max'_mem R hR_ne
      obtain ⟨pmin, hpmin_blk, hrmin_eq⟩ := Finset.mem_image.mp hrmin_mem
      obtain ⟨pmax, hpmax_blk, hrmax_eq⟩ := Finset.mem_image.mp hrmax_mem
      have hmin_div : rmin * K / m = c.1 := by rw [← hrmin_eq]; exact (Finset.mem_filter.mp hpmin_blk).2
      have hmax_div : rmax * K / m = c.1 := by rw [← hrmax_eq]; exact (Finset.mem_filter.mp hpmax_blk).2
      have hmin_le : c.1 * m ≤ rmin * K := by
        have := Nat.div_mul_le_self (rmin * K) m
        rw [hmin_div] at this
        exact this
      have hmax_lt : rmax * K < (c.1 + 1) * m := by
        have hlt : rmax * K / m < c.1 + 1 := by omega
        exact (Nat.div_lt_iff_lt_mul hm_pos).mp hlt
      have hR_sub : R ⊆ Finset.Icc rmin rmax := fun r hr =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le R r hr, Finset.le_max' R r hr⟩
      have hR_le : R.card ≤ rmax + 1 - rmin := by
        have := Finset.card_le_card hR_sub
        rw [Nat.card_Icc] at this
        exact this
      have hle_diff : (blk c).card - 1 ≤ rmax - rmin := by omega
      have hmul_le : (rmax - rmin) * K ≤ m := by
        have hrle : rmin ≤ rmax := Finset.min'_le R rmax hrmax_mem
        have hsub : (rmax - rmin) * K = rmax * K - rmin * K := Nat.sub_mul rmax rmin K
        rw [hsub]
        have : (c.1 + 1) * m = c.1 * m + m := by ring
        omega
      exact (Nat.mul_le_mul_right K hle_diff).trans hmul_le
  -- Bound total within-block pairs
  let PairSet : Finset (Finset (ℝ × ℝ)) :=
    (S.powersetCard 2).filter (fun e => ∃ c : Fin K, e ⊆ blk c)
  have hPair_bound : 2 * K * PairSet.card ≤ m ^ 2 := by
    have hsub : PairSet ⊆ Finset.univ.biUnion (fun c : Fin K => (blk c).powersetCard 2) := by
      intro e he
      obtain ⟨he2, c, hcb⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
        Finset.mem_powersetCard.mpr ⟨hcb, (Finset.mem_powersetCard.mp he2).2⟩⟩
    have hcard_le : PairSet.card ≤ ∑ c : Fin K, (blk c).card.choose 2 := by
      calc PairSet.card
          ≤ (Finset.univ.biUnion (fun c : Fin K => (blk c).powersetCard 2)).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ c : Fin K, ((blk c).powersetCard 2).card := Finset.card_biUnion_le
        _ = ∑ c : Fin K, (blk c).card.choose 2 := by
              refine Finset.sum_congr rfl fun c _ => Finset.card_powersetCard 2 (blk c)
    calc 2 * K * PairSet.card
        ≤ 2 * K * ∑ c : Fin K, (blk c).card.choose 2 := Nat.mul_le_mul_left _ hcard_le
      _ = ∑ c : Fin K, K * (2 * (blk c).card.choose 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin K, (blk c).card * (((blk c).card - 1) * K) := by
            refine Finset.sum_congr rfl fun c _ => by rw [two_mul_choose_two]; ring
      _ ≤ ∑ c : Fin K, (blk c).card * m :=
            Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hblk_size c)
      _ = (∑ c : Fin K, (blk c).card) * m := by rw [← Finset.sum_mul]
      _ = m ^ 2 := by rw [hblk_sum, pow_two]
  -- Split L into bad (repeating a block) and good (4 distinct blocks)
  let onL (l : ℝ × ℝ) : Finset (ℝ × ℝ) := S.filter (fun p => p.2 = l.1 * p.1 + l.2)
  let L_bad : Finset (ℝ × ℝ) := L.filter (fun l => ∃ c : Fin K, 2 ≤ (onL l ∩ blk c).card)
  let L_good : Finset (ℝ × ℝ) := L.filter (fun l => ¬ ∃ c : Fin K, 2 ≤ (onL l ∩ blk c).card)
  have hL_split : L_bad.card + L_good.card = L.card := by
    simp only [L_bad, L_good, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ l ∈ L, ((if ∃ c : Fin K, 2 ≤ (onL l ∩ blk c).card then 1 else 0) +
            if ¬ ∃ c : Fin K, 2 ≤ (onL l ∩ blk c).card then 1 else 0)
        = ∑ _l ∈ L, 1 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
      _ = L.card := by simp
  have hLbad_le : L_bad.card ≤ PairSet.card := by
    let witness (l : ℝ × ℝ) : Finset (ℝ × ℝ) :=
      if h : ∃ e ∈ PairSet, e ⊆ onL l then Classical.choose h else ∅
    have hex_pair : ∀ l ∈ L_bad, ∃ e ∈ PairSet, e ⊆ onL l := by
      intro l hl
      obtain ⟨_, c, hc2⟩ := Finset.mem_filter.mp hl
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (onL l ∩ blk c).card)
      obtain ⟨hpL, hpB⟩ := Finset.mem_inter.mp hp
      obtain ⟨hqL, hqB⟩ := Finset.mem_inter.mp hq
      have hsubB : ({p, q} : Finset (ℝ × ℝ)) ⊆ blk c :=
        Finset.insert_subset hpB (Finset.singleton_subset_iff.mpr hqB)
      have hsubS : ({p, q} : Finset (ℝ × ℝ)) ⊆ S := hsubB.trans (hblk_sub c)
      refine ⟨{p, q}, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsubS, Finset.card_pair hpq⟩, c, hsubB⟩,
        Finset.insert_subset hpL (Finset.singleton_subset_iff.mpr hqL)⟩
    refine Finset.card_le_card_of_injOn witness ?_ ?_
    · intro l hl
      have hex := hex_pair l (Finset.mem_coe.mp hl)
      dsimp only [witness]
      rw [dif_pos hex]
      exact Finset.mem_coe.mpr (Classical.choose_spec hex).1
    · intro l₁ hl₁ l₂ hl₂ hEq
      have hex₁ := hex_pair l₁ (Finset.mem_coe.mp hl₁)
      have hex₂ := hex_pair l₂ (Finset.mem_coe.mp hl₂)
      dsimp only [witness] at hEq
      rw [dif_pos hex₁, dif_pos hex₂] at hEq
      set e := Classical.choose hex₁
      have heP : e ∈ PairSet := (Classical.choose_spec hex₁).1
      have he1 : e ⊆ onL l₁ := (Classical.choose_spec hex₁).2
      have he2 : e ⊆ onL l₂ := hEq ▸ (Classical.choose_spec hex₂).2
      have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heP).1).2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
      obtain ⟨hpS, h1p⟩ := Finset.mem_filter.mp (he1 hp)
      obtain ⟨hqS, h1q⟩ := Finset.mem_filter.mp (he1 hq)
      have h2p := (Finset.mem_filter.mp (he2 hp)).2
      have h2q := (Finset.mem_filter.mp (he2 hq)).2
      have hpx : p.1 ≠ q.1 := fun h => hpq (hInj (Finset.mem_coe.mpr hpS) (Finset.mem_coe.mpr hqS) h)
      exact affine_line_unique hpx h1p h1q h2p h2q
  have hLgood_ge : (ε / 2) * (m : ℝ) ^ 2 ≤ (L_good.card : ℝ) := by
    have h1 : (2 : ℝ) * (K : ℝ) * (L_bad.card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : 2 * K * L_bad.card ≤ m ^ 2 := (Nat.mul_le_mul_left _ hLbad_le).trans hPair_bound
      exact_mod_cast this
    have hbad_real : (L_bad.card : ℝ) ≤ (ε / 2) * (m : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) * (K : ℝ) * (L_bad.card : ℝ) ≤ ((K : ℝ) * ε) * (m : ℝ) ^ 2 := by
        nlinarith [hK_eps, sq_nonneg (m : ℝ)]
      nlinarith [hK_real_pos]
    have hsplitR : (L_bad.card : ℝ) + (L_good.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hL_split
    linarith
  -- Pigeonhole over strictly increasing 4-tuples of block indices
  let GoodTuples : Finset (Fin 4 → Fin K) :=
    Finset.univ.filter (fun σ => ∀ i j : Fin 4, i < j → σ i < σ j)
  let capL (σ : Fin 4 → Fin K) : Finset (ℝ × ℝ) :=
    L.filter (fun l => ∀ i : Fin 4, ∃ p ∈ blk (σ i), p.2 = l.1 * p.1 + l.2)
  have hLgood_sub : L_good ⊆ GoodTuples.biUnion capL := by
    intro l hl
    obtain ⟨hlL, hlno⟩ := Finset.mem_filter.mp hl
    push Not at hlno
    let fC : ℝ × ℝ → Fin K := fun p => if h : p ∈ S then ⟨bIdx p, hbIdx_lt p h⟩ else ⟨0, hK_pos⟩
    let C : Finset (Fin K) := (onL l).image fC
    have hC_card : C.card = 4 := by
      have hinjC : Set.InjOn fC (onL l : Set (ℝ × ℝ)) := by
        intro p hp q hq hEq
        have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
        dsimp only [fC] at hEq
        simp only [dif_pos hpS, dif_pos hqS] at hEq
        let c : Fin K := ⟨bIdx p, hbIdx_lt p hpS⟩
        have hpc : p ∈ onL l ∩ blk c :=
          Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hp, Finset.mem_filter.mpr ⟨hpS, rfl⟩⟩
        have hqc : q ∈ onL l ∩ blk c :=
          Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hq, Finset.mem_filter.mpr ⟨hqS, (congrArg Fin.val hEq).symm⟩⟩
        by_contra hne
        have h2 : 2 ≤ (onL l ∩ blk c).card := Finset.one_lt_card.mpr ⟨p, hpc, q, hqc, hne⟩
        have hlt := hlno c
        omega
      rw [Finset.card_image_of_injOn hinjC]
      exact hL4 l hlL
    let eC : Fin 4 ≃o ↥C := C.orderIsoOfFin hC_card
    let σ : Fin 4 → Fin K := fun i => (eC i).1
    have hσ_mem : σ ∈ GoodTuples := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun i j hij => ?_⟩
      exact eC.strictMono hij
    refine Finset.mem_biUnion.mpr ⟨σ, hσ_mem, Finset.mem_filter.mpr ⟨hlL, ?_⟩⟩
    intro i
    have hmemC : σ i ∈ C := (eC i).2
    obtain ⟨p, hpL, hpEq⟩ := Finset.mem_image.mp hmemC
    obtain ⟨hpS, hpline⟩ := Finset.mem_filter.mp hpL
    dsimp only [fC] at hpEq
    simp only [dif_pos hpS] at hpEq
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, congrArg Fin.val hpEq⟩, hpline⟩
  have hGT_card : GoodTuples.card ≤ K ^ 4 := by
    calc GoodTuples.card
        ≤ (Finset.univ : Finset (Fin 4 → Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K ^ 4 := by simp
  have hGT_ne : GoodTuples.Nonempty := by
    refine ⟨fun i => ⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => hij⟩⟩
  have hex_σ : ∃ σ ∈ GoodTuples, (ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 ≤ ((capL σ).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_lt : (∑ σ ∈ GoodTuples, ((capL σ).card : ℝ)) <
        (GoodTuples.card : ℝ) * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) := by
      calc ∑ σ ∈ GoodTuples, ((capL σ).card : ℝ)
          < ∑ _σ ∈ GoodTuples, (ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty hGT_ne fun σ hσ => hno σ hσ
        _ = (GoodTuples.card : ℝ) * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hGT_R : (GoodTuples.card : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hGT_card
    have hmul_le : (GoodTuples.card : ℝ) * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) ≤
        (ε / 2) * (m : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) ≤ (ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 := by positivity
      calc (GoodTuples.card : ℝ) * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2)
          ≤ (K : ℝ) ^ 4 * ((ε / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hGT_R hpos
        _ = (ε / 2) * (m : ℝ) ^ 2 := by field_simp [hK_real_pos.ne']
    have hLg_le : (L_good.card : ℝ) ≤ ∑ σ ∈ GoodTuples, ((capL σ).card : ℝ) := by
      have hnat : L_good.card ≤ ∑ σ ∈ GoodTuples, (capL σ).card :=
        (Finset.card_le_card hLgood_sub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    linarith
  obtain ⟨σ, hσG, hσ_card⟩ := hex_σ
  have hσ_inc : ∀ i j : Fin 4, i < j → σ i < σ j := (Finset.mem_filter.mp hσG).2
  refine ⟨fun i => blk (σ i), capL σ, fun i => hblk_sub (σ i),
    fun i j hij p hp q hq => hblk_ord (σ i) (σ j) (hσ_inc i j hij) p hp q hq,
    Finset.filter_subset _ _, hσ_card, fun l hl => (Finset.mem_filter.mp hl).2⟩
