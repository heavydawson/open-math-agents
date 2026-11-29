import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1

/-!
# Ordered four-block extraction for linear four-uniform hypergraphs

Given `δ > 0`, pick `K = max 4 (⌈1 / δ⌉₊ + 1)` and `ε = δ / (2 * K ^ 4)`. For any ordered linear
4-uniform hypergraph `(X, A)` with `|X| ≤ n` and `δ * n ^ 2 ≤ |A|`, partition `X` by rank into
`K` consecutive blocks `blk c` of size satisfying `((blk c).card - 1) * K ≤ |X|`. Edges meeting any
block twice consume distinct within-block pairs, contributing at most `|X| ^ 2 / (2 * K) ≤ (δ / 2) * n ^ 2`,
so averaging the remaining edges over strictly increasing block quadruples yields four ordered blocks
capturing at least `ε * n ^ 2` edges.
-/

namespace OrderedFourBlockHypergraph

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

end OrderedFourBlockHypergraph

open OrderedFourBlockHypergraph in
open scoped Classical BigOperators in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H2 := by
  intro δ hδ
  let K : ℕ := max 4 (Nat.ceil (1 / δ) + 1)
  have hK_ge4 : 4 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_eps : (1 : ℝ) ≤ (K : ℝ) * δ := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (K : ℝ) := by
      have : Nat.ceil (1 / δ) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    exact (div_le_iff₀ hδ).mp (h1.trans h2)
  refine ⟨δ / (2 * (K : ℝ) ^ 4), by positivity, ?_⟩
  intro α β X A e f n hXn hInj he hLinear hDense
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _,
      fun _ _ _ _ hp => (Finset.notMem_empty _ hp).elim,
      ∅, Finset.empty_subset _, fun _ ha => (Finset.notMem_empty _ ha).elim, by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hDense
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hcard0 : A.card = 0 := by omega
    rw [hcard0] at hA_pos
    simp at hA_pos)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hm_pos : 0 < X.card := by
    have hsub0 : e a₀ ⊆ X := (he a₀ ha₀).1
    have hcard0 : (e a₀).card = 4 := (he a₀ ha₀).2
    have hle := Finset.card_le_card hsub0
    omega
  set m : ℕ := X.card
  let rank (p : α) : ℕ := (X.filter (fun q => f q < f p)).card
  have hrank_lt : ∀ p ∈ X, rank p < m := by
    intro p hp
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : p ∈ X.filter (fun q => f q < f p) := heq.symm ▸ hp
    exact lt_irrefl (f p) (Finset.mem_filter.mp hmem).2
  have hrank_mono : ∀ p ∈ X, ∀ q ∈ X, f p < f q → rank p < rank q := by
    intro p hp q hq hpq
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      obtain ⟨hrX, hrp⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrX, hrp.trans hpq⟩
    · intro heq
      have hmem : p ∈ X.filter (fun r => f r < f p) :=
        heq ▸ Finset.mem_filter.mpr ⟨hp, hpq⟩
      exact lt_irrefl (f p) (Finset.mem_filter.mp hmem).2
  have hrank_inj : Set.InjOn rank (X : Set α) := by
    intro p hp q hq heq
    have hpX : p ∈ X := Finset.mem_coe.mp hp
    have hqX : q ∈ X := Finset.mem_coe.mp hq
    rcases lt_trichotomy (f p) (f q) with hlt | hEq | hgt
    · exact absurd heq (ne_of_lt (hrank_mono p hpX q hqX hlt))
    · exact hInj hp hq hEq
    · exact absurd heq.symm (ne_of_lt (hrank_mono q hqX p hpX hgt))
  have hf_of_rank_lt : ∀ p ∈ X, ∀ q ∈ X, rank p < rank q → f p < f q := by
    intro p hp q hq hr
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | hEq
    · have := hrank_mono q hq p hp hlt; omega
    · have hpq : p = q := hInj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hEq.symm
      subst hpq; omega
  let bIdx (p : α) : ℕ := rank p * K / m
  have hbIdx_lt : ∀ p ∈ X, bIdx p < K := by
    intro p hp
    dsimp [bIdx]
    exact (Nat.div_lt_iff_lt_mul hm_pos).mpr
      (by rw [mul_comm K m]; exact Nat.mul_lt_mul_of_pos_right (hrank_lt p hp) hK_pos)
  let blk (c : Fin K) : Finset α := X.filter (fun p => bIdx p = c.1)
  have hblk_sub : ∀ c : Fin K, blk c ⊆ X := fun _ => Finset.filter_subset _ _
  have hblk_ord : ∀ c₁ c₂ : Fin K, c₁ < c₂ → ∀ p ∈ blk c₁, ∀ q ∈ blk c₂, f p < f q := by
    intro c₁ c₂ hlt p hp q hq
    obtain ⟨hpX, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqX, hqb⟩ := Finset.mem_filter.mp hq
    have hr : rank p < rank q := by
      by_contra hle
      push Not at hle
      have hdiv : rank q * K / m ≤ rank p * K / m :=
        Nat.div_le_div_right (Nat.mul_le_mul_right K hle)
      dsimp only [bIdx] at hpb hqb
      rw [hpb, hqb] at hdiv
      have hc : c₁.1 < c₂.1 := hlt
      omega
    exact hf_of_rank_lt p hpX q hqX hr
  have hblk_sum : ∑ c : Fin K, (blk c).card = m := by
    have hunion : Finset.univ.biUnion blk = X := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
      constructor
      · rintro ⟨_, hpX, _⟩; exact hpX
      · intro hpX; exact ⟨⟨bIdx p, hbIdx_lt p hpX⟩, hpX, rfl⟩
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
  let PairSet : Finset (Finset α) :=
    (X.powersetCard 2).filter (fun s => ∃ c : Fin K, s ⊆ blk c)
  have hPair_bound : 2 * K * PairSet.card ≤ m ^ 2 := by
    have hsub : PairSet ⊆ Finset.univ.biUnion (fun c : Fin K => (blk c).powersetCard 2) := by
      intro s hs
      obtain ⟨hs2, c, hcb⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
        Finset.mem_powersetCard.mpr ⟨hcb, (Finset.mem_powersetCard.mp hs2).2⟩⟩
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
  -- Split A into bad (repeating a block) and good (4 distinct blocks)
  let A_bad : Finset β := A.filter (fun a => ∃ c : Fin K, 2 ≤ (e a ∩ blk c).card)
  let A_good : Finset β := A.filter (fun a => ¬ ∃ c : Fin K, 2 ≤ (e a ∩ blk c).card)
  have hA_split : A_bad.card + A_good.card = A.card := by
    simp only [A_bad, A_good, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ a ∈ A, ((if ∃ c : Fin K, 2 ≤ (e a ∩ blk c).card then 1 else 0) +
            if ¬ ∃ c : Fin K, 2 ≤ (e a ∩ blk c).card then 1 else 0)
        = ∑ _a ∈ A, 1 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
      _ = A.card := by simp
  have hAbad_le : A_bad.card ≤ PairSet.card := by
    let witness (a : β) : Finset α :=
      if h : ∃ s ∈ PairSet, s ⊆ e a then Classical.choose h else ∅
    have hex_pair : ∀ a ∈ A_bad, ∃ s ∈ PairSet, s ⊆ e a := by
      intro a ha
      obtain ⟨_, c, hc2⟩ := Finset.mem_filter.mp ha
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (e a ∩ blk c).card)
      obtain ⟨hpA, hpB⟩ := Finset.mem_inter.mp hp
      obtain ⟨hqA, hqB⟩ := Finset.mem_inter.mp hq
      have hsubB : ({p, q} : Finset α) ⊆ blk c :=
        Finset.insert_subset hpB (Finset.singleton_subset_iff.mpr hqB)
      have hsubX : ({p, q} : Finset α) ⊆ X := hsubB.trans (hblk_sub c)
      refine ⟨{p, q}, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsubX, Finset.card_pair hpq⟩, c, hsubB⟩,
        Finset.insert_subset hpA (Finset.singleton_subset_iff.mpr hqA)⟩
    refine Finset.card_le_card_of_injOn witness ?_ ?_
    · intro a ha
      have hex := hex_pair a (Finset.mem_coe.mp ha)
      dsimp only [witness]
      rw [dif_pos hex]
      exact Finset.mem_coe.mpr (Classical.choose_spec hex).1
    · intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1
      have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1
      have hex₁ := hex_pair a₁ (Finset.mem_coe.mp ha₁)
      have hex₂ := hex_pair a₂ (Finset.mem_coe.mp ha₂)
      dsimp only [witness] at hEq
      rw [dif_pos hex₁, dif_pos hex₂] at hEq
      set s := Classical.choose hex₁
      have hsP : s ∈ PairSet := (Classical.choose_spec hex₁).1
      have hs1 : s ⊆ e a₁ := (Classical.choose_spec hex₁).2
      have hs2 : s ⊆ e a₂ := hEq ▸ (Classical.choose_spec hex₂).2
      have hscard : s.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsP).1).2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      exact hLinear a₁ ha₁A a₂ ha₂A p (hs1 hp) q (hs1 hq) hpq (hs2 hp) (hs2 hq)
  have hAgood_ge : (δ / 2) * (n : ℝ) ^ 2 ≤ (A_good.card : ℝ) := by
    have hmn : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hXn 2
    have h1 : (2 : ℝ) * (K : ℝ) * (A_bad.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : 2 * K * A_bad.card ≤ n ^ 2 := ((Nat.mul_le_mul_left _ hAbad_le).trans hPair_bound).trans hmn
      exact_mod_cast this
    have hbad_real : (A_bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) * (K : ℝ) * (A_bad.card : ℝ) ≤ ((K : ℝ) * δ) * (n : ℝ) ^ 2 := by
        nlinarith [hK_eps, sq_nonneg (n : ℝ)]
      nlinarith [hK_real_pos]
    have hsplitR : (A_bad.card : ℝ) + (A_good.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hA_split
    linarith
  -- Pigeonhole over strictly increasing 4-tuples of block indices
  let GoodTuples : Finset (Fin 4 → Fin K) :=
    Finset.univ.filter (fun σ => ∀ i j : Fin 4, i < j → σ i < σ j)
  let capA (σ : Fin 4 → Fin K) : Finset β :=
    A.filter (fun a => ∀ i : Fin 4, ∃ p ∈ blk (σ i), p ∈ e a)
  have hAgood_sub : A_good ⊆ GoodTuples.biUnion capA := by
    intro a ha
    obtain ⟨haA, hano⟩ := Finset.mem_filter.mp ha
    push Not at hano
    let fC : α → Fin K := fun p => if h : p ∈ X then ⟨bIdx p, hbIdx_lt p h⟩ else ⟨0, hK_pos⟩
    let C : Finset (Fin K) := (e a).image fC
    have hC_card : C.card = 4 := by
      have hinjC : Set.InjOn fC (e a : Set α) := by
        intro p hp q hq hEq
        have hpX : p ∈ X := (he a haA).1 (Finset.mem_coe.mp hp)
        have hqX : q ∈ X := (he a haA).1 (Finset.mem_coe.mp hq)
        dsimp only [fC] at hEq
        simp only [dif_pos hpX, dif_pos hqX] at hEq
        let c : Fin K := ⟨bIdx p, hbIdx_lt p hpX⟩
        have hpc : p ∈ e a ∩ blk c :=
          Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hp, Finset.mem_filter.mpr ⟨hpX, rfl⟩⟩
        have hqc : q ∈ e a ∩ blk c :=
          Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hq, Finset.mem_filter.mpr ⟨hqX, (congrArg Fin.val hEq).symm⟩⟩
        by_contra hne
        have h2 : 2 ≤ (e a ∩ blk c).card := Finset.one_lt_card.mpr ⟨p, hpc, q, hqc, hne⟩
        have hlt := hano c
        omega
      rw [Finset.card_image_of_injOn hinjC]
      exact (he a haA).2
    let eC : Fin 4 ≃o ↥C := C.orderIsoOfFin hC_card
    let σ : Fin 4 → Fin K := fun i => (eC i).1
    have hσ_mem : σ ∈ GoodTuples := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun i j hij => ?_⟩
      exact eC.strictMono hij
    refine Finset.mem_biUnion.mpr ⟨σ, hσ_mem, Finset.mem_filter.mpr ⟨haA, ?_⟩⟩
    intro i
    have hmemC : σ i ∈ C := (eC i).2
    obtain ⟨p, hpea, hpEq⟩ := Finset.mem_image.mp hmemC
    have hpX : p ∈ X := (he a haA).1 hpea
    dsimp only [fC] at hpEq
    simp only [dif_pos hpX] at hpEq
    exact ⟨p, Finset.mem_filter.mpr ⟨hpX, congrArg Fin.val hpEq⟩, hpea⟩
  have hGT_card : GoodTuples.card ≤ K ^ 4 := by
    calc GoodTuples.card
        ≤ (Finset.univ : Finset (Fin 4 → Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K ^ 4 := by simp
  have hGT_ne : GoodTuples.Nonempty := by
    refine ⟨fun i => ⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => hij⟩⟩
  have hex_σ : ∃ σ ∈ GoodTuples, (δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ ((capA σ).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_lt : (∑ σ ∈ GoodTuples, ((capA σ).card : ℝ)) <
        (GoodTuples.card : ℝ) * ((δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2) := by
      calc ∑ σ ∈ GoodTuples, ((capA σ).card : ℝ)
          < ∑ _σ ∈ GoodTuples, (δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty hGT_ne fun σ hσ => hno σ hσ
        _ = (GoodTuples.card : ℝ) * ((δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hGT_R : (GoodTuples.card : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hGT_card
    have hmul_le : (GoodTuples.card : ℝ) * ((δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2) ≤
        (δ / 2) * (n : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) ≤ (δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2 := by positivity
      calc (GoodTuples.card : ℝ) * ((δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2)
          ≤ (K : ℝ) ^ 4 * ((δ / (2 * (K : ℝ) ^ 4)) * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hGT_R hpos
        _ = (δ / 2) * (n : ℝ) ^ 2 := by field_simp [hK_real_pos.ne']
    have hAg_le : (A_good.card : ℝ) ≤ ∑ σ ∈ GoodTuples, ((capA σ).card : ℝ) := by
      have hnat : A_good.card ≤ ∑ σ ∈ GoodTuples, (capA σ).card :=
        (Finset.card_le_card hAgood_sub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    linarith
  obtain ⟨σ, hσG, hσ_card⟩ := hex_σ
  have hσ_inc : ∀ i j : Fin 4, i < j → σ i < σ j := (Finset.mem_filter.mp hσG).2
  refine ⟨fun i => blk (σ i), fun i => hblk_sub (σ i),
    fun i j hij p hp q hq => hblk_ord (σ i) (σ j) (hσ_inc i j hij) p hp q hq,
    capA σ, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.mp ha).2, hσ_card⟩
