import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1

/-!
# Varnavides affine-copy averaging in ZMod p
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1.H2 := by
  intro k M x hk hM hx hlocal p hpFact T hT
  have hp : p.Prime := hpFact.out
  have hp2 : 2 ≤ p := hp.two_le
  let AP : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)
  change (p : ℝ) ^ 2 ≤ (2 * x * (M : ℝ) ^ 2) * (AP.card : ℝ)
  by_cases hpM : p ≤ M
  · let diag : Finset (ZMod p × ZMod p) := T.image (fun t => (t, (0 : ZMod p)))
    have hdiag_sub : diag ⊆ AP := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => ?_⟩
      simpa using ht
    have hdiag_card : T.card ≤ AP.card := by
      have hinj : Function.Injective (fun t : ZMod p => (t, (0 : ZMod p))) :=
        fun _ _ h => congrArg Prod.fst h
      exact (Finset.card_image_of_injective T hinj).symm.trans_le (Finset.card_le_card hdiag_sub)
    have hpM_r : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpM
    have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hdiag_r : (T.card : ℝ) ≤ (AP.card : ℝ) := by exact_mod_cast hdiag_card
    have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hp_ub : (p : ℝ) ^ 2 ≤ (2 * (p : ℝ)) * (M : ℝ) ^ 2 := by nlinarith
    have hmul : (2 * (p : ℝ)) * (M : ℝ) ^ 2 ≤ (x * (T.card : ℝ)) * (M : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    have hle1 : (x * (T.card : ℝ)) * (M : ℝ) ^ 2 ≤ x * (AP.card : ℝ) * (M : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag_r (by linarith)) (sq_nonneg _)
    have hAP_M_nonneg : 0 ≤ (AP.card : ℝ) * (M : ℝ) ^ 2 := by positivity
    have hle2 : x * (AP.card : ℝ) * (M : ℝ) ^ 2 ≤ (2 * x * (M : ℝ) ^ 2) * (AP.card : ℝ) := by
      nlinarith
    linarith
  · have hMp : M < p := by omega
    let V : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
    have hV_card : V.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    let Pairs : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ V
    have hPairs_card : Pairs.card = p * (p - 1) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card, hV_card]
    let A : ZMod p × ZMod p → Finset ℕ :=
      fun uv => (Finset.range M).filter (fun j => uv.1 + (j : ZMod p) * uv.2 ∈ T)
    have hsum : ∑ uv ∈ Pairs, (A uv).card = M * (p - 1) * T.card := by
      simp_rw [A, Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range M,
          (∑ uv ∈ Pairs, (if uv.1 + (j : ZMod p) * uv.2 ∈ T then (1 : ℕ) else 0)) =
            (p - 1) * T.card := by
        intro j _
        dsimp [Pairs]
        rw [Finset.sum_product_right]
        have hshift : ∀ v : ZMod p,
            (∑ u : ZMod p, (if u + (j : ZMod p) * v ∈ T then (1 : ℕ) else 0)) = T.card := by
          intro v
          let e : ZMod p ≃ ZMod p := Equiv.addRight ((j : ZMod p) * v)
          have hbij : ((Finset.univ : Finset (ZMod p)).filter
              (fun u => u + (j : ZMod p) * v ∈ T)) = T.map e.symm.toEmbedding := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding]
            constructor
            · intro hu
              exact ⟨u + (j : ZMod p) * v, hu, by simp [e]⟩
            · rintro ⟨t, ht, rfl⟩
              simpa [e] using ht
          rw [← Finset.card_filter, hbij, Finset.card_map]
        calc
          ∑ v ∈ V, ∑ u : ZMod p, (if u + (j : ZMod p) * v ∈ T then (1 : ℕ) else 0)
              = ∑ _v ∈ V, T.card := Finset.sum_congr rfl fun v _ => hshift v
          _ = V.card * T.card := by simp
          _ = (p - 1) * T.card := by rw [hV_card]
      calc
        ∑ j ∈ Finset.range M,
            ∑ uv ∈ Pairs, (if uv.1 + (j : ZMod p) * uv.2 ∈ T then (1 : ℕ) else 0)
            = ∑ _j ∈ Finset.range M, (p - 1) * T.card := Finset.sum_congr rfl hinner
        _ = M * (p - 1) * T.card := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc]
    classical
    let Heavy : Finset (ZMod p × ZMod p) :=
      Pairs.filter (fun uv => (M : ℝ) ≤ x * ((A uv).card : ℝ))
    let Light : Finset (ZMod p × ZMod p) :=
      Pairs.filter (fun uv => ¬ ((M : ℝ) ≤ x * ((A uv).card : ℝ)))
    have hsplit : ∑ uv ∈ Heavy, ((A uv).card : ℝ) + ∑ uv ∈ Light, ((A uv).card : ℝ) =
        ∑ uv ∈ Pairs, ((A uv).card : ℝ) := by
      simpa [Heavy, Light] using
        (Finset.sum_filter_add_sum_filter_not Pairs
          (fun uv => (M : ℝ) ≤ x * ((A uv).card : ℝ)) (fun uv => ((A uv).card : ℝ)))
    have hp1_r : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      norm_num
    have hsum_r : ∑ uv ∈ Pairs, ((A uv).card : ℝ) = (M : ℝ) * ((p : ℝ) - 1) * (T.card : ℝ) := by
      rw [← Nat.cast_sum, hsum, Nat.cast_mul, Nat.cast_mul, hp1_r]
    have hLight_card : (Light.card : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      have hle : Light.card ≤ p * (p - 1) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hPairs_card
      have hle_r : (Light.card : ℝ) ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [hp1_r] using hle_r
    have hLight_ub : x * ∑ uv ∈ Light, ((A uv).card : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) * (M : ℝ) := by
      calc
        x * ∑ uv ∈ Light, ((A uv).card : ℝ) = ∑ uv ∈ Light, x * ((A uv).card : ℝ) :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _uv ∈ Light, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro uv huv
          exact (not_le.mp (Finset.mem_filter.mp huv).2).le
        _ = (Light.card : ℝ) * (M : ℝ) := by simp
        _ ≤ (p : ℝ) * ((p : ℝ) - 1) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hLight_card (Nat.cast_nonneg M)
    have hHeavy_ub : ∑ uv ∈ Heavy, ((A uv).card : ℝ) ≤ (Heavy.card : ℝ) * (M : ℝ) := by
      calc
        ∑ uv ∈ Heavy, ((A uv).card : ℝ) ≤ ∑ _uv ∈ Heavy, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro uv _
          have hle : (A uv).card ≤ M :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range M)
          exact_mod_cast hle
        _ = (Heavy.card : ℝ) * (M : ℝ) := by simp
    have hHeavy_mul_ub : x * ∑ uv ∈ Heavy, ((A uv).card : ℝ) ≤ x * ((Heavy.card : ℝ) * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hHeavy_ub (by linarith)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp2]
    have hTotal_lb : 2 * (p : ℝ) * ((p : ℝ) - 1) * (M : ℝ) ≤
        x * ∑ uv ∈ Pairs, ((A uv).card : ℝ) := by
      rw [hsum_r]
      nlinarith [mul_le_mul_of_nonneg_right hT (mul_nonneg hM_pos.le hp1_nonneg)]
    have hHeavy_mul_lb : (p : ℝ) * ((p : ℝ) - 1) * (M : ℝ) ≤ x * (Heavy.card : ℝ) * (M : ℝ) := by
      have hxs : x * ∑ uv ∈ Heavy, ((A uv).card : ℝ) + x * ∑ uv ∈ Light, ((A uv).card : ℝ) =
          x * ∑ uv ∈ Pairs, ((A uv).card : ℝ) := by
        rw [← mul_add, hsplit]
      linarith
    have hHeavy_lb : (p : ℝ) * ((p : ℝ) - 1) ≤ x * (Heavy.card : ℝ) :=
      le_of_mul_le_mul_right hHeavy_mul_lb hM_pos
    have hp2_le : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
      have h : p ≤ 2 * (p - 1) := by omega
      have h' : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h
      linarith [hp1_r]
    have hHeavy_sq : (p : ℝ) ^ 2 ≤ 2 * x * (Heavy.card : ℝ) := by nlinarith
    have hex : ∀ uv ∈ Heavy, ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A uv :=
      fun uv huv => hlocal (A uv) (Finset.filter_subset _ _) (Finset.mem_filter.mp huv).2
    let aOf (uv : ZMod p × ZMod p) : ℕ := if h : uv ∈ Heavy then Classical.choose (hex uv h) else 0
    let dOf (uv : ZMod p × ZMod p) : ℕ :=
      if h : uv ∈ Heavy then Classical.choose (Classical.choose_spec (hex uv h)) else 1
    have ha_d_spec : ∀ uv ∈ Heavy,
        0 < dOf uv ∧ ∀ i ∈ Finset.range k, aOf uv + i * dOf uv ∈ A uv := by
      intro uv huv
      simp only [aOf, dOf, dif_pos huv]
      exact Classical.choose_spec (Classical.choose_spec (hex uv huv))
    have ha_ub : ∀ uv ∈ Heavy, aOf uv < M := by
      intro uv huv
      have hm := (ha_d_spec uv huv).2 0 (Finset.mem_range.mpr (by omega))
      simp only [zero_mul, add_zero] at hm
      exact Finset.mem_range.mp (Finset.filter_subset _ _ hm)
    have hd_ub : ∀ uv ∈ Heavy, dOf uv < M := by
      intro uv huv
      have hm := (ha_d_spec uv huv).2 1 (Finset.mem_range.mpr (by omega))
      have hlt : aOf uv + 1 * dOf uv < M := Finset.mem_range.mp (Finset.filter_subset _ _ hm)
      omega
    let Φ (uv : ZMod p × ZMod p) : (ZMod p × ZMod p) × (ℕ × ℕ) :=
      ((uv.1 + (aOf uv : ZMod p) * uv.2, (dOf uv : ZMod p) * uv.2), (aOf uv, dOf uv))
    have hΦ_maps : ∀ uv ∈ Heavy, Φ uv ∈ AP ×ˢ (Finset.range M ×ˢ Finset.range M) := by
      intro uv huv
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ha_ub uv huv),
          Finset.mem_range.mpr (hd_ub uv huv)⟩⟩
      intro i hi
      have hmem := (Finset.mem_filter.mp ((ha_d_spec uv huv).2 i hi)).2
      have heq : (uv.1 + (aOf uv : ZMod p) * uv.2) + (i : ZMod p) * ((dOf uv : ZMod p) * uv.2) =
          uv.1 + ((aOf uv + i * dOf uv : ℕ) : ZMod p) * uv.2 := by
        push_cast
        ring
      rwa [heq]
    have hΦ_inj : Set.InjOn Φ (Heavy : Set (ZMod p × ZMod p)) := by
      intro uv₁ huv₁ uv₂ huv₂ h12
      have ha : aOf uv₁ = aOf uv₂ := congrArg (fun z => z.2.1) h12
      have hd : dOf uv₁ = dOf uv₂ := congrArg (fun z => z.2.2) h12
      have h1 : uv₁.1 + (aOf uv₁ : ZMod p) * uv₁.2 = uv₂.1 + (aOf uv₂ : ZMod p) * uv₂.2 :=
        congrArg (fun z => z.1.1) h12
      have h2 : (dOf uv₁ : ZMod p) * uv₁.2 = (dOf uv₂ : ZMod p) * uv₂.2 :=
        congrArg (fun z => z.1.2) h12
      have hd_pos : 0 < dOf uv₁ := (ha_d_spec uv₁ huv₁).1
      have hd_lt : dOf uv₁ < p := lt_trans (hd_ub uv₁ huv₁) hMp
      have hd_nz : (dOf uv₁ : ZMod p) ≠ 0 := by
        intro h0
        exact (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt) ((ZMod.natCast_eq_zero_iff (dOf uv₁) p).mp h0)
      rw [← hd] at h2
      have hv : uv₁.2 = uv₂.2 := mul_left_cancel₀ hd_nz h2
      rw [← ha, ← hv] at h1
      have hu : uv₁.1 = uv₂.1 := add_right_cancel h1
      exact Prod.ext hu hv
    have hHeavy_le : Heavy.card ≤ AP.card * (M * M) := by
      have hc := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
      simpa [Finset.card_product, Finset.card_range] using hc
    have hHeavy_le_r : (Heavy.card : ℝ) ≤ (AP.card : ℝ) * (M : ℝ) ^ 2 := by
      have hr : (Heavy.card : ℝ) ≤ (AP.card : ℝ) * ((M : ℝ) * (M : ℝ)) := by exact_mod_cast hHeavy_le
      nlinarith
    nlinarith
