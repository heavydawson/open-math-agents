import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R1

/-!
# Dyadic popular-degree shell extraction for dense 4-uniform hypergraphs

From `ρ * |W|^2 ≤ |Q|` and the 4-uniform double count `∑_{p ∈ W} deg_Q(p) = 4 * |Q|`, vertices
with degree `< ⌊ρ * |W|⌋` contribute at most `ρ * |W|^2` incidences, leaving at least
`3 * ρ * |W|^2` incidences on `W_hi = {p ∈ W | ⌊ρ * |W|⌋ ≤ deg_Q(p)}`. Covering `W_hi` by
`K = ⌈1 / ρ⌉ + 2` dyadic degree buckets `B_j = {p ∈ W | 2^j d0 ≤ deg_Q(p) < 2^(j+1) d0}` and
bounding each vertex degree by `|W| / 3` yields a bucket `B_j` of linear size `(9 * ρ / K) * |W|`.
-/

namespace DyadicDegreeShell

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma exists_dyadic_bucket (d0 K x : ℕ) (hlo : d0 ≤ x) (hhi : x < 2 ^ K * d0) :
    ∃ j ∈ Finset.range K, 2 ^ j * d0 ≤ x ∧ x < 2 ^ (j + 1) * d0 := by
  induction K with
  | zero =>
    simp at hhi
    omega
  | succ K ih =>
    by_cases hlt : x < 2 ^ K * d0
    · obtain ⟨j, hj, h1, h2⟩ := ih hlt
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), h1, h2⟩
    · exact ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), Nat.le_of_not_lt hlt, hhi⟩

lemma sum_le_sum_biUnion {α ι : Type*} [DecidableEq α] (s : Finset ι) (f : ι → Finset α)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion f, g a ≤ ∑ i ∈ s, ∑ a ∈ f i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have huni : ∑ a ∈ f i ∪ s.biUnion f, g a + ∑ a ∈ f i ∩ s.biUnion f, g a =
        ∑ a ∈ f i, g a + ∑ a ∈ s.biUnion f, g a := Finset.sum_union_inter
    have hnonneg : 0 ≤ ∑ a ∈ f i ∩ s.biUnion f, g a := Finset.sum_nonneg fun x _ => hg x
    linarith

lemma exists_max_term {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (M : ℝ)
    (hsum : (s.card : ℝ) * M ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, M ≤ f i := by
  by_contra h
  push Not at h
  have hlt : ∑ i ∈ s, f i < ∑ _i ∈ s, M := Finset.sum_lt_sum_of_nonempty hs h
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

end DyadicDegreeShell

open EuclideanGeometry Finset DyadicDegreeShell
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1.H1 := by
  intro ρ hρ
  let M0 : ℕ := Nat.ceil (1 / ρ) + 1
  let K : ℕ := M0 + 1
  let c : ℝ := min (ρ / 2) (9 * ρ / (K : ℝ))
  let N : ℕ := max 2 (Nat.ceil (2 / ρ))
  have hK_pos : 0 < K := Nat.succ_pos M0
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min (by positivity) (div_pos (mul_pos (by norm_num) hρ) hK_real_pos)
  refine ⟨c, hc_pos, N, fun W Q hNW hQ4 hdeg_cap hQ_dense => ?_⟩
  have h2W : 2 ≤ W.card := le_trans (le_max_left _ _) hNW
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil_W : Nat.ceil (2 / ρ) ≤ W.card := le_trans (le_max_right _ _) hNW
  have hdiv_W : 2 / ρ ≤ (W.card : ℝ) := Nat.ceil_le.mp hceil_W
  have h2_le_ρW : 2 ≤ ρ * (W.card : ℝ) := by
    have h := (div_le_iff₀ hρ).mp hdiv_W
    linarith
  let deg : ℝ² → ℕ := fun p => (Q.filter (fun F => p ∈ F)).card
  have hsum_deg : ∑ p ∈ W, deg p = 4 * Q.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ F ∈ Q, ∑ p ∈ W, (if p ∈ F then 1 else 0)
        = ∑ F ∈ Q, (W.filter (fun p => p ∈ F)).card := by
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [Finset.card_filter]
      _ = ∑ F ∈ Q, F.card := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hflt : W.filter (fun p => p ∈ F) = F := by
              ext p
              simp only [Finset.mem_filter]
              exact ⟨And.right, fun hp => ⟨(hQ4 F hF).1 hp, hp⟩⟩
            rw [hflt]
      _ = ∑ _F ∈ Q, 4 := Finset.sum_congr rfl fun F hF => (hQ4 F hF).2
      _ = 4 * Q.card := by simp [mul_comm]
  have hsum_deg_lb : 4 * ρ * (W.card : ℝ) ^ 2 ≤ ∑ p ∈ W, (deg p : ℝ) := by
    have hcast : (∑ p ∈ W, (deg p : ℝ)) = 4 * (Q.card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsum_deg
      push_cast at h
      exact h
    linarith
  let d0 : ℕ := Nat.floor (ρ * (W.card : ℝ))
  have hd0_le : (d0 : ℝ) ≤ ρ * (W.card : ℝ) := Nat.floor_le (by linarith)
  have hρW_lt : ρ * (W.card : ℝ) < (d0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd0_lb : (ρ / 2) * (W.card : ℝ) ≤ (d0 : ℝ) := by linarith
  have hd0_pos : 0 < d0 := by
    refine (Nat.cast_pos (α := ℝ)).mp ?_
    linarith
  let W_hi : Finset ℝ² := W.filter (fun p => d0 ≤ deg p)
  let W_lo : Finset ℝ² := W.filter (fun p => ¬ d0 ≤ deg p)
  have hsplit : ∑ p ∈ W_hi, (deg p : ℝ) + ∑ p ∈ W_lo, (deg p : ℝ) = ∑ p ∈ W, (deg p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not W (fun p => d0 ≤ deg p) (fun p => (deg p : ℝ))
  have hlo_ub : ∑ p ∈ W_lo, (deg p : ℝ) ≤ ρ * (W.card : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ W_lo, (deg p : ℝ) ≤ ρ * (W.card : ℝ) := by
      intro p hp
      have hlt : deg p < d0 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hltR : (deg p : ℝ) ≤ (d0 : ℝ) := Nat.cast_le.mpr hlt.le
      linarith
    have hsum1 : ∑ p ∈ W_lo, (deg p : ℝ) ≤ ∑ _p ∈ W_lo, (ρ * (W.card : ℝ)) :=
      Finset.sum_le_sum hterm
    have hWlo_le : (W_lo.card : ℝ) ≤ (W.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hnonneg : 0 ≤ ρ * (W.card : ℝ) := by linarith
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hmul : (W_lo.card : ℝ) * (ρ * (W.card : ℝ)) ≤ (W.card : ℝ) * (ρ * (W.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hWlo_le hnonneg
    linarith
  have hhi_lb : 3 * ρ * (W.card : ℝ) ^ 2 ≤ ∑ p ∈ W_hi, (deg p : ℝ) := by linarith
  let D_of : ℕ → ℕ := fun j => 2 ^ j * d0
  let B_of : ℕ → Finset ℝ² := fun j => W.filter (fun p => D_of j ≤ deg p ∧ deg p < 2 * D_of j)
  have hW_lt_pow : W.card < 2 ^ K * d0 := by
    have hinv_lt_M0 : 1 / ρ < (M0 : ℝ) := by
      have hceil : 1 / ρ ≤ (Nat.ceil (1 / ρ) : ℝ) := Nat.le_ceil _
      dsimp only [M0]
      push_cast
      linarith
    have hM0_lt_pow : M0 < 2 ^ M0 := Nat.lt_two_pow_self
    have hinv_lt_pow : 1 / ρ < ((2 ^ M0 : ℕ) : ℝ) := by
      have : (M0 : ℝ) < ((2 ^ M0 : ℕ) : ℝ) := Nat.cast_lt.mpr hM0_lt_pow
      linarith
    have hW_le_mul : (W.card : ℝ) ≤ (2 / ρ) * (d0 : ℝ) := by
      have heq : (2 / ρ) * ((ρ / 2) * (W.card : ℝ)) = (W.card : ℝ) := by
        field_simp [hρ.ne']
      have hnonneg : 0 ≤ 2 / ρ := div_nonneg (by norm_num) hρ.le
      nlinarith
    have hlt_powR : (2 / ρ) * (d0 : ℝ) < ((2 ^ K * d0 : ℕ) : ℝ) := by
      have hd0R : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd0_pos
      have h2K : ((2 ^ K * d0 : ℕ) : ℝ) = (2 * ((2 ^ M0 : ℕ) : ℝ)) * (d0 : ℝ) := by
        dsimp only [K]
        push_cast
        rw [pow_succ]
        ring
      rw [h2K]
      have h2div : 2 / ρ < 2 * ((2 ^ M0 : ℕ) : ℝ) := by
        have h2eq : 2 / ρ = 2 * (1 / ρ) := by ring
        rw [h2eq]
        linarith
      exact mul_lt_mul_of_pos_right h2div hd0R
    exact Nat.cast_lt.mp (lt_of_le_of_lt hW_le_mul hlt_powR)
  have hW_hi_sub : W_hi ⊆ (Finset.range K).biUnion B_of := by
    intro p hp
    obtain ⟨hpW, hp_d0⟩ := Finset.mem_filter.mp hp
    have hcap : 3 * deg p ≤ W.card - 1 := hdeg_cap p hpW
    have hltW : deg p < W.card := by omega
    obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_bucket d0 K (deg p) hp_d0 (hltW.trans hW_lt_pow)
    refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hpW, hlo, ?_⟩⟩
    show deg p < 2 * (2 ^ j * d0)
    rw [show 2 * (2 ^ j * d0) = 2 ^ (j + 1) * d0 by rw [pow_succ]; ring]
    exact hhi
  have hsum_hi_le : ∑ p ∈ W_hi, (deg p : ℝ) ≤
      ∑ j ∈ Finset.range K, ((B_of j).card : ℝ) * ((W.card : ℝ) / 3) := by
    have h1 : ∑ p ∈ W_hi, (deg p : ℝ) ≤ ∑ p ∈ (Finset.range K).biUnion B_of, (deg p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hW_hi_sub fun _ _ _ => Nat.cast_nonneg _
    have h2 : ∑ p ∈ (Finset.range K).biUnion B_of, (deg p : ℝ) ≤
        ∑ j ∈ Finset.range K, ∑ p ∈ B_of j, (deg p : ℝ) :=
      sum_le_sum_biUnion (Finset.range K) B_of (fun p => (deg p : ℝ)) fun _ => Nat.cast_nonneg _
    have h3 : ∑ j ∈ Finset.range K, ∑ p ∈ B_of j, (deg p : ℝ) ≤
        ∑ j ∈ Finset.range K, ((B_of j).card : ℝ) * ((W.card : ℝ) / 3) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hpt : ∀ p ∈ B_of j, (deg p : ℝ) ≤ (W.card : ℝ) / 3 := by
        intro p hp
        have hpW : p ∈ W := (Finset.mem_filter.mp hp).1
        have hcap : 3 * deg p ≤ W.card - 1 := hdeg_cap p hpW
        have hle3 : 3 * deg p ≤ W.card := by omega
        have hcast : (3 : ℝ) * (deg p : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hle3
        linarith
      calc ∑ p ∈ B_of j, (deg p : ℝ)
          ≤ ∑ _p ∈ B_of j, ((W.card : ℝ) / 3) := Finset.sum_le_sum hpt
        _ = ((B_of j).card : ℝ) * ((W.card : ℝ) / 3) := by simp [nsmul_eq_mul]
    exact h1.trans (h2.trans h3)
  have hK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK_pos.ne'
  have hcardK : ((Finset.range K).card : ℝ) = (K : ℝ) := by simp
  have hsum_K : ((Finset.range K).card : ℝ) * ((3 * ρ / (K : ℝ)) * (W.card : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range K, ((B_of j).card : ℝ) * ((W.card : ℝ) / 3) := by
    rw [hcardK]
    have hlhs : (K : ℝ) * ((3 * ρ / (K : ℝ)) * (W.card : ℝ) ^ 2) = 3 * ρ * (W.card : ℝ) ^ 2 := by
      field_simp [hK_real_pos.ne']
    linarith
  obtain ⟨j, _, hj_lb⟩ := exists_max_term (Finset.range K) hK_ne
    (fun j => ((B_of j).card : ℝ) * ((W.card : ℝ) / 3))
    ((3 * ρ / (K : ℝ)) * (W.card : ℝ) ^ 2) hsum_K
  have hBj_lb : (9 * ρ / (K : ℝ)) * (W.card : ℝ) ≤ ((B_of j).card : ℝ) := by
    have hmul : (9 * ρ / (K : ℝ)) * (W.card : ℝ) * ((W.card : ℝ) / 3) ≤
        ((B_of j).card : ℝ) * ((W.card : ℝ) / 3) := by
      have heq : (9 * ρ / (K : ℝ)) * (W.card : ℝ) * ((W.card : ℝ) / 3) =
          (3 * ρ / (K : ℝ)) * (W.card : ℝ) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right hmul (by linarith)
  have hc_Bj : c * (W.card : ℝ) ≤ ((B_of j).card : ℝ) := by
    have hmin : c ≤ 9 * ρ / (K : ℝ) := min_le_right _ _
    have hmul : c * (W.card : ℝ) ≤ (9 * ρ / (K : ℝ)) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_right hmin hW_pos.le
    exact hmul.trans hBj_lb
  have hc_Dj : c * (W.card : ℝ) ≤ (D_of j : ℝ) := by
    have hmin : c ≤ ρ / 2 := min_le_left _ _
    have h1 : c * (W.card : ℝ) ≤ (ρ / 2) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_right hmin hW_pos.le
    have h2 : (d0 : ℝ) ≤ (D_of j : ℝ) := by
      have hnat : d0 ≤ D_of j := Nat.le_mul_of_pos_left d0 (Nat.two_pow_pos j)
      exact_mod_cast hnat
    exact h1.trans (hd0_lb.trans h2)
  have h3Dj : 3 * D_of j ≤ W.card := by
    have hpos : 0 < (B_of j).card := by
      refine (Nat.cast_pos (α := ℝ)).mp ?_
      have hcw : 0 < c * (W.card : ℝ) := mul_pos hc_pos hW_pos
      linarith
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hpos
    have hp0W : p0 ∈ W := (Finset.mem_filter.mp hp0).1
    have hp0_deg : D_of j ≤ deg p0 := (Finset.mem_filter.mp hp0).2.1
    have hcap0 : 3 * deg p0 ≤ W.card - 1 := hdeg_cap p0 hp0W
    omega
  refine ⟨B_of j, D_of j, Finset.filter_subset _ _, hc_Bj, hc_Dj, h3Dj, fun p hp => ?_⟩
  exact (Finset.mem_filter.mp hp).2
