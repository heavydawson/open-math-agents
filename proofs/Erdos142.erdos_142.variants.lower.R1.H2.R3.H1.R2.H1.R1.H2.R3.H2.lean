import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3

/-! Gowers U^5 to U^1 Parseval 3-fold derivative-spectrum extraction for `R1.H2.R3.H1.R2.H1.R1.H2.R3.H2`. -/

open Finset
open scoped BigOperators

theorem abs_mul_le_one_r {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem u2_le_p_mul_max_fourier (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  let e : ZMod p → ℂ :=
    fun k => Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℕ) : ℂ) / (p : ℂ))
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have he0 : e 0 = 1 := by simp [e]
  have he_add : ∀ a b : ZMod p, e (a + b) = e a * e b := by
    intro a b
    have hdiv : (a.val + b.val : ℕ) = (a + b).val + p * ((a.val + b.val) / p) := by
      rw [ZMod.val_add]
      exact (Nat.mod_add_div (a.val + b.val) p).symm
    have hdivC : (a.val : ℂ) + (b.val : ℂ) =
        (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
          (((a.val + b.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hdivC]
      field_simp [hp0]
    have hperiod : Complex.exp ((((a.val + b.val) / p : ℕ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) := by
      ring
    dsimp only [e]
    have h1 := congrArg Complex.exp hexp
    rw [Complex.exp_add, hperiod, mul_one, hsplit, Complex.exp_add] at h1
    exact h1.symm
  have he_conj : ∀ a : ZMod p, starRingEnd ℂ (e a) = e (-a) := by
    intro a
    have hmul_conj : e a * starRingEnd ℂ (e a) = 1 := by
      dsimp only [e]
      have hz : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ)) = 0 := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [← Complex.exp_conj, ← Complex.exp_add, hz, Complex.exp_zero]
    have hmul_neg : e a * e (-a) = 1 := by
      rw [← he_add, add_neg_cancel, he0]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul_conj.trans hmul_neg.symm)
  have he_ne_one : ∀ a : ZMod p, a ≠ 0 → e a ≠ 1 := by
    intro a ha h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (p : ℂ)) := by
      have hmul' := congrArg (· * (p : ℂ)) hn
      rw [div_mul_cancel₀ _ hp0] at hmul'
      rw [hmul']
      ring
    have hC : (a.val : ℂ) = (n : ℂ) * (p : ℂ) := mul_left_cancel₀ h2piI hmul
    have hR : (a.val : ℝ) = (n : ℝ) * (p : ℝ) := by
      have hre := congrArg Complex.re hC
      simpa only [Complex.natCast_re, Complex.intCast_re, Complex.mul_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] using hre
    have hZ : (a.val : ℤ) = n * (p : ℤ) := by exact_mod_cast hR
    have hpos : 0 < (a.val : ℤ) := by
      have : a.val ≠ 0 := fun hz => ha ((ZMod.val_eq_zero a).mp hz)
      omega
    have hlt : (a.val : ℤ) < (p : ℤ) := by exact_mod_cast ZMod.val_lt a
    rcases le_or_gt n 0 with hle | hgt <;> nlinarith
  have he_sum : ∀ b : ZMod p, ∑ x : ZMod p, e (x * b) = if b = 0 then (p : ℂ) else 0 := by
    intro b
    by_cases hb : b = 0
    · subst hb; simp [he0, ZMod.card]
    · rw [if_neg hb]
      let S := ∑ x : ZMod p, e (x * b)
      have hshift : S = S * e b := by
        calc S = ∑ x : ZMod p, e ((x + 1) * b) :=
              (Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)).symm
          _ = ∑ x : ZMod p, e (x * b) * e b := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [add_mul, one_mul, he_add]
          _ = S * e b := (Finset.sum_mul _ _ _).symm
      have hne : e b - 1 ≠ 0 := sub_ne_zero.mpr (he_ne_one b hb)
      have hzero : S * (e b - 1) = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hzero).resolve_right hne
  have hcparseval : ∀ φ : ZMod p → ℂ,
      ∑ r : ZMod p, ‖∑ a : ZMod p, φ a * e (a * r)‖ ^ 2 = (p : ℝ) * ∑ a : ZMod p, ‖φ a‖ ^ 2 := by
    intro φ
    have key : ∀ r : ZMod p, ((‖∑ a : ZMod p, φ a * e (a * r)‖ : ℂ)) ^ 2 =
        ∑ a : ZMod p, ∑ b : ZMod p, φ a * starRingEnd ℂ (φ b) * e (r * (a - b)) := by
      intro r
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul (starRingEnd ℂ), he_conj]
      have h : r * (a - b) = a * r + -(b * r) := by ring
      rw [h, he_add]
      ring
    apply Complex.ofReal_injective
    push_cast
    simp_rw [key]
    calc ∑ r : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, φ a * starRingEnd ℂ (φ b) * e (r * (a - b))
        = ∑ a : ZMod p, ∑ r : ZMod p, ∑ b : ZMod p, φ a * starRingEnd ℂ (φ b) * e (r * (a - b)) :=
          Finset.sum_comm
      _ = ∑ a : ZMod p, ∑ b : ZMod p, ∑ r : ZMod p, φ a * starRingEnd ℂ (φ b) * e (r * (a - b)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : ZMod p, ∑ b : ZMod p,
            φ a * starRingEnd ℂ (φ b) * (if a - b = 0 then (p : ℂ) else 0) := by
          simp_rw [← Finset.mul_sum, he_sum]
      _ = (p : ℂ) * ∑ a : ZMod p, (‖φ a‖ : ℂ) ^ 2 := by
          simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          ring
  have hautocorr : ∀ ξ : ZMod p,
      ((‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : ZMod p, ((∑ y : ZMod p, g y * g (y + a) : ℝ) : ℂ) * e (a * ξ) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    symm
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun a => ?_)
    simp only [Equiv.coe_addLeft]
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, he_conj]
    have h : (y + a) * ξ = a * ξ + y * ξ := by ring
    have h0 : e (y * ξ) * e (-(y * ξ)) = 1 := by
      rw [← he_add, add_neg_cancel, he0]
    rw [h, he_add]
    calc (g y : ℂ) * (g (y + a) : ℂ) * e (a * ξ)
        = (g y : ℂ) * (g (y + a) : ℂ) * e (a * ξ) * (e (y * ξ) * e (-(y * ξ))) := by
            rw [h0, mul_one]
      _ = _ := by ring
  let ghat : ZMod p → ℂ := fun ξ => ∑ x : ZMod p, (g x : ℂ) * e (x * ξ)
  have hparseval : ∑ ξ : ZMod p, ‖ghat ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hcp := hcparseval (fun x => (g x : ℂ))
    dsimp only [ghat]
    rw [hcp]
    have hsum1 : ∑ x : ZMod p, ‖(g x : ℂ)‖ ^ 2 ≤ (p : ℝ) := by
      have hle : ∑ x : ZMod p, ‖(g x : ℂ)‖ ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hax := abs_le.mp (hg x)
        nlinarith
      simpa [ZMod.card] using hle
    nlinarith
  have hfourth : ∑ ξ : ZMod p, (‖ghat ξ‖ ^ 2) ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
    have hsq : ∀ ξ : ZMod p, (‖ghat ξ‖ ^ 2) ^ 2 =
        ‖∑ a : ZMod p, ((∑ y : ZMod p, g y * g (y + a) : ℝ) : ℂ) * e (a * ξ)‖ ^ 2 := by
      intro ξ
      rw [← hautocorr ξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hsq]
    rw [hcparseval (fun a => ((∑ y : ZMod p, g y * g (y + a) : ℝ) : ℂ))]
    congr 1
    have hnorm : ∀ a : ZMod p,
        ‖((∑ y : ZMod p, g y * g (y + a) : ℝ) : ℂ)‖ ^ 2 =
          (∑ y : ZMod p, g y * g (y + a)) ^ 2 := by
      intro a
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
    refine (Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₂ => g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂))
      (fun z => g x * g (x + h₁) * (g z * g (z + h₁)))
      (fun h₂ => ?_)).symm
    dsimp only [Equiv.coe_addLeft]
    have hadd : x + h₂ + h₁ = x + h₁ + h₂ := by ring
    rw [hadd]
    ring
  obtain ⟨ξ₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (fun ξ => ‖ghat ξ‖ ^ 2)
      ⟨0, Finset.mem_univ 0⟩
  have hM_le : ∑ ξ : ZMod p, (‖ghat ξ‖ ^ 2) ^ 2 ≤ ‖ghat ξ₀‖ ^ 2 * (p : ℝ) ^ 2 := by
    calc ∑ ξ : ZMod p, (‖ghat ξ‖ ^ 2) ^ 2
        = ∑ ξ : ZMod p, ‖ghat ξ‖ ^ 2 * ‖ghat ξ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => sq _
      _ ≤ ∑ ξ : ZMod p, ‖ghat ξ₀‖ ^ 2 * ‖ghat ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_right (hmax ξ hξ) (sq_nonneg _)
      _ = ‖ghat ξ₀‖ ^ 2 * ∑ ξ : ZMod p, ‖ghat ξ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖ghat ξ₀‖ ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hparseval (sq_nonneg _)
  rw [hfourth] at hM_le
  refine ⟨ξ₀, ?_⟩
  dsimp only [ghat, e] at hM_le ⊢
  nlinarith

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3.H2 := by
  intro p hp f hf
  dsimp only
  let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
  let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
  let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => abs_mul_le_one_r (hf x) (hf (x + h₁))
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 :=
    fun h₁ h₂ x => abs_mul_le_one_r (hg1 h₁ x) (hg1 h₁ (x + h₂))
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 :=
    fun h₁ h₂ h₃ x => abs_mul_le_one_r (hg2 h₁ h₂ x) (hg2 h₁ h₂ (x + h₃))
  have hspec : ∀ h₁ h₂ h₃ : ZMod p,
      ∃ ξ : ZMod p,
        ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)) *
            (g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ ((x + h₅) + h₄)) ≤
        (p : ℝ) * ‖∑ x : ZMod p, (g3 h₁ h₂ h₃ x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h₁ h₂ h₃
    obtain ⟨ξ, hξ⟩ := u2_le_p_mul_max_fourier p (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
    refine ⟨ξ, ?_⟩
    have hreord :
        (∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)) *
            (g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ ((x + h₅) + h₄))) =
        ∑ x : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p,
          g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) * g3 h₁ h₂ h₃ (x + h₅) *
            g3 h₁ h₂ h₃ (x + h₄ + h₅) := by
      calc (∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
              (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)) *
                (g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ ((x + h₅) + h₄)))
          = ∑ h₄ : ZMod p, ∑ x : ZMod p, ∑ h₅ : ZMod p,
              (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)) *
                (g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ ((x + h₅) + h₄)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ x : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p,
              (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)) *
                (g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ ((x + h₅) + h₄)) :=
              Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p,
              g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) * g3 h₁ h₂ h₃ (x + h₅) *
                g3 h₁ h₂ h₃ (x + h₄ + h₅) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₄ _ =>
                Finset.sum_congr rfl fun h₅ _ => ?_
              have harg : (x + h₅) + h₄ = x + h₄ + h₅ := by ring
              rw [harg]
              ring
    rw [hreord]
    exact hξ
  refine ⟨fun h₁ h₂ h₃ => Classical.choose (hspec h₁ h₂ h₃), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₃ _ => ?_
  exact Classical.choose_spec (hspec h₁ h₂ h₃)
