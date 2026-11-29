import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R2

/-!
Gowers Cauchy-Schwarz additive-quadruple energy bound for the derivative spectrum `ξ`.
Two applications of Cauchy-Schwarz reduce the second moment of `Δ_h f` Fourier peaks
to the fourth moment of derivative-spectrum Fourier sums weighted by pair multiplicity,
which is bounded via Parseval (`^4`) and the additive energy of `(h, ξ h)`.
-/

open Finset

noncomputable def eChar_cs (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_cs_zero (p : ℕ) [NeZero p] : eChar_cs p 0 = 1 := by
  unfold eChar_cs
  simp

lemma eChar_cs_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar_cs p (a + b) = eChar_cs p a * eChar_cs p b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar_cs
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) *
              ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_cs_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar_cs p a) = eChar_cs p (-a) := by
  have hconj : starRingEnd ℂ (eChar_cs p a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    unfold eChar_cs
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : eChar_cs p (-a) * eChar_cs p a = 1 := by
    rw [← eChar_cs_add, neg_add_cancel, eChar_cs_zero]
  have hprod2 :
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * eChar_cs p a = 1 := by
    unfold eChar_cs
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_cs_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar_cs p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [eChar_cs_zero]
  · have hshift : eChar_cs p y * ∑ ξ : ZMod p, eChar_cs p (y * ξ) =
        ∑ ξ : ZMod p, eChar_cs p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_cs_add]; congr 1; change y + y * ξ = y * (1 + ξ); ring
    have hne : eChar_cs p y ≠ 1 := by
      intro h1
      rw [eChar_cs, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]; ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn1 : 1 ≤ n := by omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar_cs p y - 1) * ∑ ξ : ZMod p, eChar_cs p (y * ξ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_fourth_cs {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar_cs p ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar_cs p ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_cs_neg]
        have hmul : eChar_cs p (x * ξ) * eChar_cs p (-(y * ξ)) = eChar_cs p ((x - y) * ξ) := by
          rw [← eChar_cs_add]; congr 1; ring
        calc
          (g x : ℂ) * eChar_cs p (x * ξ) * ((g y : ℂ) * eChar_cs p (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (eChar_cs p (x * ξ) * eChar_cs p (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * eChar_cs p ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar_cs p (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul :
          eChar_cs p ((x - y) * ξ) * eChar_cs p ((u - v) * ξ) = eChar_cs p ((x - y + u - v) * ξ) := by
        rw [← eChar_cs_add]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * eChar_cs p ((x - y) * ξ) *
            ((g u : ℂ) * (g v : ℂ) * eChar_cs p ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (eChar_cs p ((x - y) * ξ) * eChar_cs p ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
              eChar_cs p ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar_cs p ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
            ∑ ξ : ZMod p, eChar_cs p ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_cs_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p,
        (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p,
        (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p,
        (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]; ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := fun h0 => hv (by linear_combination -h0)
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R2.H2 := by
  refine ⟨(1 / 8 : ℝ) ^ 32, 128, by positivity, ?_⟩
  intro p hp f α hf hα ξ hS
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let S : ℝ := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar_cs p (x * ξ h)‖ ^ 2
  let F (w lam : ZMod p) : ℂ := ∑ u : ZMod p, ((f u * f (u + w) : ℝ) : ℂ) * eChar_cs p (u * lam)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_eq : ((S : ℝ) : ℂ) = ∑ y : ZMod p, ∑ a : ZMod p,
      ((f y * f (y + a) : ℝ) : ℂ) *
        ∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h) := by
    dsimp [S]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    have hnorm : ∀ h : ZMod p,
        (‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar_cs p (x * ξ h)‖ : ℂ) ^ 2 =
        ∑ y : ZMod p, ∑ x : ZMod p,
          ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h) := by
      intro h
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      have hpre :
          ∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar_cs p (x * ξ h) *
              ∑ y : ZMod p, starRingEnd ℂ (((f y * f (y + h) : ℝ) : ℂ) * eChar_cs p (y * ξ h)) =
          ∑ x : ZMod p, ∑ y : ZMod p,
            ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_cs_neg]
        have hmul : eChar_cs p (x * ξ h) * eChar_cs p (-(y * ξ h)) = eChar_cs p ((x - y) * ξ h) := by
          rw [← eChar_cs_add]; congr 1; ring
        calc
          ((f x * f (x + h) : ℝ) : ℂ) * eChar_cs p (x * ξ h) *
              (((f y * f (y + h) : ℝ) : ℂ) * eChar_cs p (-(y * ξ h)))
              = ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) *
                  (eChar_cs p (x * ξ h) * eChar_cs p (-(y * ξ h))) := by push_cast; ring
          _ = ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h) := by
                rw [hmul]
      rw [hpre, Finset.sum_comm]
    simp_rw [hnorm]
    have hshift_x : ∀ h y : ZMod p,
        ∑ x : ZMod p, ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h) =
        ∑ a : ZMod p, ((f y * f (y + a) : ℝ) : ℂ) *
          (((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)) := by
      intro h y
      refine (Fintype.sum_equiv (Equiv.addLeft y)
        (fun a => ((f y * f (y + a) : ℝ) : ℂ) *
          (((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)))
        (fun x => ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h))
        fun a => ?_).symm
      change ((f y * f (y + a) : ℝ) : ℂ) *
          (((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)) =
        ((f (y + a) * f (y + a + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((y + a - y) * ξ h)
      have e1 : y + a - y = a := by ring
      rw [e1]
      push_cast
      ring
    have h1 : ∑ h : ZMod p, ∑ y : ZMod p, ∑ x : ZMod p,
          ((f x * f (x + h) * f y * f (y + h) : ℝ) : ℂ) * eChar_cs p ((x - y) * ξ h) =
        ∑ h : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p, ((f y * f (y + a) : ℝ) : ℂ) *
          (((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)) :=
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => hshift_x h y
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hCS1 : S ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖F (h₂ - h₁) (ξ h₁ - ξ h₂)‖ ^ 2 := by
    have hS_le : S ≤ ∑ y : ZMod p, ∑ a : ZMod p,
        ‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ := by
      have hSn : S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
      rw [hSn, hS_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hf2 : |f y * f (y + a)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
      exact mul_le_of_le_one_left (norm_nonneg _) hf2
    have hsq1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ y : ZMod p, ∑ a : ZMod p,
        ‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ ^ 2 := by
      have hS_le' : S ≤ ∑ q : ZMod p × ZMod p,
          ‖∑ h : ZMod p, ((f (q.1 + h) * f (q.1 + q.2 + h) : ℝ) : ℂ) * eChar_cs p (q.2 * ξ h)‖ := by
        rwa [Fintype.sum_prod_type]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
        (fun _ => (1 : ℝ))
        (fun q => ‖∑ h : ZMod p, ((f (q.1 + h) * f (q.1 + q.2 + h) : ℝ) : ℂ) * eChar_cs p (q.2 * ξ h)‖)
      have h1_le : S ^ 2 ≤
          (∑ q : ZMod p × ZMod p,
            ‖∑ h : ZMod p, ((f (q.1 + h) * f (q.1 + q.2 + h) : ℝ) : ℂ) * eChar_cs p (q.2 * ξ h)‖) ^ 2 := by
        simpa using pow_le_pow_left₀ hS_nn hS_le' 2
      have hcard : ∑ _q : ZMod p × ZMod p, (1 : ℝ) ^ 2 = (p : ℝ) ^ 2 := by simp; ring
      have h2_le := h1_le.trans (by simpa only [one_mul, hcard] using hcs)
      rwa [Fintype.sum_prod_type] at h2_le
    have hid : ∑ y : ZMod p, ∑ a : ZMod p,
          ‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ ^ 2 =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖F (h₂ - h₁) (ξ h₁ - ξ h₂)‖ ^ 2 := by
      have hC : ((∑ y : ZMod p, ∑ a : ZMod p,
            ‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ ^ 2 : ℝ) : ℂ) =
          ((∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖F (h₂ - h₁) (ξ h₁ - ξ h₂)‖ ^ 2 : ℝ) : ℂ) := by
        have hLHS : ∀ y a : ZMod p,
            ((‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ ^ 2 : ℝ) : ℂ) =
            ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) := by
          intro y a
          simp only [Complex.ofReal_pow]
          rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [map_mul, Complex.conj_ofReal, eChar_cs_neg]
          have hmul :
              eChar_cs p (a * ξ h₁) * eChar_cs p (-(a * ξ h₂)) = eChar_cs p (a * (ξ h₁ - ξ h₂)) := by
            rw [← eChar_cs_add]; congr 1; ring
          calc
            ((f (y + h₁) * f (y + a + h₁) : ℝ) : ℂ) * eChar_cs p (a * ξ h₁) *
                (((f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) * eChar_cs p (-(a * ξ h₂)))
                = ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                    (eChar_cs p (a * ξ h₁) * eChar_cs p (-(a * ξ h₂))) := by push_cast; ring
            _ = ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                  eChar_cs p (a * (ξ h₁ - ξ h₂)) := by rw [hmul]
        have hLHS_sum :
            ((∑ y : ZMod p, ∑ a : ZMod p,
              ‖∑ h : ZMod p, ((f (y + h) * f (y + a + h) : ℝ) : ℂ) * eChar_cs p (a * ξ h)‖ ^ 2 : ℝ) : ℂ) =
            ∑ y : ZMod p, ∑ a : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) := by
          simp only [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => hLHS y a
        rw [hLHS_sum]
        simp only [Complex.ofReal_sum, Complex.ofReal_pow]
        have hswap_outer :
            ∑ y : ZMod p, ∑ a : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) =
            ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p,
              ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) := by
          have hs_y : ∀ y : ZMod p,
              ∑ a : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
                ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                  eChar_cs p (a * (ξ h₁ - ξ h₂)) =
              ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ a : ZMod p,
                ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                  eChar_cs p (a * (ξ h₁ - ξ h₂)) := by
            intro y; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
          simp_rw [hs_y]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
        rw [hswap_outer]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have hreidx_y :
            ∑ y : ZMod p, ∑ a : ZMod p,
              ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) =
            ∑ v : ZMod p, ∑ u : ZMod p,
              ((f v * f (v + (h₂ - h₁)) * f u * f (u + (h₂ - h₁)) : ℝ) : ℂ) *
                eChar_cs p ((v - u) * (ξ h₁ - ξ h₂)) := by
          have ha_shift : ∀ y : ZMod p,
              ∑ a : ZMod p,
                ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                  eChar_cs p (a * (ξ h₁ - ξ h₂)) =
              ∑ v : ZMod p,
                ((f (y + h₁) * f v * f (y + h₁ + (h₂ - h₁)) * f (v + (h₂ - h₁)) : ℝ) : ℂ) *
                  eChar_cs p ((v - (y + h₁)) * (ξ h₁ - ξ h₂)) := by
            intro y
            refine Fintype.sum_equiv (Equiv.addLeft (y + h₁))
              (fun a => ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)))
              (fun v => ((f (y + h₁) * f v * f (y + h₁ + (h₂ - h₁)) * f (v + (h₂ - h₁)) : ℝ) : ℂ) *
                eChar_cs p ((v - (y + h₁)) * (ξ h₁ - ξ h₂)))
              fun a => ?_
            have e1 : y + a + h₁ = y + h₁ + a := by ring
            have e2 : y + h₂ = y + h₁ + (h₂ - h₁) := by ring
            have e3 : y + a + h₂ = y + h₁ + a + (h₂ - h₁) := by ring
            have e4 : y + h₁ + a - (y + h₁) = a := by ring
            change ((f (y + h₁) * f (y + a + h₁) * f (y + h₂) * f (y + a + h₂) : ℝ) : ℂ) *
                eChar_cs p (a * (ξ h₁ - ξ h₂)) =
              ((f (y + h₁) * f (y + h₁ + a) * f (y + h₁ + (h₂ - h₁)) *
                  f (y + h₁ + a + (h₂ - h₁)) : ℝ) : ℂ) *
                eChar_cs p ((y + h₁ + a - (y + h₁)) * (ξ h₁ - ξ h₂))
            rw [e1, e2, e3, e4]
          simp_rw [ha_shift]
          have hy_shift :
              ∑ y : ZMod p, ∑ v : ZMod p,
                ((f (y + h₁) * f v * f (y + h₁ + (h₂ - h₁)) * f (v + (h₂ - h₁)) : ℝ) : ℂ) *
                  eChar_cs p ((v - (y + h₁)) * (ξ h₁ - ξ h₂)) =
              ∑ u : ZMod p, ∑ v : ZMod p,
                ((f u * f v * f (u + (h₂ - h₁)) * f (v + (h₂ - h₁)) : ℝ) : ℂ) *
                  eChar_cs p ((v - u) * (ξ h₁ - ξ h₂)) :=
            Fintype.sum_equiv (Equiv.addRight h₁) _ _ fun _ => rfl
          rw [hy_shift, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          congr 1; push_cast; ring
        rw [hreidx_y, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_cs_neg]
        have hmul :
            eChar_cs p (v * (ξ h₁ - ξ h₂)) * eChar_cs p (-(u * (ξ h₁ - ξ h₂))) =
              eChar_cs p ((v - u) * (ξ h₁ - ξ h₂)) := by
          rw [← eChar_cs_add]; congr 1; ring
        calc
          ((f v * f (v + (h₂ - h₁)) * f u * f (u + (h₂ - h₁)) : ℝ) : ℂ) *
              eChar_cs p ((v - u) * (ξ h₁ - ξ h₂))
              = ((f v * f (v + (h₂ - h₁)) : ℝ) : ℂ) * ((f u * f (u + (h₂ - h₁)) : ℝ) : ℂ) *
                  (eChar_cs p (v * (ξ h₁ - ξ h₂)) * eChar_cs p (-(u * (ξ h₁ - ξ h₂)))) := by
                rw [hmul]; push_cast; ring
          _ = ((f v * f (v + (h₂ - h₁)) : ℝ) : ℂ) * eChar_cs p (v * (ξ h₁ - ξ h₂)) *
                (((f u * f (u + (h₂ - h₁)) : ℝ) : ℂ) * eChar_cs p (-(u * (ξ h₁ - ξ h₂)))) := by ring
      exact_mod_cast hC
    rw [← hid]
    exact hsq1
  let N (z : ZMod p × ZMod p) : ℕ :=
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun h => h.2 - h.1 = z.1 ∧ ξ h.1 - ξ h.2 = z.2)).card
  have hfib :
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖F (h₂ - h₁) (ξ h₁ - ξ h₂)‖ ^ 2 =
        ∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2 := by
    rw [(Fintype.sum_prod_type (fun h : ZMod p × ZMod p => ‖F (h.2 - h.1) (ξ h.1 - ξ h.2)‖ ^ 2)).symm]
    have hsplit := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (t := (Finset.univ : Finset (ZMod p × ZMod p)))
      (g := fun h : ZMod p × ZMod p => (h.2 - h.1, ξ h.1 - ξ h.2))
      (fun _ _ => Finset.mem_univ _)
      (fun h : ZMod p × ZMod p => ‖F (h.2 - h.1) (ξ h.1 - ξ h.2)‖ ^ 2)
    rw [← hsplit]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst :
        ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun h => (h.2 - h.1, ξ h.1 - ξ h.2) = z),
            ‖F (h.2 - h.1) (ξ h.1 - ξ h.2)‖ ^ 2 =
        ∑ _h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun h => h.2 - h.1 = z.1 ∧ ξ h.1 - ξ h.2 = z.2),
            ‖F z.1 z.2‖ ^ 2 := by
      have hfil :
          (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun h => (h.2 - h.1, ξ h.1 - ξ h.2) = z) =
          (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun h => h.2 - h.1 = z.1 ∧ ξ h.1 - ξ h.2 = z.2) := by
        ext h; simp [Prod.ext_iff]
      rw [hfil]
      refine Finset.sum_congr rfl fun h hh => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hh
      rw [h1, h2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hF4 : ∑ z : ZMod p × ZMod p, ‖F z.1 z.2‖ ^ 4 ≤ (p : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ w : ZMod p, ∑ lam : ZMod p, ‖F w lam‖ ^ 4 ≤ (p : ℝ) ^ 4 := by
      intro w
      let gw : ZMod p → ℝ := fun u => f u * f (u + w)
      have hgw1 : ∀ u, |gw u| ≤ 1 := fun u => by
        dsimp [gw]; rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
      have hp4 : ∑ lam : ZMod p, ‖F w lam‖ ^ 4 =
          (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            gw x * gw (x + h₁) * gw (x + h₂) * gw (x + h₁ + h₂) := parseval_fourth_cs gw
      rw [hp4]
      have hsum3 : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            gw x * gw (x + h₁) * gw (x + h₂) * gw (x + h₁ + h₂) ≤ (p : ℝ) ^ 3 := by
        calc ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              gw x * gw (x + h₁) * gw (x + h₂) * gw (x + h₁ + h₂)
            ≤ ∑ _x : ZMod p, ∑ _h₁ : ZMod p, ∑ _h₂ : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h₁ _ =>
                Finset.sum_le_sum fun h₂ _ => ?_
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul, abs_mul]
              exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hgw1 _) (abs_nonneg _) (hgw1 _))
                (abs_nonneg _) (hgw1 _)) (abs_nonneg _) (hgw1 _)
          _ = (p : ℝ) ^ 3 := by simp; ring
      exact (mul_le_mul_of_nonneg_left hsum3 hp_pos.le).trans_eq (by ring)
    calc ∑ w : ZMod p, ∑ lam : ZMod p, ‖F w lam‖ ^ 4
        ≤ ∑ _w : ZMod p, (p : ℝ) ^ 4 := Finset.sum_le_sum fun w _ => hw w
      _ = (p : ℝ) ^ 5 := by simp; ring
  let E_add : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)
  have hE_eq : ∑ z : ZMod p × ZMod p, (N z : ℝ) ^ 2 = (E_add.card : ℝ) := by
    have hNat : ∑ z : ZMod p × ZMod p, N z ^ 2 = E_add.card := by
      have hfibE := Finset.card_eq_sum_card_fiberwise
        (s := E_add) (t := (Finset.univ : Finset (ZMod p × ZMod p)))
        (f := fun q => (q.1 - q.2.2.1, ξ q.2.2.1 - ξ q.1))
        (fun _ _ => Finset.mem_univ _)
      rw [hfibE]
      refine Finset.sum_congr rfl fun z _ => ?_
      let fib (w : ZMod p × ZMod p) : Finset (ZMod p × ZMod p) :=
        (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun h => h.2 - h.1 = w.1 ∧ ξ h.1 - ξ h.2 = w.2)
      have hNsq : N z ^ 2 = (fib z ×ˢ fib z).card := by
        dsimp [N, fib]; rw [Finset.card_product, sq]
      rw [hNsq]
      refine Finset.card_bij (fun q _ => (q.1.2, q.2.1, q.1.1, q.2.2)) ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
        obtain ⟨_, hr1a, hr1b⟩ := Finset.mem_filter.mp hr1
        obtain ⟨_, hr2a, hr2b⟩ := Finset.mem_filter.mp hr2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · linear_combination hr1a - hr2a
        · linear_combination hr2b - hr1b
        · ext <;> [exact hr1a; exact hr1b]
      · intro r _ s _ hrs
        rcases r with ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩
        rcases s with ⟨⟨s1, s2⟩, ⟨s3, s4⟩⟩
        simp only [Prod.mk.injEq] at hrs ⊢
        tauto
      · intro q hq
        obtain ⟨hqE, hqz⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hqE
        have hqz1 : q.1 - q.2.2.1 = z.1 := congrArg Prod.fst hqz
        have hqz2 : ξ q.2.2.1 - ξ q.1 = z.2 := congrArg Prod.snd hqz
        refine ⟨((q.2.2.1, q.1), (q.2.1, q.2.2.2)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz1, hqz2⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · linear_combination -hq1 + hqz1
          · linear_combination hq2 + hqz2
        · ext <;> rfl
    exact_mod_cast hNat
  let η : ℝ := (α ^ 4 / 8) ^ 8
  have hη_nn : 0 ≤ η := by positivity
  have hS_ge : η * (p : ℝ) ^ 3 ≤ S := by
    have hS' : (p : ℝ) ^ 3 * η ≤ S := hS
    linarith
  have hM : η ^ 2 * (p : ℝ) ^ 4 ≤ ∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2 := by
    have hsq : (p : ℝ) ^ 2 * (η ^ 2 * (p : ℝ) ^ 4) ≤
        (p : ℝ) ^ 2 * ∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2 := by
      calc (p : ℝ) ^ 2 * (η ^ 2 * (p : ℝ) ^ 4)
          = (η * (p : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hS_ge 2
        _ ≤ (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖F (h₂ - h₁) (ξ h₁ - ξ h₂)‖ ^ 2 := hCS1
        _ = (p : ℝ) ^ 2 * ∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2 := by rw [hfib]
    exact le_of_mul_le_mul_left hsq (by positivity)
  have hCS2 : (∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2) ^ 2 ≤
      (E_add.card : ℝ) * (p : ℝ) ^ 5 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun z => (N z : ℝ)) (fun z => ‖F z.1 z.2‖ ^ 2)
    have h4 : ∑ z : ZMod p × ZMod p, (‖F z.1 z.2‖ ^ 2) ^ 2 = ∑ z : ZMod p × ZMod p, ‖F z.1 z.2‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hE_eq, h4] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hF4 (Nat.cast_nonneg _))
  have hfinal : (p : ℝ) ^ 5 * (η ^ 4 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 5 * (E_add.card : ℝ) := by
    calc (p : ℝ) ^ 5 * (η ^ 4 * (p : ℝ) ^ 3)
        = (η ^ 2 * (p : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ (∑ z : ZMod p × ZMod p, (N z : ℝ) * ‖F z.1 z.2‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM 2
      _ ≤ (E_add.card : ℝ) * (p : ℝ) ^ 5 := hCS2
      _ = (p : ℝ) ^ 5 * (E_add.card : ℝ) := by ring
  have hres := le_of_mul_le_mul_left hfinal (by positivity)
  calc (1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3 = η ^ 4 * (p : ℝ) ^ 3 := by dsimp [η]; ring
    _ ≤ (E_add.card : ℝ) := hres
