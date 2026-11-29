import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3

/-!
Gowers `U^3` non-uniformity for 4-AP-free subsets of `ZMod p`. A 3-step Cauchy-Schwarz
generalized von Neumann inequality bounds each linear form on pairwise distinct shifts
by `(p ^ 12 * U^3(f)) ^ (1 / 8)`, and telescoping the balanced indicator `1_E = f + α`
shows one linear form has magnitude at least `(α ^ 4 / 8) * p ^ 2`.
-/

open Finset

lemma gvn4_u3 {p : ℕ} [Fact p.Prime]
    (c₀ c₁ c₂ c₃ : ZMod p)
    (h10 : c₁ ≠ c₀) (h20 : c₂ ≠ c₀) (h30 : c₃ ≠ c₀)
    (h21 : c₂ ≠ c₁) (h31 : c₃ ≠ c₁) (h32 : c₃ ≠ c₂)
    (b₀ b₁ b₂ f : ZMod p → ℝ)
    (hb0 : ∀ x, |b₀ x| ≤ 1) (hb1 : ∀ x, |b₁ x| ≤ 1) (hb2 : ∀ x, |b₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      b₀ (x + c₀ * d) * b₁ (x + c₁ * d) * b₂ (x + c₂ * d) * f (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  let a₁ : ZMod p := c₁ - c₀
  let a₂ : ZMod p := c₂ - c₀
  let a₃ : ZMod p := c₃ - c₀
  have ha30 : a₃ ≠ 0 := sub_ne_zero.mpr h30
  have ha31 : a₃ - a₁ ≠ 0 := by
    dsimp [a₃, a₁]
    rw [sub_sub_sub_cancel_right]
    exact sub_ne_zero.mpr h31
  have ha32 : a₃ - a₂ ≠ 0 := by
    dsimp [a₃, a₂]
    rw [sub_sub_sub_cancel_right]
    exact sub_ne_zero.mpr h32
  let S₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    b₀ (x + c₀ * d) * b₁ (x + c₁ * d) * b₂ (x + c₂ * d) * f (x + c₃ * d)
  let I₁ (y : ZMod p) : ℝ := ∑ d : ZMod p, b₁ (y + a₁ * d) * b₂ (y + a₂ * d) * f (y + a₃ * d)
  have hS₀ : S₀ = ∑ y : ZMod p, b₀ y * I₁ y := by
    dsimp [S₀]
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        ∑ x : ZMod p, b₀ (x + c₀ * d) * b₁ (x + c₁ * d) * b₂ (x + c₂ * d) * f (x + c₃ * d) =
        ∑ y : ZMod p, b₀ y * (b₁ (y + a₁ * d) * b₂ (y + a₂ * d) * f (y + a₃ * d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c₀ * d)) _ _ fun x => ?_
      dsimp [a₁, a₂, a₃]
      have h1 : x + c₁ * d = (x + c₀ * d) + (c₁ - c₀) * d := by ring
      have h2 : x + c₂ * d = (x + c₀ * d) + (c₂ - c₀) * d := by ring
      have h3 : x + c₃ * d = (x + c₀ * d) + (c₃ - c₀) * d := by ring
      rw [h1, h2, h3]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  let T₁ : ℝ := ∑ y : ZMod p, I₁ y ^ 2
  have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb0_sq : ∑ y : ZMod p, b₀ y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, b₀ y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => by nlinarith [abs_le.mp (hb0 y)]
      _ = (p : ℝ) := by simp
  have hCS1 : S₀ ^ 2 ≤ (p : ℝ) * T₁ := by
    rw [hS₀]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b₀ I₁).trans
      (mul_le_mul_of_nonneg_right hb0_sq hT₁_nn)
  let B₂ (h₁ z : ZMod p) : ℝ := b₂ z * b₂ (z + a₂ * h₁)
  let F₁ (h₁ z : ZMod p) : ℝ := f z * f (z + a₃ * h₁)
  let I₂ (q : ZMod p × ZMod p) : ℝ :=
    ∑ d : ZMod p, B₂ q.1 (q.2 + (a₂ - a₁) * d) * F₁ q.1 (q.2 + (a₃ - a₁) * d)
  have hT₁_eq : T₁ = ∑ q : ZMod p × ZMod p, (b₁ q.2 * b₁ (q.2 + a₁ * q.1)) * I₂ q := by
    have hstep1 : ∀ y : ZMod p, I₁ y ^ 2 =
        ∑ d : ZMod p, ∑ h₁ : ZMod p,
          (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) := by
      intro y
      dsimp [I₁]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft d)
        (fun h₁ => (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)))
        (fun d' => (b₁ (y + a₁ * d) * b₂ (y + a₂ * d) * f (y + a₃ * d)) *
          (b₁ (y + a₁ * d') * b₂ (y + a₂ * d') * f (y + a₃ * d')))
        fun h₁ => ?_).symm
      change (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) =
        (b₁ (y + a₁ * d) * b₂ (y + a₂ * d) * f (y + a₃ * d)) *
          (b₁ (y + a₁ * (d + h₁)) * b₂ (y + a₂ * (d + h₁)) * f (y + a₃ * (d + h₁)))
      have e1 : y + a₁ * (d + h₁) = (y + a₁ * d) + a₁ * h₁ := by ring
      have e2 : y + a₂ * (d + h₁) = (y + a₂ * d) + a₂ * h₁ := by ring
      have e3 : y + a₃ * (d + h₁) = (y + a₃ * d) + a₃ * h₁ := by ring
      rw [e1, e2, e3]
      ring
    dsimp [T₁]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hcomm_yh : ∀ d : ZMod p,
        ∑ y : ZMod p, ∑ h₁ : ZMod p,
          (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) =
        ∑ h₁ : ZMod p, ∑ y : ZMod p,
          (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) :=
      fun _ => Finset.sum_comm
    simp_rw [hcomm_yh]
    rw [Finset.sum_comm]
    have hshift : ∀ h₁ d : ZMod p,
        ∑ y : ZMod p,
          (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) =
        ∑ u : ZMod p,
          (b₁ u * b₁ (u + a₁ * h₁)) * B₂ h₁ (u + (a₂ - a₁) * d) * F₁ h₁ (u + (a₃ - a₁) * d) := by
      intro h₁ d
      refine Fintype.sum_equiv (Equiv.addRight (a₁ * d))
        (fun y => (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)))
        (fun u => (b₁ u * b₁ (u + a₁ * h₁)) * B₂ h₁ (u + (a₂ - a₁) * d) * F₁ h₁ (u + (a₃ - a₁) * d))
        fun y => ?_
      change (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          (b₂ (y + a₂ * d) * b₂ ((y + a₂ * d) + a₂ * h₁)) *
          (f (y + a₃ * d) * f ((y + a₃ * d) + a₃ * h₁)) =
        (b₁ (y + a₁ * d) * b₁ ((y + a₁ * d) + a₁ * h₁)) *
          B₂ h₁ ((y + a₁ * d) + (a₂ - a₁) * d) * F₁ h₁ ((y + a₁ * d) + (a₃ - a₁) * d)
      dsimp [B₂, F₁]
      have e2 : y + a₂ * d = (y + a₁ * d) + (a₂ - a₁) * d := by ring
      have e3 : y + a₃ * d = (y + a₁ * d) + (a₃ - a₁) * d := by ring
      rw [e2, e3]
    simp_rw [hshift]
    have hswap : ∀ h₁ : ZMod p,
        ∑ d : ZMod p, ∑ u : ZMod p,
          (b₁ u * b₁ (u + a₁ * h₁)) * B₂ h₁ (u + (a₂ - a₁) * d) * F₁ h₁ (u + (a₃ - a₁) * d) =
        ∑ u : ZMod p, (b₁ u * b₁ (u + a₁ * h₁)) * I₂ (h₁, u) := by
      intro h₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [I₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hswap]
    exact (Fintype.sum_prod_type
      (fun q : ZMod p × ZMod p => (b₁ q.2 * b₁ (q.2 + a₁ * q.1)) * I₂ q)).symm
  let T₂ : ℝ := ∑ q : ZMod p × ZMod p, I₂ q ^ 2
  have hT₂_nn : 0 ≤ T₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb1_sq : ∑ q : ZMod p × ZMod p, (b₁ q.2 * b₁ (q.2 + a₁ * q.1)) ^ 2 ≤ (p : ℝ) ^ 2 := by
    calc ∑ q : ZMod p × ZMod p, (b₁ q.2 * b₁ (q.2 + a₁ * q.1)) ^ 2
        ≤ ∑ _q : ZMod p × ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hmul : |b₁ q.2 * b₁ (q.2 + a₁ * q.1)| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ (hb1 _) (abs_nonneg _) (hb1 _)
          nlinarith [abs_le.mp hmul]
      _ = (p : ℝ) ^ 2 := by simp; ring
  have hCS2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * T₂ := by
    rw [hT₁_eq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ I₂).trans
      (mul_le_mul_of_nonneg_right hb1_sq hT₂_nn)
  let I₃ (r : ZMod p × ZMod p × ZMod p) : ℝ :=
    ∑ d : ZMod p, F₁ r.1 (r.2.2 + (a₃ - a₂) * d) * F₁ r.1 (r.2.2 + (a₃ - a₂) * d + (a₃ - a₁) * r.2.1)
  have hT₂_eq : T₂ = ∑ r : ZMod p × ZMod p × ZMod p,
      (B₂ r.1 r.2.2 * B₂ r.1 (r.2.2 + (a₂ - a₁) * r.2.1)) * I₃ r := by
    have hstep2 : ∀ h₁ u : ZMod p, I₂ (h₁, u) ^ 2 =
        ∑ d : ZMod p, ∑ h₂ : ZMod p,
          (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
          (F₁ h₁ (u + (a₃ - a₁) * d) * F₁ h₁ ((u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂)) := by
      intro h₁ u
      dsimp [I₂]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft d)
        (fun h₂ => (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
          (F₁ h₁ (u + (a₃ - a₁) * d) * F₁ h₁ ((u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂)))
        (fun d' => (B₂ h₁ (u + (a₂ - a₁) * d) * F₁ h₁ (u + (a₃ - a₁) * d)) *
          (B₂ h₁ (u + (a₂ - a₁) * d') * F₁ h₁ (u + (a₃ - a₁) * d')))
        fun h₂ => ?_).symm
      change (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
          (F₁ h₁ (u + (a₃ - a₁) * d) * F₁ h₁ ((u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂)) =
        (B₂ h₁ (u + (a₂ - a₁) * d) * F₁ h₁ (u + (a₃ - a₁) * d)) *
          (B₂ h₁ (u + (a₂ - a₁) * (d + h₂)) * F₁ h₁ (u + (a₃ - a₁) * (d + h₂)))
      have e2 : u + (a₂ - a₁) * (d + h₂) = (u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂ := by ring
      have e3 : u + (a₃ - a₁) * (d + h₂) = (u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂ := by ring
      rw [e2, e3]
      ring
    dsimp [T₂]
    rw [Fintype.sum_prod_type]
    have hinner2 : ∀ h₁ : ZMod p, ∑ u : ZMod p, I₂ (h₁, u) ^ 2 =
        ∑ h₂ : ZMod p, ∑ v : ZMod p,
          (B₂ h₁ v * B₂ h₁ (v + (a₂ - a₁) * h₂)) * I₃ (h₁, h₂, v) := by
      intro h₁
      simp_rw [hstep2]
      rw [Finset.sum_comm]
      have hshift2 : ∀ d : ZMod p, ∑ u : ZMod p, ∑ h₂ : ZMod p,
          (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
          (F₁ h₁ (u + (a₃ - a₁) * d) * F₁ h₁ ((u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂)) =
          ∑ h₂ : ZMod p, ∑ v : ZMod p,
            (B₂ h₁ v * B₂ h₁ (v + (a₂ - a₁) * h₂)) *
            (F₁ h₁ (v + (a₃ - a₂) * d) * F₁ h₁ (v + (a₃ - a₂) * d + (a₃ - a₁) * h₂)) := by
        intro d
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        refine Fintype.sum_equiv (Equiv.addRight ((a₂ - a₁) * d))
          (fun u => (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
            (F₁ h₁ (u + (a₃ - a₁) * d) * F₁ h₁ ((u + (a₃ - a₁) * d) + (a₃ - a₁) * h₂)))
          (fun v => (B₂ h₁ v * B₂ h₁ (v + (a₂ - a₁) * h₂)) *
            (F₁ h₁ (v + (a₃ - a₂) * d) * F₁ h₁ (v + (a₃ - a₂) * d + (a₃ - a₁) * h₂)))
          fun u => ?_
        have e3 : u + (a₃ - a₁) * d = (u + (a₂ - a₁) * d) + (a₃ - a₂) * d := by ring
        change _ = (B₂ h₁ (u + (a₂ - a₁) * d) * B₂ h₁ ((u + (a₂ - a₁) * d) + (a₂ - a₁) * h₂)) *
          (F₁ h₁ ((u + (a₂ - a₁) * d) + (a₃ - a₂) * d) *
            F₁ h₁ ((u + (a₂ - a₁) * d) + (a₃ - a₂) * d + (a₃ - a₁) * h₂))
        rw [e3]
      simp_rw [hshift2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [I₃]
      rw [Finset.mul_sum]
    simp_rw [hinner2]
    have hs1 : ∀ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ v : ZMod p,
        (B₂ h₁ v * B₂ h₁ (v + (a₂ - a₁) * h₂)) * I₃ (h₁, h₂, v) =
        ∑ q : ZMod p × ZMod p, (B₂ h₁ q.2 * B₂ h₁ (q.2 + (a₂ - a₁) * q.1)) * I₃ (h₁, q.1, q.2) :=
      fun h₁ => (Fintype.sum_prod_type
        (fun q : ZMod p × ZMod p => (B₂ h₁ q.2 * B₂ h₁ (q.2 + (a₂ - a₁) * q.1)) * I₃ (h₁, q.1, q.2))).symm
    simp_rw [hs1]
    exact (Fintype.sum_prod_type
      (fun r : ZMod p × ZMod p × ZMod p => (B₂ r.1 r.2.2 * B₂ r.1 (r.2.2 + (a₂ - a₁) * r.2.1)) * I₃ r)).symm
  let T₃ : ℝ := ∑ r : ZMod p × ZMod p × ZMod p, I₃ r ^ 2
  have hT₃_nn : 0 ≤ T₃ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2_sq : ∑ r : ZMod p × ZMod p × ZMod p,
      (B₂ r.1 r.2.2 * B₂ r.1 (r.2.2 + (a₂ - a₁) * r.2.1)) ^ 2 ≤ (p : ℝ) ^ 3 := by
    calc ∑ r : ZMod p × ZMod p × ZMod p,
          (B₂ r.1 r.2.2 * B₂ r.1 (r.2.2 + (a₂ - a₁) * r.2.1)) ^ 2
        ≤ ∑ _r : ZMod p × ZMod p × ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hbB : ∀ h z, |B₂ h z| ≤ 1 := fun h z => by
            dsimp [B₂]; rw [abs_mul]; exact mul_le_one₀ (hb2 _) (abs_nonneg _) (hb2 _)
          have hmul : |B₂ r.1 r.2.2 * B₂ r.1 (r.2.2 + (a₂ - a₁) * r.2.1)| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ (hbB _ _) (abs_nonneg _) (hbB _ _)
          nlinarith [abs_le.mp hmul]
      _ = (p : ℝ) ^ 3 := by simp; ring
  have hCS3 : T₂ ^ 2 ≤ (p : ℝ) ^ 3 * T₃ := by
    rw [hT₂_eq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ I₃).trans
      (mul_le_mul_of_nonneg_right hb2_sq hT₃_nn)
  let U₃ : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT₃_eq : T₃ = (p : ℝ) * U₃ := by
    have hreidx : ∀ h₁ h₂ v : ZMod p,
        I₃ (h₁, h₂, v) = ∑ w : ZMod p, F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) := by
      intro h₁ h₂ v
      dsimp [I₃]
      exact Fintype.sum_equiv ((Equiv.mulLeft₀ (a₃ - a₂) ha32).trans (Equiv.addLeft v)) _ _ fun _ => rfl
    dsimp [T₃]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hreidx]
    have hv : ∀ h₁ h₂ : ZMod p,
        ∑ _v : ZMod p, (∑ w : ZMod p, F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂)) ^ 2 =
        (p : ℝ) * (∑ w : ZMod p, F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂)) ^ 2 := fun h₁ h₂ => by simp
    simp_rw [hv, ← Finset.mul_sum]
    congr 1
    have hsq_exp : ∀ h₁ h₂ : ZMod p,
        (∑ w : ZMod p, F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂)) ^ 2 =
        ∑ w : ZMod p, ∑ h₃ : ZMod p,
          F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) * F₁ h₁ (w + h₃) * F₁ h₁ (w + h₃ + (a₃ - a₁) * h₂) := by
      intro h₁ h₂
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft w)
        (fun h₃ => F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) * F₁ h₁ (w + h₃) *
          F₁ h₁ (w + h₃ + (a₃ - a₁) * h₂))
        (fun u => F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) * (F₁ h₁ u * F₁ h₁ (u + (a₃ - a₁) * h₂)))
        fun h₃ => by
          change F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) * F₁ h₁ (w + h₃) *
              F₁ h₁ (w + h₃ + (a₃ - a₁) * h₂) =
            F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) *
              (F₁ h₁ (w + h₃) * F₁ h₁ ((w + h₃) + (a₃ - a₁) * h₂))
          ring).symm
    calc
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, (∑ w : ZMod p, F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂)) ^ 2
          = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p, ∑ h₃ : ZMod p,
              F₁ h₁ w * F₁ h₁ (w + (a₃ - a₁) * h₂) * F₁ h₁ (w + h₃) * F₁ h₁ (w + h₃ + (a₃ - a₁) * h₂) := by
            simp_rw [hsq_exp]
      _ = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p, ∑ h₃ : ZMod p,
            f w * f (w + a₃ * h₁) * f (w + (a₃ - a₁) * h₂) * f (w + a₃ * h₁ + (a₃ - a₁) * h₂) *
            f (w + h₃) * f (w + a₃ * h₁ + h₃) * f (w + (a₃ - a₁) * h₂ + h₃) *
            f (w + a₃ * h₁ + (a₃ - a₁) * h₂ + h₃) := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun h₃ _ => ?_
          dsimp [F₁]
          have hA : w + (a₃ - a₁) * h₂ + a₃ * h₁ = w + a₃ * h₁ + (a₃ - a₁) * h₂ := by ring
          have hB : w + h₃ + a₃ * h₁ = w + a₃ * h₁ + h₃ := by ring
          have hC : w + h₃ + (a₃ - a₁) * h₂ = w + (a₃ - a₁) * h₂ + h₃ := by ring
          have hD : w + h₃ + (a₃ - a₁) * h₂ + a₃ * h₁ = w + a₃ * h₁ + (a₃ - a₁) * h₂ + h₃ := by ring
          rw [hD, hC, hB, hA]
          ring
      _ = ∑ h₁' : ZMod p, ∑ h₂' : ZMod p, ∑ w : ZMod p, ∑ h₃ : ZMod p,
            f w * f (w + h₁') * f (w + h₂') * f (w + h₁' + h₂') *
            f (w + h₃) * f (w + h₁' + h₃) * f (w + h₂' + h₃) * f (w + h₁' + h₂' + h₃) := by
          refine Fintype.sum_equiv (Equiv.mulLeft₀ a₃ ha30) _ _ fun h₁ => ?_
          exact Fintype.sum_equiv (Equiv.mulLeft₀ (a₃ - a₁) ha31) _ _ fun _ => rfl
      _ = U₃ := by
          dsimp [U₃]
          have hs : ∀ h₁ : ZMod p,
              ∑ h₂ : ZMod p, ∑ w : ZMod p, ∑ h₃ : ZMod p,
                f w * f (w + h₁) * f (w + h₂) * f (w + h₁ + h₂) *
                f (w + h₃) * f (w + h₁ + h₃) * f (w + h₂ + h₃) * f (w + h₁ + h₂ + h₃) =
              ∑ w : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
                f w * f (w + h₁) * f (w + h₂) * f (w + h₁ + h₂) *
                f (w + h₃) * f (w + h₁ + h₃) * f (w + h₂ + h₃) * f (w + h₁ + h₂ + h₃) :=
            fun _ => Finset.sum_comm
          simp_rw [hs]
          exact Finset.sum_comm
  have hS4 : S₀ ^ 4 ≤ (p : ℝ) ^ 4 * T₂ := by
    calc S₀ ^ 4 = (S₀ ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * T₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
      _ = (p : ℝ) ^ 2 * T₁ ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * T₂) :=
          mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
      _ = (p : ℝ) ^ 4 * T₂ := by ring
  have hS4_nn : 0 ≤ S₀ ^ 4 := by
    rw [show S₀ ^ 4 = (S₀ ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  calc S₀ ^ 8 = (S₀ ^ 4) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 := pow_le_pow_left₀ hS4_nn hS4 2
    _ = (p : ℝ) ^ 8 * T₂ ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 3 * T₃) :=
        mul_le_mul_of_nonneg_left hCS3 (by positivity)
    _ = (p : ℝ) ^ 12 * U₃ := by rw [hT₃_eq]; ring

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3.H1 := by
  intro p hp E hfree α f hdense
  have hp_prime : p.Prime := hp.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  have hp5 : 5 ≤ p := by
    by_contra! hp_lt
    have h1_ne_0 : (1 : ZMod p) ≠ 0 := by
      have h1lt : 1 < p := hp_prime.one_lt
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_one, ZMod.val_zero] at hval
      exact one_ne_zero hval
    have hE_lt : E.card < p := by
      by_contra! hge
      have hE_le : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
      have hEq : E = Finset.univ := Finset.eq_univ_of_card E (by rw [ZMod.card]; omega)
      apply hfree
      refine ⟨0, 1, h1_ne_0, fun i _ => ?_⟩
      rw [hEq]
      exact Finset.mem_univ _
    have hp_cases : p = 2 ∨ p = 3 := by
      have h2 : 2 ≤ p := hp_prime.two_le
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
      omega
    rcases hp_cases with rfl | rfl
    · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hα_half : α ≤ 1 / 2 := by
        dsimp [α]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; norm_num; linarith
      have hα3 : α ^ 3 * (2 : ℝ) ≤ 1 / 4 := by
        nlinarith [pow_le_pow_left₀ hα0 hα_half 3]
      norm_num at hdense; linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_23 : α ≤ 2 / 3 := by
        dsimp [α]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; norm_num; linarith
      have hα3 : α ^ 3 * (3 : ℝ) ≤ 8 / 9 := by
        nlinarith [pow_le_pow_left₀ hα0 hα_23 3]
      norm_num at hdense; linarith
  have hcast_ne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
    intro a b ha hb hab h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hab hval
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod p) ≠ 2 := fun h => hcast_ne 0 2 (by omega) (by omega) (by omega)
    (by push_cast; exact h)
  have h03 : (0 : ZMod p) ≠ 3 := fun h => hcast_ne 0 3 (by omega) (by omega) (by omega)
    (by push_cast; exact h)
  have h12 : (1 : ZMod p) ≠ 2 := fun h => hcast_ne 1 2 (by omega) (by omega) (by omega)
    (by push_cast; exact h)
  have h13 : (1 : ZMod p) ≠ 3 := fun h => hcast_ne 1 3 (by omega) (by omega) (by omega)
    (by push_cast; exact h)
  have h23 : (2 : ZMod p) ≠ 3 := fun h => hcast_ne 2 3 (by omega) (by omega) (by omega)
    (by push_cast; exact h)
  let g : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hα_abs : ∀ _ : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα0]; exact hα1
  have hsum_g : ∑ x : ZMod p, g x = α * (p : ℝ) := by
    dsimp [g, α]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    field_simp [hp_pos.ne']
  have h4ap : ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
      α * (p : ℝ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · rw [← hsum_g]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_zero, add_zero]
      dsimp [g]
      split_ifs <;> norm_num
    · intro d _ hd
      refine Finset.sum_eq_zero fun x _ => ?_
      by_contra hnz
      have hmem : ∀ z, g z ≠ 0 → z ∈ E := fun z hz => by
        dsimp [g] at hz; split_ifs at hz with h; exact h; exact (hz rfl).elim
      have hx0 : g x ≠ 0 := fun h0 => hnz (by simp [h0])
      have hx1 : g (x + d) ≠ 0 := fun h0 => hnz (by simp [h0])
      have hx2 : g (x + 2 * d) ≠ 0 := fun h0 => hnz (by simp [h0])
      have hx3 : g (x + 3 * d) ≠ 0 := fun h0 => hnz (by simp [h0])
      apply hfree
      refine ⟨x, d, hd, fun i hi => ?_⟩
      rcases i with _ | _ | _ | _ | i
      · simpa using hmem _ hx0
      · simpa using hmem _ hx1
      · simpa using hmem _ hx2
      · simpa using hmem _ hx3
      · omega
    · intro hz; exact (hz (Finset.mem_univ 0)).elim
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, f x * g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, α * f (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * g (x + 3 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d)
  have htel : α * (p : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = T₀ + T₁ + T₂ + T₃ := by
    have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 4 = α ^ 4 * (p : ℝ) ^ 2 := by simp; ring
    have h4ap' : ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) =
        α * (p : ℝ) := by
      simpa only [one_mul] using h4ap
    rw [← h4ap', ← hconst]
    dsimp [T₀, T₁, T₂, T₃]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    have hg_eq : ∀ z, g z = f z + α := fun z => by dsimp [g, f]; ring
    rw [hg_eq x, hg_eq (x + 1 * d), hg_eq (x + 2 * d), hg_eq (x + 3 * d)]
    ring
  have hbound : (α ^ 4 / 2) * (p : ℝ) ^ 2 ≤ |T₀| + |T₁| + |T₂| + |T₃| := by
    have h2_le : α * (p : ℝ) ≤ (α ^ 4 / 2) * (p : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hdense hα0]
    have hsum_neg : (α ^ 4 / 2) * (p : ℝ) ^ 2 ≤ -(T₀ + T₁ + T₂ + T₃) := by linarith
    have htri : -(T₀ + T₁ + T₂ + T₃) ≤ |T₀| + |T₁| + |T₂| + |T₃| := by
      linarith [neg_le_abs T₀, neg_le_abs T₁, neg_le_abs T₂, neg_le_abs T₃]
    exact hsum_neg.trans htri
  have hcases : (α ^ 4 / 8) * (p : ℝ) ^ 2 ≤ |T₀| ∨ (α ^ 4 / 8) * (p : ℝ) ^ 2 ≤ |T₁| ∨
      (α ^ 4 / 8) * (p : ℝ) ^ 2 ≤ |T₂| ∨ (α ^ 4 / 8) * (p : ℝ) ^ 2 ≤ |T₃| := by
    by_contra! h
    linarith
  let U₃ : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hpow_elim : ∀ T : ℝ, (α ^ 4 / 8) * (p : ℝ) ^ 2 ≤ |T| → T ^ 8 ≤ (p : ℝ) ^ 12 * U₃ →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤ U₃ := by
    intro T hT hU
    have hT8 : (p : ℝ) ^ 16 * (α ^ 4 / 8) ^ 8 ≤ T ^ 8 := by
      have h1 : ((α ^ 4 / 8) * (p : ℝ) ^ 2) ^ 8 ≤ |T| ^ 8 :=
        pow_le_pow_left₀ (by positivity) hT 8
      have h2 : |T| ^ 8 = T ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
      calc (p : ℝ) ^ 16 * (α ^ 4 / 8) ^ 8 = ((α ^ 4 / 8) * (p : ℝ) ^ 2) ^ 8 := by ring
        _ ≤ |T| ^ 8 := h1
        _ = T ^ 8 := h2
    have h12 : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * U₃ := by
      calc (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
          = (p : ℝ) ^ 16 * (α ^ 4 / 8) ^ 8 := by ring
        _ ≤ T ^ 8 := hT8
        _ ≤ (p : ℝ) ^ 12 * U₃ := hU
    exact le_of_mul_le_mul_left h12 (by positivity)
  rcases hcases with h | h | h | h
  · refine hpow_elim T₀ h ?_
    have hT₀_eq : T₀ = ∑ x : ZMod p, ∑ d : ZMod p,
        g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 0 * d) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by
        simp only [zero_mul, add_zero]; ring
    rw [hT₀_eq]
    exact gvn4_u3 1 2 3 0 h12.symm h13.symm h01 h23.symm h02 h03 g g g f hg1 hg1 hg1
  · refine hpow_elim T₁ h ?_
    have hT₁_eq : T₁ = ∑ x : ZMod p, ∑ d : ZMod p,
        (fun _ => α) (x + 0 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 1 * d) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hT₁_eq]
    exact gvn4_u3 0 2 3 1 h02.symm h03.symm h01.symm h23.symm h12 h13 (fun _ => α) g g f hα_abs hg1 hg1
  · refine hpow_elim T₂ h ?_
    have hT₂_eq : T₂ = ∑ x : ZMod p, ∑ d : ZMod p,
        (fun _ => α) (x + 0 * d) * (fun _ => α) (x + 1 * d) * g (x + 3 * d) * f (x + 2 * d) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hT₂_eq]
    exact gvn4_u3 0 1 3 2 h01.symm h03.symm h02.symm h13.symm h12.symm h23
      (fun _ => α) (fun _ => α) g f hα_abs hα_abs hg1
  · refine hpow_elim T₃ h ?_
    have hT₃_eq : T₃ = ∑ x : ZMod p, ∑ d : ZMod p,
        (fun _ => α) (x + 0 * d) * (fun _ => α) (x + 1 * d) * (fun _ => α) (x + 2 * d) * f (x + 3 * d) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hT₃_eq]
    exact gvn4_u3 0 1 2 3 h01.symm h02.symm h03.symm h12.symm h13.symm h23.symm
      (fun _ => α) (fun _ => α) (fun _ => α) f hα_abs hα_abs hα_abs
