import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

/-!
# Proof of `Irrational.irrational_e_plus_pi.R1.H1`

If a real number admits arbitrarily small positive integer linear forms `|q * x - p| < (n + 1)⁻¹`
with `p : ℤ` and `q : ℕ`, then it is irrational. Assuming `Real.exp 1 + Real.pi = r` for some
`r : ℚ` with denominator `r.den ≥ 1`, any nonzero value of `|q * r - p| = |q * r.num - p * r.den| / r.den`
is at least `1 / r.den`, contradicting `0 < |q * r - p| < (r.den + 1)⁻¹`.
-/

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro happrox
  rw [Irrational]
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := happrox r.den
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hrx : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [← hr, hrx] at hpos hlt
  let m : ℤ := (q : ℤ) * r.num - p * (r.den : ℤ)
  have hform : (q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (p : ℝ) = (m : ℝ) / (r.den : ℝ) := by
    dsimp [m]
    push_cast
    field_simp [hden_pos.ne']
  rw [hform, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hm_abs_pos : (0 : ℝ) < |(m : ℝ)| := (div_pos_iff_of_pos_right hden_pos).mp hpos
  have hm_ne : m ≠ 0 := by
    intro hm0
    simp [hm0] at hm_abs_pos
  have hm_ge_one_int : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
  have hm_ge_one : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_ge_one_int
  have hge : ((r.den : ℝ))⁻¹ ≤ |(m : ℝ)| / (r.den : ℝ) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hm_ge_one hden_pos.le
  have hinv_lt : ((r.den : ℝ) + 1)⁻¹ < ((r.den : ℝ))⁻¹ :=
    inv_strictAnti₀ hden_pos (by linarith)
  linarith
