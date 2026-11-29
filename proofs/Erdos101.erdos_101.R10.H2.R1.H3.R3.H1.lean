import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3

/-!
# Stereographic dictionary on the punctured unit sphere `S² \ {N}`

1. Injectivity: if `u, v ∈ S² \ {N}` have the same stereographic coordinates
   `(x, y) = (u 0 / (1 - u 2), u 1 / (1 - u 2))`, then `u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2` gives
   `(x ^ 2 + y ^ 2 + 1) * u 2 = x ^ 2 + y ^ 2 - 1` and likewise for `v 2`. Since
   `x ^ 2 + y ^ 2 + 1 > 0`, `u 2 = v 2`, hence `u 0 = v 0` and `u 1 = v 1`.
2. Incidence transfer: dividing `n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0` by `1 - u 2 > 0`
   gives `n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 = 0`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1 := by
  constructor
  · intro u v hu hu2 hv hv2 hx hy
    have hdu : 1 - u 2 ≠ 0 := by linarith
    have hdv : 1 - v 2 ≠ 0 := by linarith
    set x : ℝ := u 0 / (1 - u 2)
    set y : ℝ := u 1 / (1 - u 2)
    have hu0 : u 0 = x * (1 - u 2) := (div_eq_iff hdu).mp rfl
    have hu1 : u 1 = y * (1 - u 2) := (div_eq_iff hdu).mp rfl
    have hv0 : v 0 = x * (1 - v 2) := (div_eq_iff hdv).mp hx.symm
    have hv1 : v 1 = y * (1 - v 2) := (div_eq_iff hdv).mp hy.symm
    have hEqU : (1 - u 2) * ((x ^ 2 + y ^ 2 + 1) * u 2 - (x ^ 2 + y ^ 2 - 1)) = 0 := by
      rw [hu0, hu1] at hu
      linear_combination -hu
    have hEqV : (1 - v 2) * ((x ^ 2 + y ^ 2 + 1) * v 2 - (x ^ 2 + y ^ 2 - 1)) = 0 := by
      rw [hv0, hv1] at hv
      linear_combination -hv
    have hU2 : (x ^ 2 + y ^ 2 + 1) * u 2 = x ^ 2 + y ^ 2 - 1 := by
      have := (mul_eq_zero.mp hEqU).resolve_left hdu
      linarith
    have hV2 : (x ^ 2 + y ^ 2 + 1) * v 2 = x ^ 2 + y ^ 2 - 1 := by
      have := (mul_eq_zero.mp hEqV).resolve_left hdv
      linarith
    have hden : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
    have huv2 : u 2 = v 2 := mul_left_cancel₀ hden (hU2.trans hV2.symm)
    have huv0 : u 0 = v 0 := by rw [hu0, hv0, huv2]
    have huv1 : u 1 = v 1 := by rw [hu1, hv1, huv2]
    ext i
    fin_cases i
    · exact huv0
    · exact huv1
    · exact huv2
  · intro u n hu2
    have hdu : 1 - u 2 ≠ 0 := by linarith
    constructor
    · intro h
      field_simp [hdu]
      linarith
    · intro h
      field_simp [hdu] at h
      linarith
