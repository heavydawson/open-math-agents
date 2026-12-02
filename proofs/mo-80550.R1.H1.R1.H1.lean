import OMAReductions.R_mo_80550_R1_H1_R1
import Mathlib

/-!
# Resolution of `mo-80550.R1.H1.R1.H1` (widths `13 ≤ w ≤ 100`)

Suppose `P t * (s + r + 1)^w = P s * (t + i + 1)^w` with `12 < w ≤ 100`, `0 < i < r`,
`i + 1 + r = w`, `P t < (t + i + 1)^w`, `(r - i) * t + w < (i + 1)^2`, and
`((t + i + 1)^w - P t) * (s + r + 1) ≤ w * r * (t + i + 1)^w`.
1. Strict monotonicity of `s ↦ P s / (s + r + 1)^w` yields `t + i + 1 < s + r + 1`.
2. Let `g = gcd (s + r + 1) (t + i + 1)` and `b = (s + r + 1) / g ≥ 2`. Any prime `p ∣ b`
   has `w ≤ v_p(P s) - v_p(w!)`, forcing `p^w ∣ (s + k₀ + 1)` for some `k₀ < w`, hence `2^w ≤ s + w`.
3. Unimodality of `t ↦ P t / (t + i + 1)^w` (increasing then decreasing towards `1`) implies that
   for each `(w, i)`, `P t / (t + i + 1)^w < 1` occurs only on `0 ≤ t ≤ tMax w i` where it attains
   its maximum at `tMax w i`, while remaining `≥ 1` at `tMax w i + 1` and all larger `t`.
4. A paired fixed-point verifier (`B = 10^12`) certifies `P 0 ≥ (iMin w + 1)^w` and, for every
   `iMin w < i ≤ (w - 2) / 2`, certifies `P (m + 1) ≥ (m + 1 + i + 1)^w` and an upper bound
   `H = fpHi w i m < B` satisfying `w * r * B < (B - H) * (2^w - w + r + 1)`, contradiction.
-/

open Finset Filter Set
open scoped Topology

section OMA_mo_80550_R1_H1_R1_H1

def mo_P (w z : ℕ) : ℕ := ∏ k ∈ Finset.range w, (z + k + 1)

theorem mo_P_pos (w z : ℕ) : 0 < mo_P w z := by
  unfold mo_P
  exact Finset.prod_pos (fun k _ => Nat.succ_pos _)

theorem mo_P_succ (w z : ℕ) : mo_P w (z + 1) * (z + 1) = mo_P w z * (z + w + 1) := by
  unfold mo_P
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : z + 1 + n + 1 = z + (n + 1) + 1 := by omega
    have h2 : z + n + 1 = z + 1 + n := by omega
    calc (∏ k ∈ Finset.range n, (z + 1 + k + 1)) * (z + 1 + n + 1) * (z + 1)
        = ((∏ k ∈ Finset.range n, (z + 1 + k + 1)) * (z + 1)) * (z + (n + 1) + 1) := by rw [h1]; ring
    _ = ((∏ k ∈ Finset.range n, (z + k + 1)) * (z + n + 1)) * (z + (n + 1) + 1) := by rw [ih]
    _ = (∏ k ∈ Finset.range n, (z + k + 1)) * (z + n + 1) * (z + (n + 1) + 1) := by ring

theorem mo_P_eq_factorial_mul_choose (w z : ℕ) : mo_P w z = w.factorial * (z + w).choose w := by
  have h1 : mo_P w z * z.factorial = (z + w).factorial := by
    unfold mo_P
    induction w with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, show z + (n + 1) = (z + n) + 1 by omega, Nat.factorial_succ]
      calc (∏ k ∈ Finset.range n, (z + k + 1)) * (z + n + 1) * z.factorial
          = (z + n + 1) * ((∏ k ∈ Finset.range n, (z + k + 1)) * z.factorial) := by ring
      _ = (z + n + 1) * (z + n).factorial := by rw [ih]
  have h2 := Nat.choose_mul_factorial_mul_factorial (show w ≤ z + w by omega)
  rw [Nat.add_sub_cancel_right] at h2
  have h3 : mo_P w z * z.factorial = (w.factorial * (z + w).choose w) * z.factorial := by
    rw [h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos z) h3

theorem mo_factorial_dvd_P (w z : ℕ) : w.factorial ∣ mo_P w z := by
  rw [mo_P_eq_factorial_mul_choose]
  exact dvd_mul_right _ _

theorem mo_tendsto_log_sub (a b : ℝ) :
    Filter.Tendsto (fun x : ℝ => Real.log (x + a) - Real.log (x + b)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log (1 + (a - b) / (x + b))) Filter.atTop (nhds (Real.log 1)) := by
    have hcont : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log (by norm_num)
    have hlim : Filter.Tendsto (fun x : ℝ => 1 + (a - b) / (x + b)) Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right Filter.atTop b Filter.tendsto_id)
    rw [add_zero] at hlim
    exact hcont.tendsto.comp hlim
  rw [Real.log_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max (-a) (-b) + 1)] with x hx
  have ha : 0 < x + a := by linarith [le_max_left (-a) (-b)]
  have hb : 0 < x + b := by linarith [le_max_right (-a) (-b)]
  rw [← Real.log_div ha.ne' hb.ne']
  congr 1
  field_simp [hb.ne']
  ring

theorem mo_step_pos (w i r : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r) (s : ℕ) :
    (s + 1) * (s + r + 2) ^ w < (s + w + 1) * (s + r + 1) ^ w := by
  have hwi : 0 < w := by omega
  let g : ℝ → ℝ := fun x => Real.log (x + (i : ℝ) + 1) - Real.log (x - (r : ℝ)) - (w : ℝ) * Real.log (x + 1) + (w : ℝ) * Real.log x
  let g' : ℝ → ℝ := fun x => 1 / (x + (i : ℝ) + 1) - 1 / (x - (r : ℝ)) - (w : ℝ) / (x + 1) + (w : ℝ) / x
  have hderiv : ∀ x ∈ Set.Ioi (r : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hxr : (r : ℝ) < x := hx
    have hx0 : 0 < x := by linarith [show (0 : ℝ) ≤ r by positivity]
    have h1 : x + (i : ℝ) + 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ i by positivity]
    have h2 : x - (r : ℝ) ≠ 0 := by linarith
    have h3 : x + 1 ≠ 0 := by linarith
    have h4 : x ≠ 0 := hx0.ne'
    have d1 : HasDerivAt (fun y : ℝ => Real.log (y + (i : ℝ) + 1)) (1 / (x + (i : ℝ) + 1)) x := by
      simpa [one_div, add_assoc] using ((hasDerivAt_id x).add_const ((i : ℝ) + 1)).log (by simpa [id, add_assoc] using h1)
    have d2 : HasDerivAt (fun y : ℝ => Real.log (y - (r : ℝ))) (1 / (x - (r : ℝ))) x := by
      simpa [one_div] using ((hasDerivAt_id x).sub_const (r : ℝ)).log (by simpa [id] using h2)
    have d3 : HasDerivAt (fun y : ℝ => (w : ℝ) * Real.log (y + 1)) ((w : ℝ) / (x + 1)) x := by
      simpa [← div_eq_mul_inv] using ((hasDerivAt_id x).add_const (1 : ℝ)).log (by simpa [id] using h3) |>.const_mul (w : ℝ)
    have d4 : HasDerivAt (fun y : ℝ => (w : ℝ) * Real.log y) ((w : ℝ) / x) x := by
      simpa [← div_eq_mul_inv] using (hasDerivAt_id x).log (by simpa [id] using h4) |>.const_mul (w : ℝ)
    exact ((d1.sub d2).sub d3).add d4
  have hanti : StrictAntiOn g (Set.Ioi (r : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (r : ℝ)) ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      rw [(hderiv x hx).deriv]
      dsimp [g']
      have hxr : (r : ℝ) < x := hx
      have hx0 : 0 < x := by linarith [show (0 : ℝ) ≤ r by positivity]
      have h1 : 0 < x + (i : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ i by positivity]
      have h2 : 0 < x - (r : ℝ) := by linarith
      have h3 : 0 < x + 1 := by linarith
      have hwR : (w : ℝ) = (i : ℝ) + 1 + (r : ℝ) := by exact_mod_cast hw.symm
      have heq : 1 / (x + (i : ℝ) + 1) - 1 / (x - (r : ℝ)) - (w : ℝ) / (x + 1) + (w : ℝ) / x =
          ((w : ℝ) * (((i : ℝ) - (r : ℝ)) * x - (r : ℝ) * ((i : ℝ) + 1))) /
            ((x + (i : ℝ) + 1) * (x - (r : ℝ)) * (x + 1) * x) := by
        field_simp [h1.ne', h2.ne', h3.ne', hx0.ne']
        rw [hwR]
        ring
      rw [heq]
      apply div_neg_of_neg_of_pos
      · have hw_pos : (0 : ℝ) < w := by exact_mod_cast hwi
        have hir_lt : (i : ℝ) < r := by exact_mod_cast hir
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast (lt_trans hi hir)
        have hri_pos : (0 : ℝ) < (r : ℝ) * ((i : ℝ) + 1) := by positivity
        have hterm : ((i : ℝ) - (r : ℝ)) * x < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hir_lt) hx0
        exact mul_neg_of_pos_of_neg hw_pos (by linarith)
      · positivity
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have t1 := mo_tendsto_log_sub ((i : ℝ) + 1) (-(r : ℝ))
    have t2 := (mo_tendsto_log_sub (1 : ℝ) (0 : ℝ)).const_mul (-(w : ℝ))
    rw [mul_zero] at t2
    have tsum := t1.add t2
    rw [add_zero] at tsum
    refine tsum.congr' ?_
    filter_upwards with x
    simp only [g, add_zero, ← sub_eq_add_neg, ← add_assoc]
    ring
  have hpos : ∀ x ∈ Set.Ioi (r : ℝ), 0 < g x := by
    intro x hx
    by_contra! hle
    have hx1 : x + 1 ∈ Set.Ioi (r : ℝ) := by change (r : ℝ) < x + 1; linarith [show (r : ℝ) < x from hx]
    have hlt1 : g (x + 1) < g x := hanti hx hx1 (by linarith)
    have hle1 : 0 ≤ g (x + 1) := by
      apply le_of_tendsto htend
      filter_upwards [Filter.eventually_ge_atTop (x + 1)] with y hy
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact le_rfl
      · exact (hanti hx1 (by change (r : ℝ) < y; linarith [show (r : ℝ) < x + 1 from hx1]) hlt).le
    linarith
  have hx_mem : ((s : ℝ) + (r : ℝ) + 1) ∈ Set.Ioi (r : ℝ) := by change (r : ℝ) < (s : ℝ) + (r : ℝ) + 1; linarith [show (0 : ℝ) ≤ s by positivity]
  have hgx := hpos _ hx_mem
  dsimp [g] at hgx
  have hwR : (w : ℝ) = (i : ℝ) + 1 + (r : ℝ) := by exact_mod_cast hw.symm
  have he1 : (s : ℝ) + (r : ℝ) + 1 + (i : ℝ) + 1 = (s : ℝ) + (w : ℝ) + 1 := by rw [hwR]; ring
  have he2 : (s : ℝ) + (r : ℝ) + 1 - (r : ℝ) = (s : ℝ) + 1 := by ring
  have he3 : (s : ℝ) + (r : ℝ) + 1 + 1 = (s : ℝ) + (r : ℝ) + 2 := by ring
  rw [he1, he2, he3] at hgx
  have hp1 : (0 : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 2) ^ w := by positivity
  have hp2 : (0 : ℝ) < ((s : ℝ) + (w : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 1) ^ w := by positivity
  have hlog1 : Real.log (((s : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 2) ^ w) =
      Real.log ((s : ℝ) + 1) + (w : ℝ) * Real.log ((s : ℝ) + (r : ℝ) + 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2 : Real.log (((s : ℝ) + (w : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 1) ^ w) =
      Real.log ((s : ℝ) + (w : ℝ) + 1) + (w : ℝ) * Real.log ((s : ℝ) + (r : ℝ) + 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog_lt : Real.log (((s : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 2) ^ w) <
      Real.log (((s : ℝ) + (w : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 1) ^ w) := by
    linarith
  have hr_lt : ((s : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 2) ^ w <
      ((s : ℝ) + (w : ℝ) + 1) * ((s : ℝ) + (r : ℝ) + 1) ^ w := (Real.log_lt_log_iff hp1 hp2).mp hlog_lt
  exact_mod_cast hr_lt

theorem mo_ratio_s_step (w i r : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r) (s : ℕ) :
    mo_P w s * (s + r + 2) ^ w < mo_P w (s + 1) * (s + r + 1) ^ w := by
  have hs1 : 0 < s + 1 := Nat.succ_pos s
  have hstep := mo_step_pos w i r hw hi hir s
  have hmul : (mo_P w s * (s + r + 2) ^ w) * (s + 1) < (mo_P w (s + 1) * (s + r + 1) ^ w) * (s + 1) := by
    calc (mo_P w s * (s + r + 2) ^ w) * (s + 1)
        = mo_P w s * ((s + 1) * (s + r + 2) ^ w) := by ring
    _ < mo_P w s * ((s + w + 1) * (s + r + 1) ^ w) := Nat.mul_lt_mul_of_pos_left hstep (mo_P_pos w s)
    _ = (mo_P w s * (s + w + 1)) * (s + r + 1) ^ w := by ring
    _ = (mo_P w (s + 1) * (s + 1)) * (s + r + 1) ^ w := by rw [← mo_P_succ]
    _ = (mo_P w (s + 1) * (s + r + 1) ^ w) * (s + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem mo_ratio_s_mono (w i r : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    mo_P w s₁ * (s₂ + r + 1) ^ w ≤ mo_P w s₂ * (s₁ + r + 1) ^ w := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := (mo_ratio_s_step w i r hw hi hir m).le
    have hm_pos : 0 < (m + r + 1) ^ w := Nat.pow_pos (by omega)
    have h1 : mo_P w s₁ * (m + 1 + r + 1) ^ w * (m + r + 1) ^ w ≤
        mo_P w (m + 1) * (s₁ + r + 1) ^ w * (m + r + 1) ^ w := by
      calc mo_P w s₁ * (m + 1 + r + 1) ^ w * (m + r + 1) ^ w
          = (mo_P w s₁ * (m + r + 1) ^ w) * (m + r + 2) ^ w := by rw [show m + 1 + r + 1 = m + r + 2 by omega]; ring
      _ ≤ (mo_P w m * (s₁ + r + 1) ^ w) * (m + r + 2) ^ w := Nat.mul_le_mul_right _ ih
      _ = (mo_P w m * (m + r + 2) ^ w) * (s₁ + r + 1) ^ w := by ring
      _ ≤ (mo_P w (m + 1) * (m + r + 1) ^ w) * (s₁ + r + 1) ^ w := Nat.mul_le_mul_right _ hstep
      _ = mo_P w (m + 1) * (s₁ + r + 1) ^ w * (m + r + 1) ^ w := by ring
    exact Nat.le_of_mul_le_mul_right h1 hm_pos

theorem mo_lt_s_of_eq (w i r t s : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    (heq : mo_P w t * (s + r + 1) ^ w = mo_P w s * (t + i + 1) ^ w) : t + i + 1 < s + r + 1 := by
  have hwi : 0 < w := by omega
  have hts : t < s := by
    by_contra! hst
    have hm := mo_ratio_s_mono w i r hw hi hir hst
    rw [heq] at hm
    have hle := Nat.le_of_mul_le_mul_left hm (mo_P_pos w s)
    have hlt_base : t + i + 1 < t + r + 1 := by omega
    have hpow := Nat.pow_lt_pow_left hlt_base hwi.ne'
    omega
  omega

theorem mo_prod_range_sub (n : ℕ) : ∏ k ∈ Finset.range n, (n - k) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
    have hcong : ∏ k ∈ Finset.range m, (m + 1 - (k + 1)) = ∏ k ∈ Finset.range m, (m - k) := by
      refine Finset.prod_congr rfl (fun k _ => by omega)
    rw [hcong, ih, mul_comm]

theorem mo_val_P_upper (w s p : ℕ) (hw : 0 < w) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m ≤ s + w ∧ (mo_P w s).factorization p ≤ m.factorization p + w.factorial.factorization p := by
  have hne : (Finset.range w).Nonempty := Finset.nonempty_range_iff.mpr hw.ne'
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range w) (fun k => (s + k + 1).factorization p) hne
  have hk₀_lt : k₀ < w := Finset.mem_range.mp hk₀_mem
  refine ⟨s + k₀ + 1, Nat.succ_pos _, by omega, ?_⟩
  have hP_fac : (mo_P w s).factorization p = ∑ k ∈ Finset.range w, (s + k + 1).factorization p := by
    unfold mo_P
    rw [Nat.factorization_prod (fun k _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply]
  have hsplit : ∑ k ∈ Finset.range w, (s + k + 1).factorization p =
      (s + k₀ + 1).factorization p +
      (∑ k ∈ Finset.range k₀, (s + k + 1).factorization p) +
      (∑ j ∈ Finset.range (w - 1 - k₀), (s + (k₀ + 1 + j) + 1).factorization p) := by
    have hpart := Finset.sum_range_add (fun k => (s + k + 1).factorization p) (k₀ + 1) (w - 1 - k₀)
    rw [show k₀ + 1 + (w - 1 - k₀) = w by omega] at hpart
    rw [hpart, Finset.sum_range_succ]
    ring
  rw [hP_fac, hsplit]
  have hleft : ∑ k ∈ Finset.range k₀, (s + k + 1).factorization p ≤ k₀.factorial.factorization p := by
    have hterm : ∀ k ∈ Finset.range k₀, (s + k + 1).factorization p ≤ (k₀ - k).factorization p := by
      intro k hk
      have hk_lt : k < k₀ := Finset.mem_range.mp hk
      have hkm : k ∈ Finset.range w := Finset.mem_range.mpr (by omega)
      have hle_max := hk₀_max k hkm
      set e := (s + k + 1).factorization p
      have hd1 : p ^ e ∣ s + k + 1 := Nat.ordProj_dvd _ p
      have hd2 : p ^ e ∣ s + k₀ + 1 := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hle_max
      have hd_sub : p ^ e ∣ (s + k₀ + 1) - (s + k + 1) := Nat.dvd_sub hd2 hd1
      have heq_sub : (s + k₀ + 1) - (s + k + 1) = k₀ - k := by omega
      rw [heq_sub] at hd_sub
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd_sub
    calc ∑ k ∈ Finset.range k₀, (s + k + 1).factorization p
        ≤ ∑ k ∈ Finset.range k₀, (k₀ - k).factorization p := Finset.sum_le_sum hterm
    _ = (∏ k ∈ Finset.range k₀, (k₀ - k)).factorization p := by
        rw [Nat.factorization_prod (fun k hk => by have := Finset.mem_range.mp hk; omega), Finsupp.finsetSum_apply]
    _ = k₀.factorial.factorization p := by rw [mo_prod_range_sub]
  have hright : ∑ j ∈ Finset.range (w - 1 - k₀), (s + (k₀ + 1 + j) + 1).factorization p ≤ (w - 1 - k₀).factorial.factorization p := by
    have hterm : ∀ j ∈ Finset.range (w - 1 - k₀), (s + (k₀ + 1 + j) + 1).factorization p ≤ (j + 1).factorization p := by
      intro j hj
      have hj_lt : j < w - 1 - k₀ := Finset.mem_range.mp hj
      have hjm : k₀ + 1 + j ∈ Finset.range w := Finset.mem_range.mpr (by omega)
      have hle_max := hk₀_max (k₀ + 1 + j) hjm
      set e := (s + (k₀ + 1 + j) + 1).factorization p
      have hd1 : p ^ e ∣ s + (k₀ + 1 + j) + 1 := Nat.ordProj_dvd _ p
      have hd2 : p ^ e ∣ s + k₀ + 1 := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hle_max
      have hd_sub : p ^ e ∣ (s + (k₀ + 1 + j) + 1) - (s + k₀ + 1) := Nat.dvd_sub hd1 hd2
      have heq_sub : (s + (k₀ + 1 + j) + 1) - (s + k₀ + 1) = j + 1 := by omega
      rw [heq_sub] at hd_sub
      exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hd_sub
    calc ∑ j ∈ Finset.range (w - 1 - k₀), (s + (k₀ + 1 + j) + 1).factorization p
        ≤ ∑ j ∈ Finset.range (w - 1 - k₀), (j + 1).factorization p := Finset.sum_le_sum hterm
    _ = (∏ j ∈ Finset.range (w - 1 - k₀), (j + 1)).factorization p := by
        rw [Nat.factorization_prod (fun j _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply]
    _ = (w - 1 - k₀).factorial.factorization p := by rw [Finset.prod_range_add_one_eq_factorial]
  have hcomb : k₀.factorial.factorization p + (w - 1 - k₀).factorial.factorization p ≤ w.factorial.factorization p := by
    have hdvd1 : k₀.factorial * (w - 1 - k₀).factorial ∣ (k₀ + (w - 1 - k₀)).factorial := Nat.factorial_mul_factorial_dvd_factorial_add _ _
    have heq_sum : k₀ + (w - 1 - k₀) = w - 1 := by omega
    rw [heq_sum] at hdvd1
    have hdvd2 : (w - 1).factorial ∣ w.factorial := Nat.factorial_dvd_factorial (by omega)
    have hdvd := hdvd1.trans hdvd2
    have hfac := Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _) |>.mpr hdvd p
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply] at hfac
    exact hfac
  omega

theorem mo_two_pow_le_of_eq (w i r t s : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    (heq : mo_P w t * (s + r + 1) ^ w = mo_P w s * (t + i + 1) ^ w) : 2 ^ w ≤ s + w := by
  have hwi : 0 < w := by omega
  have hlt := mo_lt_s_of_eq w i r t s hw hi hir heq
  let g := Nat.gcd (s + r + 1) (t + i + 1)
  let b := (s + r + 1) / g
  let a := (t + i + 1) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgb : g * b = s + r + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hga : g * a = t + i + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha_pos : 0 < a := by nlinarith
  have hab_lt : a < b := by nlinarith
  have hb_ge2 : 2 ≤ b := by omega
  have heq' : mo_P w t * b ^ w = mo_P w s * a ^ w := by
    have hmul : (mo_P w t * b ^ w) * g ^ w = (mo_P w s * a ^ w) * g ^ w := by
      calc (mo_P w t * b ^ w) * g ^ w = mo_P w t * (g * b) ^ w := by rw [mul_pow]; ring
      _ = mo_P w t * (s + r + 1) ^ w := by rw [hgb]
      _ = mo_P w s * (t + i + 1) ^ w := heq
      _ = mo_P w s * (g * a) ^ w := by rw [hga]
      _ = (mo_P w s * a ^ w) * g ^ w := by rw [mul_pow]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg_pos) hmul
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hpa : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpb h)
  have hfa : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
  have hfb : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpb
  have hfac_eq := congrArg (fun x => x.factorization p) heq'
  rw [Nat.factorization_mul (mo_P_pos w t).ne' (pow_ne_zero w (by omega)),
      Nat.factorization_mul (mo_P_pos w s).ne' (pow_ne_zero w ha_pos.ne'),
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hfa, mul_zero, add_zero] at hfac_eq
  have hfac_dvd : w.factorial.factorization p ≤ (mo_P w t).factorization p := by
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero w) (mo_P_pos w t).ne').mpr (mo_factorial_dvd_P w t) p
  obtain ⟨m, hm_pos, hm_le, hm_fac⟩ := mo_val_P_upper w s p hwi hp
  have hw_le_fac : w ≤ m.factorization p := by nlinarith
  have hpm : p ^ w ∣ m := (hp.pow_dvd_iff_le_factorization hm_pos.ne').mpr hw_le_fac
  have hpow_le : 2 ^ w ≤ p ^ w := Nat.pow_le_pow_left hp.two_le w
  exact hpow_le.trans ((Nat.le_of_dvd hm_pos hpm).trans hm_le)

noncomputable def mo_h (w i : ℕ) (x : ℝ) : ℝ :=
  Real.log (x + (w : ℝ) + 1) - Real.log (x + 1) - (w : ℝ) * Real.log (x + (i : ℝ) + 2) + (w : ℝ) * Real.log (x + (i : ℝ) + 1)

theorem mo_h_tendsto (w i : ℕ) : Filter.Tendsto (mo_h w i) Filter.atTop (nhds 0) := by
  have t1 := mo_tendsto_log_sub ((w : ℝ) + 1) 1
  have t2 := (mo_tendsto_log_sub ((i : ℝ) + 1) ((i : ℝ) + 2)).const_mul (w : ℝ)
  rw [mul_zero] at t2
  have tsum := t1.add t2
  rw [add_zero] at tsum
  refine tsum.congr' ?_
  filter_upwards with x
  simp only [mo_h, ← add_assoc]
  ring

theorem mo_h_hasDerivAt (w i r : ℕ) (hw : i + 1 + r = w) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (mo_h w i) (((w : ℝ) * (((r : ℝ) - (i : ℝ)) * x + ((w : ℝ) + 1 - ((i : ℝ) + 1) * ((i : ℝ) + 2)))) /
      ((x + 1) * (x + (w : ℝ) + 1) * (x + (i : ℝ) + 1) * (x + (i : ℝ) + 2))) x := by
  have h1 : x + (w : ℝ) + 1 ≠ 0 := by positivity
  have h2 : x + 1 ≠ 0 := by positivity
  have h3 : x + (i : ℝ) + 2 ≠ 0 := by positivity
  have h4 : x + (i : ℝ) + 1 ≠ 0 := by positivity
  have d1 : HasDerivAt (fun y : ℝ => Real.log (y + (w : ℝ) + 1)) (1 / (x + (w : ℝ) + 1)) x := by
    simpa [one_div, add_assoc] using ((hasDerivAt_id x).add_const ((w : ℝ) + 1)).log (by simpa [id, add_assoc] using h1)
  have d2 : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (1 / (x + 1)) x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const (1 : ℝ)).log (by simpa [id] using h2)
  have d3 : HasDerivAt (fun y : ℝ => (w : ℝ) * Real.log (y + (i : ℝ) + 2)) ((w : ℝ) / (x + (i : ℝ) + 2)) x := by
    simpa [← div_eq_mul_inv, add_assoc] using ((hasDerivAt_id x).add_const ((i : ℝ) + 2)).log (by simpa [id, add_assoc] using h3) |>.const_mul (w : ℝ)
  have d4 : HasDerivAt (fun y : ℝ => (w : ℝ) * Real.log (y + (i : ℝ) + 1)) ((w : ℝ) / (x + (i : ℝ) + 1)) x := by
    simpa [← div_eq_mul_inv, add_assoc] using ((hasDerivAt_id x).add_const ((i : ℝ) + 1)).log (by simpa [id, add_assoc] using h4) |>.const_mul (w : ℝ)
  have dsum := ((d1.sub d2).sub d3).add d4
  have hwR : (w : ℝ) = (i : ℝ) + 1 + (r : ℝ) := by exact_mod_cast hw.symm
  have hEq :
      1 / (x + (w : ℝ) + 1) - 1 / (x + 1) - (w : ℝ) / (x + (i : ℝ) + 2) + (w : ℝ) / (x + (i : ℝ) + 1) =
      ((w : ℝ) * (((r : ℝ) - (i : ℝ)) * x + ((w : ℝ) + 1 - ((i : ℝ) + 1) * ((i : ℝ) + 2)))) /
        ((x + 1) * (x + (w : ℝ) + 1) * (x + (i : ℝ) + 1) * (x + (i : ℝ) + 2)) := by
    field_simp [h1, h2, h3, h4]
    rw [hwR]
    ring
  rw [← hEq]
  exact dsum

theorem mo_h_nonpos_of_le (w i r : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    {a b : ℕ} (hab : a ≤ b) (ha : mo_h w i (a : ℝ) ≤ 0) : mo_h w i (b : ℝ) ≤ 0 := by
  let c : ℝ := max 0 ((((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1) / ((r : ℝ) - (i : ℝ)))
  have hir_pos : (0 : ℝ) < (r : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hir)
  have hmono : MonotoneOn (mo_h w i) (Set.Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
      exact (mo_h_hasDerivAt w i r hw hx0).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx'
      exact (mo_h_hasDerivAt w i r hw hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx'
      rw [(mo_h_hasDerivAt w i r hw hx0).deriv]
      have hxc : (((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1) / ((r : ℝ) - (i : ℝ)) ≤ x := le_trans (le_max_right _ _) hx'
      have hlin : ((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1 ≤ ((r : ℝ) - (i : ℝ)) * x := (div_le_iff₀' hir_pos).mp hxc
      apply div_nonneg
      · refine mul_nonneg (by positivity) ?_
        linarith
      · positivity
  have hnonpos_tail : ∀ x : ℝ, c ≤ x → mo_h w i x ≤ 0 := by
    intro x hx
    apply ge_of_tendsto (mo_h_tendsto w i)
    filter_upwards [Filter.eventually_ge_atTop x] with y hy
    exact hmono hx (le_trans hx hy) hy
  by_cases hbc : c ≤ (b : ℝ)
  · exact hnonpos_tail (b : ℝ) hbc
  · have hbc_lt : (b : ℝ) < c := lt_of_not_ge hbc
    have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hbc_lt
    have hc_eq : c = (((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1) / ((r : ℝ) - (i : ℝ)) := by
      dsimp [c]
      rw [max_eq_right_iff]
      by_contra! hneg
      have : c = 0 := max_eq_left hneg.le
      linarith
    have hanti : AntitoneOn (mo_h w i) (Set.Icc 0 c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 c) ?_ ?_ ?_
      · intro x hx
        exact (mo_h_hasDerivAt w i r hw hx.1).continuousAt.continuousWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact (mo_h_hasDerivAt w i r hw hx'.1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hx0 : 0 ≤ x := hx'.1
        rw [(mo_h_hasDerivAt w i r hw hx0).deriv]
        have hxc : x ≤ (((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1) / ((r : ℝ) - (i : ℝ)) := hc_eq ▸ hx'.2
        have hlin : ((r : ℝ) - (i : ℝ)) * x ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) - (w : ℝ) - 1 := (le_div_iff₀' hir_pos).mp hxc
        apply div_nonpos_of_nonpos_of_nonneg
        · refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
          linarith
        · positivity
    have ha_mem : (a : ℝ) ∈ Set.Icc 0 c := ⟨by positivity, le_trans (by exact_mod_cast hab) hbc_lt.le⟩
    have hb_mem : (b : ℝ) ∈ Set.Icc 0 c := ⟨by positivity, hbc_lt.le⟩
    exact le_trans (hanti ha_mem hb_mem (by exact_mod_cast hab)) ha

theorem mo_h_nonpos_iff (w i t : ℕ) :
    mo_h w i (t : ℝ) ≤ 0 ↔ mo_P w (t + 1) * (t + i + 1) ^ w ≤ mo_P w t * (t + i + 2) ^ w := by
  have h1 : (0 : ℝ) < ((t : ℝ) + (w : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 1) ^ w := by positivity
  have h2 : (0 : ℝ) < ((t : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 2) ^ w := by positivity
  have hl1 : Real.log (((t : ℝ) + (w : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 1) ^ w) =
      Real.log ((t : ℝ) + (w : ℝ) + 1) + (w : ℝ) * Real.log ((t : ℝ) + (i : ℝ) + 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hl2 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 2) ^ w) =
      Real.log ((t : ℝ) + 1) + (w : ℝ) * Real.log ((t : ℝ) + (i : ℝ) + 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hiff1 : mo_h w i (t : ℝ) ≤ 0 ↔ (t + w + 1) * (t + i + 1) ^ w ≤ (t + 1) * (t + i + 2) ^ w := by
    dsimp [mo_h]
    rw [show Real.log ((t : ℝ) + (w : ℝ) + 1) - Real.log ((t : ℝ) + 1) - (w : ℝ) * Real.log ((t : ℝ) + (i : ℝ) + 2) + (w : ℝ) * Real.log ((t : ℝ) + (i : ℝ) + 1) ≤ 0 ↔
        Real.log (((t : ℝ) + (w : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 1) ^ w) ≤ Real.log (((t : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 2) ^ w) by constructor <;> intro h <;> linarith]
    rw [Real.log_le_log_iff h1 h2]
    exact_mod_cast Iff.rfl
  rw [hiff1]
  have hPpos := mo_P_pos w t
  have ht1 : 0 < t + 1 := Nat.succ_pos t
  constructor <;> intro h
  · have hmul : (mo_P w (t + 1) * (t + i + 1) ^ w) * (t + 1) ≤ (mo_P w t * (t + i + 2) ^ w) * (t + 1) := by
      calc (mo_P w (t + 1) * (t + i + 1) ^ w) * (t + 1)
          = (mo_P w (t + 1) * (t + 1)) * (t + i + 1) ^ w := by ring
      _ = mo_P w t * ((t + w + 1) * (t + i + 1) ^ w) := by rw [mo_P_succ]; ring
      _ ≤ mo_P w t * ((t + 1) * (t + i + 2) ^ w) := Nat.mul_le_mul_left _ h
      _ = (mo_P w t * (t + i + 2) ^ w) * (t + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul ht1
  · have hmul : mo_P w t * ((t + w + 1) * (t + i + 1) ^ w) ≤ mo_P w t * ((t + 1) * (t + i + 2) ^ w) := by
      calc mo_P w t * ((t + w + 1) * (t + i + 1) ^ w)
          = (mo_P w t * (t + w + 1)) * (t + i + 1) ^ w := by ring
      _ = (mo_P w (t + 1) * (t + 1)) * (t + i + 1) ^ w := by rw [← mo_P_succ]
      _ = (mo_P w (t + 1) * (t + i + 1) ^ w) * (t + 1) := by ring
      _ ≤ (mo_P w t * (t + i + 2) ^ w) * (t + 1) := Nat.mul_le_mul_right _ h
      _ = mo_P w t * ((t + 1) * (t + i + 2) ^ w) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hPpos

theorem mo_ge_one_of_ge (w i r m : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    (hm : (m + i + 1) ^ w ≤ mo_P w m) : ∀ t : ℕ, m ≤ t → (t + i + 1) ^ w ≤ mo_P w t := by
  intro t hmt
  by_contra! hlt
  have hex : ∃ u : ℕ, m ≤ u ∧ u < t ∧ mo_P w (u + 1) * (u + i + 1) ^ w < mo_P w u * (u + i + 2) ^ w := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, t = m + d := ⟨t - m, by omega⟩
    subst hd
    induction d with
    | zero => simp at hlt; omega
    | succ d ih =>
      by_cases hprev : mo_P w (m + d) < (m + d + i + 1) ^ w
      · obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega) hprev
        exact ⟨u, hu1, by omega, hu3⟩
      · have hge_prev : (m + d + i + 1) ^ w ≤ mo_P w (m + d) := Nat.le_of_not_lt hprev
        have hlt_next : mo_P w (m + d + 1) < (m + d + 1 + i + 1) ^ w := by simpa [Nat.add_assoc] using hlt
        refine ⟨m + d, by omega, by omega, ?_⟩
        have hpos1 : 0 < (m + d + i + 1) ^ w := Nat.pow_pos (by omega)
        have hstep1 : mo_P w (m + d + 1) * (m + d + i + 1) ^ w < (m + d + 1 + i + 1) ^ w * (m + d + i + 1) ^ w :=
          Nat.mul_lt_mul_of_pos_right hlt_next hpos1
        have hstep2 : (m + d + i + 1) ^ w * (m + d + 1 + i + 1) ^ w ≤ mo_P w (m + d) * (m + d + 1 + i + 1) ^ w :=
          Nat.mul_le_mul_right _ hge_prev
        have hstep3 : m + d + 1 + i + 1 = m + d + i + 2 := by omega
        rw [hstep3] at hstep1 hstep2
        linarith [Nat.mul_comm ((m + d + i + 2) ^ w) ((m + d + i + 1) ^ w)]
  obtain ⟨u, _, hut, hu_step⟩ := hex
  have hu_le : mo_h w i (u : ℝ) ≤ 0 := (mo_h_nonpos_iff w i u).mpr hu_step.le
  have hanti_tail : ∀ v : ℕ, t ≤ v → mo_P w v * (t + i + 1) ^ w ≤ mo_P w t * (v + i + 1) ^ w := by
    intro v htv
    induction htv with
    | refl => exact le_rfl
    | @step k hk ih =>
      have hk_nonpos : mo_h w i (k : ℝ) ≤ 0 := mo_h_nonpos_of_le w i r hw hi hir (hut.le.trans hk) hu_le
      have hk_step := (mo_h_nonpos_iff w i k).mp hk_nonpos
      have hk_pos : 0 < (k + i + 1) ^ w := Nat.pow_pos (by omega)
      have hmul : mo_P w (k + 1) * (t + i + 1) ^ w * (k + i + 1) ^ w ≤ mo_P w t * (k + 1 + i + 1) ^ w * (k + i + 1) ^ w := by
        calc mo_P w (k + 1) * (t + i + 1) ^ w * (k + i + 1) ^ w
            = (mo_P w (k + 1) * (k + i + 1) ^ w) * (t + i + 1) ^ w := by ring
        _ ≤ (mo_P w k * (k + i + 2) ^ w) * (t + i + 1) ^ w := Nat.mul_le_mul_right _ hk_step
        _ = (mo_P w k * (t + i + 1) ^ w) * (k + 1 + i + 1) ^ w := by rw [show k + 1 + i + 1 = k + i + 2 by omega]; ring
        _ ≤ (mo_P w t * (k + i + 1) ^ w) * (k + 1 + i + 1) ^ w := Nat.mul_le_mul_right _ ih
        _ = mo_P w t * (k + 1 + i + 1) ^ w * (k + i + 1) ^ w := by ring
      exact Nat.le_of_mul_le_mul_right hmul hk_pos
  let N := (i + 1) ^ 2 + t
  have hN_ge : (N + i + 1) ^ w ≤ mo_P w N := by
    by_contra! hN_lt
    have hN_lt' : (∏ k ∈ Finset.range (i + 1 + r), (N + k + 1)) < (N + i + 1) ^ (i + 1 + r) := by
      simpa [mo_P, hw] using hN_lt
    have hcb := OMA.R_mo_80550_R1_H1_R1.candidate_bound i r N hir hN_lt'
    have hri : 1 ≤ r - i := by omega
    have hN_mul : N ≤ (r - i) * N := by simpa using Nat.mul_le_mul_right N hri
    omega
  have hchain := hanti_tail N (by omega)
  have hN_pos : 0 < (N + i + 1) ^ w := Nat.pow_pos (by omega)
  have h1 : (N + i + 1) ^ w * (t + i + 1) ^ w ≤ mo_P w N * (t + i + 1) ^ w := Nat.mul_le_mul_right _ hN_ge
  have h2 : mo_P w t * (N + i + 1) ^ w < (t + i + 1) ^ w * (N + i + 1) ^ w := Nat.mul_lt_mul_of_pos_right hlt hN_pos
  have hlt_bad := h1.trans_lt (hchain.trans_lt h2)
  rw [Nat.mul_comm ((t + i + 1) ^ w)] at hlt_bad
  exact Nat.lt_irrefl _ hlt_bad

theorem mo_le_of_le_tMax (w i r m : ℕ) (hw : i + 1 + r = w) (hi : 0 < i) (hir : i < r)
    (hlt : mo_P w m < (m + i + 1) ^ w) (hge : (m + 1 + i + 1) ^ w ≤ mo_P w (m + 1)) :
    ∀ t : ℕ, t ≤ m → mo_P w t * (m + i + 1) ^ w ≤ mo_P w m * (t + i + 1) ^ w := by
  have hm_lt : mo_P w m * (m + i + 2) ^ w < mo_P w (m + 1) * (m + i + 1) ^ w := by
    have hp1 : 0 < (m + i + 2) ^ w := Nat.pow_pos (by omega)
    have ha : mo_P w m * (m + i + 2) ^ w < (m + i + 1) ^ w * (m + i + 2) ^ w := Nat.mul_lt_mul_of_pos_right hlt hp1
    have hge' : (m + i + 2) ^ w ≤ mo_P w (m + 1) := by rwa [show m + 1 + i + 1 = m + i + 2 by omega] at hge
    have hb : (m + i + 2) ^ w * (m + i + 1) ^ w ≤ mo_P w (m + 1) * (m + i + 1) ^ w := Nat.mul_le_mul_right ((m + i + 1) ^ w) hge'
    linarith [Nat.mul_comm ((m + i + 1) ^ w) ((m + i + 2) ^ w)]
  have hm_not : ¬ mo_h w i (m : ℝ) ≤ 0 := by
    rw [mo_h_nonpos_iff]
    omega
  have hstep_all : ∀ u : ℕ, u ≤ m → mo_P w u * (u + i + 2) ^ w ≤ mo_P w (u + 1) * (u + i + 1) ^ w := by
    intro u hum
    have hu_not : ¬ mo_h w i (u : ℝ) ≤ 0 := fun hu => hm_not (mo_h_nonpos_of_le w i r hw hi hir hum hu)
    rw [mo_h_nonpos_iff] at hu_not
    exact (Nat.lt_of_not_ge hu_not).le
  intro t htm
  have hchain : ∀ d : ℕ, d ≤ m → mo_P w (m - d) * (m + i + 1) ^ w ≤ mo_P w m * (m - d + i + 1) ^ w := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      set u := m - (d + 1)
      have hu_lt : u < m := by dsimp [u]; omega
      have hu1 : u + 1 = m - d := by dsimp [u]; omega
      have h1 := hstep_all u hu_lt.le
      have h2 : mo_P w (u + 1) * (m + i + 1) ^ w ≤ mo_P w m * (u + 1 + i + 1) ^ w := by
        rw [hu1]
        exact ih (by omega)
      have ht_pos : 0 < (u + i + 2) ^ w := Nat.pow_pos (by omega)
      have hmul : mo_P w u * (m + i + 1) ^ w * (u + i + 2) ^ w ≤
          mo_P w m * (u + i + 1) ^ w * (u + i + 2) ^ w := by
        calc mo_P w u * (m + i + 1) ^ w * (u + i + 2) ^ w
            = (mo_P w u * (u + i + 2) ^ w) * (m + i + 1) ^ w := by ring
        _ ≤ (mo_P w (u + 1) * (u + i + 1) ^ w) * (m + i + 1) ^ w := Nat.mul_le_mul_right _ h1
        _ = (mo_P w (u + 1) * (m + i + 1) ^ w) * (u + i + 1) ^ w := by ring
        _ ≤ (mo_P w m * (u + 1 + i + 1) ^ w) * (u + i + 1) ^ w := Nat.mul_le_mul_right _ h2
        _ = mo_P w m * (u + i + 1) ^ w * (u + i + 2) ^ w := by rw [show u + 1 + i + 1 = u + i + 2 by omega]; ring
      exact Nat.le_of_mul_le_mul_right hmul ht_pos
  have hres := hchain (m - t) (by omega)
  rwa [show m - (m - t) = t by omega] at hres

theorem mo_ceil_div_mul (a d : ℕ) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  set m := a + d - 1
  have hdm := Nat.div_add_mod m d
  have hmod : m % d ≤ d - 1 := Nat.le_pred_of_lt (Nat.mod_lt m hd)
  rw [mul_comm (m / d) d]
  omega

def mo_fpB : ℕ := 1000000000000

def mo_fpLoLoop (w t d2 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := (acc * ((t + n + 1) * (t + w - n))) / d2
    mo_fpLoLoop w t d2 n acc'

def mo_fpHiLoop (w t d2 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := (acc * ((t + n + 1) * (t + w - n)) + d2 - 1) / d2
    mo_fpHiLoop w t d2 n acc'

def mo_fpLoB (B w i t : ℕ) : ℕ :=
  let d := t + i + 1
  let acc0 := if w % 2 = 1 then (B * (t + w / 2 + 1)) / d else B
  mo_fpLoLoop w t (d * d) (w / 2) acc0

def mo_fpHiB (B w i t : ℕ) : ℕ :=
  let d := t + i + 1
  let acc0 := if w % 2 = 1 then (B * (t + w / 2 + 1) + d - 1) / d else B
  mo_fpHiLoop w t (d * d) (w / 2) acc0

def mo_fpLo (w i t : ℕ) : ℕ := mo_fpLoB mo_fpB w i t
def mo_fpHi (w i t : ℕ) : ℕ := mo_fpHiB mo_fpB w i t

def mo_pairProd (w t : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => mo_pairProd w t n * ((t + n + 1) * (t + w - n))

theorem mo_pairProd_spec (w t m : ℕ) (hm : 2 * m ≤ w) :
    mo_pairProd w t m * (∏ k ∈ Finset.Ico m (w - m), (t + k + 1)) = mo_P w t := by
  induction m with
  | zero =>
    simp [mo_pairProd, mo_P, Nat.Ico_zero_eq_range]
  | succ n ih =>
    have hmn : 2 * n ≤ w := by omega
    have ih' := ih hmn
    have hlt1 : n < w - n := by omega
    have hle2 : n + 1 ≤ w - n - 1 := by omega
    have heq_sub : w - (n + 1) = w - n - 1 := by omega
    have hIco1 : ∏ k ∈ Finset.Ico n (w - n), (t + k + 1) =
        (t + n + 1) * ∏ k ∈ Finset.Ico (n + 1) (w - n), (t + k + 1) := by
      rw [← Finset.mul_prod_erase (Finset.Ico n (w - n)) (fun k => t + k + 1) (Finset.mem_Ico.mpr ⟨le_rfl, hlt1⟩)]
      have hdiff : (Finset.Ico n (w - n)).erase n = Finset.Ico (n + 1) (w - n) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hdiff]
    have hIco2 : ∏ k ∈ Finset.Ico (n + 1) (w - n), (t + k + 1) =
        (∏ k ∈ Finset.Ico (n + 1) (w - (n + 1)), (t + k + 1)) * (t + w - n) := by
      have hmem : w - n - 1 ∈ Finset.Ico (n + 1) (w - n) := Finset.mem_Ico.mpr ⟨hle2, by omega⟩
      rw [← Finset.mul_prod_erase (Finset.Ico (n + 1) (w - n)) (fun k => t + k + 1) hmem, heq_sub]
      have hdiff : (Finset.Ico (n + 1) (w - n)).erase (w - n - 1) = Finset.Ico (n + 1) (w - n - 1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hdiff, show t + (w - n - 1) + 1 = t + w - n by omega, mul_comm]
    rw [mo_pairProd]
    calc mo_pairProd w t n * ((t + n + 1) * (t + w - n)) * ∏ k ∈ Finset.Ico (n + 1) (w - (n + 1)), (t + k + 1)
        = mo_pairProd w t n * ((t + n + 1) * ((∏ k ∈ Finset.Ico (n + 1) (w - (n + 1)), (t + k + 1)) * (t + w - n))) := by ring
    _ = mo_pairProd w t n * ∏ k ∈ Finset.Ico n (w - n), (t + k + 1) := by rw [← hIco2, ← hIco1]
    _ = mo_P w t := ih'

theorem mo_fpLoLoop_sound (w t d n acc denom num : ℕ) (hd : 0 < d)
    (hacc : acc * denom ≤ num) :
    mo_fpLoLoop w t (d * d) n acc * (denom * d ^ (2 * n)) ≤ num * mo_pairProd w t n := by
  induction n generalizing acc denom num with
  | zero => simpa [mo_fpLoLoop, mo_pairProd] using hacc
  | succ k ih =>
    dsimp [mo_fpLoLoop, mo_pairProd]
    have hd2 : 0 < d * d := Nat.mul_pos hd hd
    set f := (t + k + 1) * (t + w - k)
    have hdiv : ((acc * f) / (d * d)) * (d * d) ≤ acc * f := Nat.div_mul_le_self _ _
    have hstep : ((acc * f) / (d * d)) * (denom * (d * d)) ≤ num * f := by
      calc ((acc * f) / (d * d)) * (denom * (d * d))
          = (((acc * f) / (d * d)) * (d * d)) * denom := by ring
      _ ≤ (acc * f) * denom := Nat.mul_le_mul_right _ hdiv
      _ = (acc * denom) * f := by ring
      _ ≤ num * f := Nat.mul_le_mul_right _ hacc
    have hres := ih ((acc * f) / (d * d)) (denom * (d * d)) (num * f) hstep
    have hpow : d ^ (2 * (k + 1)) = d * d * d ^ (2 * k) := by rw [Nat.mul_add, pow_add, pow_two]; ring
    calc mo_fpLoLoop w t (d * d) k ((acc * f) / (d * d)) * (denom * d ^ (2 * (k + 1)))
        = mo_fpLoLoop w t (d * d) k ((acc * f) / (d * d)) * (denom * (d * d) * d ^ (2 * k)) := by rw [hpow]; ring
    _ ≤ (num * f) * mo_pairProd w t k := hres
    _ = num * (mo_pairProd w t k * f) := by ring

theorem mo_fpHiLoop_sound (w t d n acc denom num : ℕ) (hd : 0 < d)
    (hacc : num ≤ acc * denom) :
    num * mo_pairProd w t n ≤ mo_fpHiLoop w t (d * d) n acc * (denom * d ^ (2 * n)) := by
  induction n generalizing acc denom num with
  | zero => simpa [mo_fpHiLoop, mo_pairProd] using hacc
  | succ k ih =>
    dsimp [mo_fpHiLoop, mo_pairProd]
    have hd2 : 0 < d * d := Nat.mul_pos hd hd
    set f := (t + k + 1) * (t + w - k)
    have hdiv : acc * f ≤ ((acc * f + d * d - 1) / (d * d)) * (d * d) := mo_ceil_div_mul (acc * f) (d * d) hd2
    have hstep : num * f ≤ ((acc * f + d * d - 1) / (d * d)) * (denom * (d * d)) := by
      calc num * f ≤ (acc * denom) * f := Nat.mul_le_mul_right _ hacc
      _ = (acc * f) * denom := by ring
      _ ≤ (((acc * f + d * d - 1) / (d * d)) * (d * d)) * denom := Nat.mul_le_mul_right _ hdiv
      _ = ((acc * f + d * d - 1) / (d * d)) * (denom * (d * d)) := by ring
    have hres := ih ((acc * f + d * d - 1) / (d * d)) (denom * (d * d)) (num * f) hstep
    have hpow : d ^ (2 * (k + 1)) = d * d * d ^ (2 * k) := by rw [Nat.mul_add, pow_add, pow_two]; ring
    calc num * (mo_pairProd w t k * f) = (num * f) * mo_pairProd w t k := by ring
    _ ≤ mo_fpHiLoop w t (d * d) k ((acc * f + d * d - 1) / (d * d)) * (denom * (d * d) * d ^ (2 * k)) := hres
    _ = mo_fpHiLoop w t (d * d) k ((acc * f + d * d - 1) / (d * d)) * (denom * d ^ (2 * (k + 1))) := by rw [hpow]; ring

theorem mo_fpLoB_sound (B w i t : ℕ) : mo_fpLoB B w i t * (t + i + 1) ^ w ≤ B * mo_P w t := by
  have hd : 0 < t + i + 1 := Nat.succ_pos _
  have hps := mo_pairProd_spec w t (w / 2) (by omega)
  by_cases hodd : w % 2 = 1
  · have hfp : mo_fpLoB B w i t = mo_fpLoLoop w t ((t + i + 1) * (t + i + 1)) (w / 2)
        ((B * (t + w / 2 + 1)) / (t + i + 1)) := by
      dsimp [mo_fpLoB]; rw [if_pos hodd]
    have hacc : ((B * (t + w / 2 + 1)) / (t + i + 1)) * (t + i + 1) ≤ B * (t + w / 2 + 1) :=
      Nat.div_mul_le_self _ _
    have hloop := mo_fpLoLoop_sound w t (t + i + 1) (w / 2)
      ((B * (t + w / 2 + 1)) / (t + i + 1)) (t + i + 1) (B * (t + w / 2 + 1)) hd hacc
    have hpow : (t + i + 1) * (t + i + 1) ^ (2 * (w / 2)) = (t + i + 1) ^ w := by
      rw [← pow_succ', show 2 * (w / 2) + 1 = w by omega]
    have hIco : ∏ k ∈ Finset.Ico (w / 2) (w - w / 2), (t + k + 1) = t + w / 2 + 1 := by
      have heq_set : Finset.Ico (w / 2) (w - w / 2) = {w / 2} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [heq_set, Finset.prod_singleton]
    rw [hpow] at hloop
    rw [hIco] at hps
    rw [hfp, ← hps, mul_comm (mo_pairProd w t (w / 2)) (t + w / 2 + 1), ← mul_assoc]
    exact hloop
  · have hfp : mo_fpLoB B w i t = mo_fpLoLoop w t ((t + i + 1) * (t + i + 1)) (w / 2) B := by
      dsimp [mo_fpLoB]; rw [if_neg hodd]
    have hloop := mo_fpLoLoop_sound w t (t + i + 1) (w / 2) B 1 B hd (by rw [mul_one])
    have hpow : 1 * (t + i + 1) ^ (2 * (w / 2)) = (t + i + 1) ^ w := by
      rw [one_mul, show 2 * (w / 2) = w by omega]
    have hIco : ∏ k ∈ Finset.Ico (w / 2) (w - w / 2), (t + k + 1) = 1 := by
      rw [show w - w / 2 = w / 2 by omega, Finset.Ico_self, Finset.prod_empty]
    rw [hpow] at hloop
    rw [hIco, mul_one] at hps
    rw [hfp, ← hps]
    exact hloop

theorem mo_fpLo_sound (w i t : ℕ) : mo_fpLo w i t * (t + i + 1) ^ w ≤ mo_fpB * mo_P w t :=
  mo_fpLoB_sound mo_fpB w i t

theorem mo_fpHiB_sound (B w i t : ℕ) : B * mo_P w t ≤ mo_fpHiB B w i t * (t + i + 1) ^ w := by
  have hd : 0 < t + i + 1 := Nat.succ_pos _
  have hps := mo_pairProd_spec w t (w / 2) (by omega)
  by_cases hodd : w % 2 = 1
  · have hfp : mo_fpHiB B w i t = mo_fpHiLoop w t ((t + i + 1) * (t + i + 1)) (w / 2)
        ((B * (t + w / 2 + 1) + (t + i + 1) - 1) / (t + i + 1)) := by
      dsimp [mo_fpHiB]; rw [if_pos hodd]
    have hacc : B * (t + w / 2 + 1) ≤
        ((B * (t + w / 2 + 1) + (t + i + 1) - 1) / (t + i + 1)) * (t + i + 1) :=
      mo_ceil_div_mul (B * (t + w / 2 + 1)) (t + i + 1) hd
    have hloop := mo_fpHiLoop_sound w t (t + i + 1) (w / 2)
      ((B * (t + w / 2 + 1) + (t + i + 1) - 1) / (t + i + 1)) (t + i + 1) (B * (t + w / 2 + 1)) hd hacc
    have hpow : (t + i + 1) * (t + i + 1) ^ (2 * (w / 2)) = (t + i + 1) ^ w := by
      rw [← pow_succ', show 2 * (w / 2) + 1 = w by omega]
    have hIco : ∏ k ∈ Finset.Ico (w / 2) (w - w / 2), (t + k + 1) = t + w / 2 + 1 := by
      have heq_set : Finset.Ico (w / 2) (w - w / 2) = {w / 2} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [heq_set, Finset.prod_singleton]
    rw [hpow] at hloop
    rw [hIco] at hps
    rw [hfp, ← hps, mul_comm (mo_pairProd w t (w / 2)) (t + w / 2 + 1), ← mul_assoc]
    exact hloop
  · have hfp : mo_fpHiB B w i t = mo_fpHiLoop w t ((t + i + 1) * (t + i + 1)) (w / 2) B := by
      dsimp [mo_fpHiB]; rw [if_neg hodd]
    have hloop := mo_fpHiLoop_sound w t (t + i + 1) (w / 2) B 1 B hd (by rw [mul_one])
    have hpow : 1 * (t + i + 1) ^ (2 * (w / 2)) = (t + i + 1) ^ w := by
      rw [one_mul, show 2 * (w / 2) = w by omega]
    have hIco : ∏ k ∈ Finset.Ico (w / 2) (w - w / 2), (t + k + 1) = 1 := by
      rw [show w - w / 2 = w / 2 by omega, Finset.Ico_self, Finset.prod_empty]
    rw [hpow] at hloop
    rw [hIco, mul_one] at hps
    rw [hfp, ← hps]
    exact hloop

theorem mo_fpHi_sound (w i t : ℕ) : mo_fpB * mo_P w t ≤ mo_fpHi w i t * (t + i + 1) ^ w :=
  mo_fpHiB_sound mo_fpB w i t

def mo_iMin (w : ℕ) : ℕ :=
  (if Nat.blt w 57 then (if Nat.blt w 35 then (if Nat.blt w 24 then (if Nat.blt w 18 then (if Nat.blt w 15 then (if Nat.blt w 14 then 4 else 5) else (if Nat.blt w 16 then 5 else (if Nat.blt w 17 then 5 else 6))) else (if Nat.blt w 21 then (if Nat.blt w 19 then 6 else (if Nat.blt w 20 then 6 else 7)) else (if Nat.blt w 22 then 7 else (if Nat.blt w 23 then 8 else 8)))) else (if Nat.blt w 29 then (if Nat.blt w 26 then (if Nat.blt w 25 then 8 else 9) else (if Nat.blt w 27 then 9 else (if Nat.blt w 28 then 9 else 10))) else (if Nat.blt w 32 then (if Nat.blt w 30 then 10 else (if Nat.blt w 31 then 11 else 11)) else (if Nat.blt w 33 then 11 else (if Nat.blt w 34 then 12 else 12))))) else (if Nat.blt w 46 then (if Nat.blt w 40 then (if Nat.blt w 37 then (if Nat.blt w 36 then 12 else 13) else (if Nat.blt w 38 then 13 else (if Nat.blt w 39 then 14 else 14))) else (if Nat.blt w 43 then (if Nat.blt w 41 then 14 else (if Nat.blt w 42 then 15 else 15)) else (if Nat.blt w 44 then 15 else (if Nat.blt w 45 then 16 else 16)))) else (if Nat.blt w 51 then (if Nat.blt w 48 then (if Nat.blt w 47 then 16 else 17) else (if Nat.blt w 49 then 17 else (if Nat.blt w 50 then 18 else 18))) else (if Nat.blt w 54 then (if Nat.blt w 52 then 18 else (if Nat.blt w 53 then 19 else 19)) else (if Nat.blt w 55 then 19 else (if Nat.blt w 56 then 20 else 20)))))) else (if Nat.blt w 79 then (if Nat.blt w 68 then (if Nat.blt w 62 then (if Nat.blt w 59 then (if Nat.blt w 58 then 21 else 21) else (if Nat.blt w 60 then 21 else (if Nat.blt w 61 then 22 else 22))) else (if Nat.blt w 65 then (if Nat.blt w 63 then 22 else (if Nat.blt w 64 then 23 else 23)) else (if Nat.blt w 66 then 24 else (if Nat.blt w 67 then 24 else 24)))) else (if Nat.blt w 73 then (if Nat.blt w 70 then (if Nat.blt w 69 then 25 else 25) else (if Nat.blt w 71 then 25 else (if Nat.blt w 72 then 26 else 26))) else (if Nat.blt w 76 then (if Nat.blt w 74 then 27 else (if Nat.blt w 75 then 27 else 27)) else (if Nat.blt w 77 then 28 else (if Nat.blt w 78 then 28 else 28))))) else (if Nat.blt w 90 then (if Nat.blt w 84 then (if Nat.blt w 81 then (if Nat.blt w 80 then 29 else 29) else (if Nat.blt w 82 then 29 else (if Nat.blt w 83 then 30 else 30))) else (if Nat.blt w 87 then (if Nat.blt w 85 then 31 else (if Nat.blt w 86 then 31 else 31)) else (if Nat.blt w 88 then 32 else (if Nat.blt w 89 then 32 else 32)))) else (if Nat.blt w 95 then (if Nat.blt w 92 then (if Nat.blt w 91 then 33 else 33) else (if Nat.blt w 93 then 34 else (if Nat.blt w 94 then 34 else 34))) else (if Nat.blt w 98 then (if Nat.blt w 96 then 35 else (if Nat.blt w 97 then 35 else 35)) else (if Nat.blt w 99 then 36 else (if Nat.blt w 100 then 36 else 36)))))))

def mo_tMax (w i : ℕ) : ℕ :=
  (if Nat.blt w 57 then (if Nat.blt w 35 then (if Nat.blt w 24 then (if Nat.blt w 18 then (if Nat.blt w 15 then (if Nat.blt w 14 then 1 else 9) else (if Nat.blt w 16 then 2 else (if Nat.blt w 17 then (if Nat.blt i 7 then 0 else 13) else 4))) else (if Nat.blt w 21 then (if Nat.blt w 19 then (if Nat.blt i 8 then 1 else 18) else (if Nat.blt w 20 then (if Nat.blt i 8 then 0 else 6) else (if Nat.blt i 9 then 2 else 23))) else (if Nat.blt w 22 then (if Nat.blt i 9 then 0 else 8) else (if Nat.blt w 23 then (if Nat.blt i 10 then 3 else 29) else (if Nat.blt i 10 then 1 else 11))))) else (if Nat.blt w 29 then (if Nat.blt w 26 then (if Nat.blt w 25 then (if Nat.blt i 10 then 0 else (if Nat.blt i 11 then 5 else 36)) else (if Nat.blt i 11 then 2 else 14)) else (if Nat.blt w 27 then (if Nat.blt i 11 then 1 else (if Nat.blt i 12 then 7 else 43)) else (if Nat.blt w 28 then (if Nat.blt i 11 then 0 else (if Nat.blt i 12 then 3 else 17)) else (if Nat.blt i 12 then 1 else (if Nat.blt i 13 then 9 else 51))))) else (if Nat.blt w 32 then (if Nat.blt w 30 then (if Nat.blt i 12 then 0 else (if Nat.blt i 13 then 5 else 21)) else (if Nat.blt w 31 then (if Nat.blt i 13 then 2 else (if Nat.blt i 14 then 11 else 60)) else (if Nat.blt i 13 then 1 else (if Nat.blt i 14 then 6 else 25)))) else (if Nat.blt w 33 then (if Nat.blt i 14 then (if Nat.blt i 13 then 0 else 3) else (if Nat.blt i 15 then 13 else 69)) else (if Nat.blt w 34 then (if Nat.blt i 14 then 2 else (if Nat.blt i 15 then 8 else 29)) else (if Nat.blt i 15 then (if Nat.blt i 14 then 0 else 5) else (if Nat.blt i 16 then 16 else 79))))))) else (if Nat.blt w 46 then (if Nat.blt w 40 then (if Nat.blt w 37 then (if Nat.blt w 36 then (if Nat.blt i 15 then (if Nat.blt i 14 then 0 else 2) else (if Nat.blt i 16 then 10 else 34)) else (if Nat.blt i 16 then (if Nat.blt i 15 then 1 else 6) else (if Nat.blt i 17 then 19 else 90))) else (if Nat.blt w 38 then (if Nat.blt i 16 then (if Nat.blt i 15 then 0 else 3) else (if Nat.blt i 17 then 12 else 39)) else (if Nat.blt w 39 then (if Nat.blt i 17 then (if Nat.blt i 16 then 2 else 7) else (if Nat.blt i 18 then 22 else 101)) else (if Nat.blt i 17 then (if Nat.blt i 16 then 1 else 5) else (if Nat.blt i 18 then 14 else 44))))) else (if Nat.blt w 43 then (if Nat.blt w 41 then (if Nat.blt i 17 then (if Nat.blt i 16 then 0 else 3) else (if Nat.blt i 18 then 9 else (if Nat.blt i 19 then 25 else 113))) else (if Nat.blt w 42 then (if Nat.blt i 18 then (if Nat.blt i 17 then 1 else 6) else (if Nat.blt i 19 then 16 else 50)) else (if Nat.blt i 18 then (if Nat.blt i 17 then 0 else 4) else (if Nat.blt i 19 then 11 else (if Nat.blt i 20 then 29 else 126))))) else (if Nat.blt w 44 then (if Nat.blt i 18 then (if Nat.blt i 17 then 0 else 2) else (if Nat.blt i 19 then 7 else (if Nat.blt i 20 then 19 else 56))) else (if Nat.blt w 45 then (if Nat.blt i 19 then (if Nat.blt i 18 then 1 else 5) else (if Nat.blt i 20 then 13 else (if Nat.blt i 21 then 33 else 139))) else (if Nat.blt i 19 then (if Nat.blt i 18 then 0 else 3) else (if Nat.blt i 20 then 9 else (if Nat.blt i 21 then 21 else 62))))))) else (if Nat.blt w 51 then (if Nat.blt w 48 then (if Nat.blt w 47 then (if Nat.blt i 20 then (if Nat.blt i 18 then 0 else (if Nat.blt i 19 then 2 else 6)) else (if Nat.blt i 21 then 15 else (if Nat.blt i 22 then 37 else 153))) else (if Nat.blt i 20 then (if Nat.blt i 19 then 1 else 4) else (if Nat.blt i 21 then 10 else (if Nat.blt i 22 then 24 else 69)))) else (if Nat.blt w 49 then (if Nat.blt i 21 then (if Nat.blt i 19 then 0 else (if Nat.blt i 20 then 2 else 7)) else (if Nat.blt i 22 then 17 else (if Nat.blt i 23 then 41 else 168))) else (if Nat.blt w 50 then (if Nat.blt i 21 then (if Nat.blt i 20 then 1 else 5) else (if Nat.blt i 22 then 12 else (if Nat.blt i 23 then 27 else 76))) else (if Nat.blt i 22 then (if Nat.blt i 20 then 0 else (if Nat.blt i 21 then 3 else 8)) else (if Nat.blt i 23 then 19 else (if Nat.blt i 24 then 45 else 183)))))) else (if Nat.blt w 54 then (if Nat.blt w 52 then (if Nat.blt i 22 then (if Nat.blt i 20 then 0 else (if Nat.blt i 21 then 2 else 6)) else (if Nat.blt i 23 then 14 else (if Nat.blt i 24 then 30 else 83))) else (if Nat.blt w 53 then (if Nat.blt i 23 then (if Nat.blt i 21 then 1 else (if Nat.blt i 22 then 4 else 10)) else (if Nat.blt i 24 then 21 else (if Nat.blt i 25 then 50 else 199))) else (if Nat.blt i 23 then (if Nat.blt i 21 then 0 else (if Nat.blt i 22 then 3 else 7)) else (if Nat.blt i 24 then 15 else (if Nat.blt i 25 then 34 else 91))))) else (if Nat.blt w 55 then (if Nat.blt i 23 then (if Nat.blt i 21 then 0 else (if Nat.blt i 22 then 1 else 5)) else (if Nat.blt i 25 then (if Nat.blt i 24 then 11 else 24) else (if Nat.blt i 26 then 55 else 216))) else (if Nat.blt w 56 then (if Nat.blt i 24 then (if Nat.blt i 22 then 1 else (if Nat.blt i 23 then 3 else 8)) else (if Nat.blt i 25 then 17 else (if Nat.blt i 26 then 37 else 99))) else (if Nat.blt i 24 then (if Nat.blt i 22 then 0 else (if Nat.blt i 23 then 2 else 6)) else (if Nat.blt i 26 then (if Nat.blt i 25 then 13 else 27) else (if Nat.blt i 27 then 60 else 233))))))))) else (if Nat.blt w 79 then (if Nat.blt w 68 then (if Nat.blt w 62 then (if Nat.blt w 59 then (if Nat.blt w 58 then (if Nat.blt i 25 then (if Nat.blt i 23 then 1 else (if Nat.blt i 24 then 4 else 10)) else (if Nat.blt i 26 then 20 else (if Nat.blt i 27 then 41 else 107))) else (if Nat.blt i 25 then (if Nat.blt i 23 then 0 else (if Nat.blt i 24 then 3 else 7)) else (if Nat.blt i 27 then (if Nat.blt i 26 then 15 else 29) else (if Nat.blt i 28 then 65 else 251)))) else (if Nat.blt w 60 then (if Nat.blt i 25 then (if Nat.blt i 23 then 0 else (if Nat.blt i 24 then 2 else 5)) else (if Nat.blt i 27 then (if Nat.blt i 26 then 11 else 22) else (if Nat.blt i 28 then 45 else 116))) else (if Nat.blt w 61 then (if Nat.blt i 26 then (if Nat.blt i 24 then 1 else (if Nat.blt i 25 then 4 else 8)) else (if Nat.blt i 28 then (if Nat.blt i 27 then 16 else 32) else (if Nat.blt i 29 then 71 else 270))) else (if Nat.blt i 26 then (if Nat.blt i 24 then 0 else (if Nat.blt i 25 then 2 else 6)) else (if Nat.blt i 28 then (if Nat.blt i 27 then 13 else 24) else (if Nat.blt i 29 then 49 else 125)))))) else (if Nat.blt w 65 then (if Nat.blt w 63 then (if Nat.blt i 27 then (if Nat.blt i 25 then (if Nat.blt i 24 then 0 else 1) else (if Nat.blt i 26 then 4 else 10)) else (if Nat.blt i 29 then (if Nat.blt i 28 then 18 else 35) else (if Nat.blt i 30 then 77 else 289))) else (if Nat.blt w 64 then (if Nat.blt i 27 then (if Nat.blt i 25 then 1 else (if Nat.blt i 26 then 3 else 7)) else (if Nat.blt i 29 then (if Nat.blt i 28 then 14 else 27) else (if Nat.blt i 30 then 53 else 134))) else (if Nat.blt i 28 then (if Nat.blt i 26 then (if Nat.blt i 25 then 0 else 2) else (if Nat.blt i 27 then 5 else 11)) else (if Nat.blt i 30 then (if Nat.blt i 29 then 20 else 39) else (if Nat.blt i 31 then 83 else 309))))) else (if Nat.blt w 66 then (if Nat.blt i 28 then (if Nat.blt i 26 then 1 else (if Nat.blt i 27 then 4 else 8)) else (if Nat.blt i 30 then (if Nat.blt i 29 then 16 else 29) else (if Nat.blt i 31 then 57 else 144))) else (if Nat.blt w 67 then (if Nat.blt i 29 then (if Nat.blt i 27 then (if Nat.blt i 26 then 0 else 3) else (if Nat.blt i 28 then 6 else 12)) else (if Nat.blt i 31 then (if Nat.blt i 30 then 22 else 42) else (if Nat.blt i 32 then 89 else 330))) else (if Nat.blt i 29 then (if Nat.blt i 27 then (if Nat.blt i 26 then 0 else 2) else (if Nat.blt i 28 then 5 else 9)) else (if Nat.blt i 31 then (if Nat.blt i 30 then 17 else 32) else (if Nat.blt i 32 then 62 else 154))))))) else (if Nat.blt w 73 then (if Nat.blt w 70 then (if Nat.blt w 69 then (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt i 27 then 1 else 3) else (if Nat.blt i 29 then 7 else 14)) else (if Nat.blt i 32 then (if Nat.blt i 31 then 25 else 45) else (if Nat.blt i 33 then 95 else 351))) else (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt i 27 then 0 else 2) else (if Nat.blt i 29 then 6 else 11)) else (if Nat.blt i 32 then (if Nat.blt i 31 then 19 else 35) else (if Nat.blt i 33 then 66 else 164)))) else (if Nat.blt w 71 then (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt i 27 then 0 else 1) else (if Nat.blt i 29 then 4 else 8)) else (if Nat.blt i 32 then (if Nat.blt i 31 then 15 else 27) else (if Nat.blt i 33 then 49 else (if Nat.blt i 34 then 102 else 373)))) else (if Nat.blt w 72 then (if Nat.blt i 31 then (if Nat.blt i 29 then (if Nat.blt i 28 then 1 else 3) else (if Nat.blt i 30 then 6 else 12)) else (if Nat.blt i 33 then (if Nat.blt i 32 then 21 else 37) else (if Nat.blt i 34 then 71 else 175))) else (if Nat.blt i 31 then (if Nat.blt i 29 then (if Nat.blt i 28 then 0 else 2) else (if Nat.blt i 30 then 5 else 10)) else (if Nat.blt i 33 then (if Nat.blt i 32 then 17 else 29) else (if Nat.blt i 34 then 53 else (if Nat.blt i 35 then 109 else 396))))))) else (if Nat.blt w 76 then (if Nat.blt w 74 then (if Nat.blt i 32 then (if Nat.blt i 30 then (if Nat.blt i 29 then 1 else 4) else (if Nat.blt i 31 then 7 else 13)) else (if Nat.blt i 34 then (if Nat.blt i 33 then 23 else 40) else (if Nat.blt i 35 then 76 else 186))) else (if Nat.blt w 75 then (if Nat.blt i 32 then (if Nat.blt i 30 then (if Nat.blt i 29 then 0 else 2) else (if Nat.blt i 31 then 6 else 11)) else (if Nat.blt i 34 then (if Nat.blt i 33 then 19 else 32) else (if Nat.blt i 35 then 57 else (if Nat.blt i 36 then 116 else 419)))) else (if Nat.blt i 32 then (if Nat.blt i 30 then (if Nat.blt i 29 then 0 else 2) else (if Nat.blt i 31 then 4 else 8)) else (if Nat.blt i 34 then (if Nat.blt i 33 then 15 else 25) else (if Nat.blt i 35 then 44 else (if Nat.blt i 36 then 81 else 197)))))) else (if Nat.blt w 77 then (if Nat.blt i 33 then (if Nat.blt i 31 then (if Nat.blt i 30 then 1 else 3) else (if Nat.blt i 32 then 7 else 12)) else (if Nat.blt i 35 then (if Nat.blt i 34 then 20 else 34) else (if Nat.blt i 36 then 61 else (if Nat.blt i 37 then 123 else 443)))) else (if Nat.blt w 78 then (if Nat.blt i 33 then (if Nat.blt i 31 then (if Nat.blt i 30 then 0 else 2) else (if Nat.blt i 32 then 5 else 10)) else (if Nat.blt i 35 then (if Nat.blt i 34 then 16 else 27) else (if Nat.blt i 36 then 47 else (if Nat.blt i 37 then 87 else 209)))) else (if Nat.blt i 34 then (if Nat.blt i 31 then (if Nat.blt i 30 then 0 else 1) else (if Nat.blt i 32 then 4 else (if Nat.blt i 33 then 8 else 13))) else (if Nat.blt i 36 then (if Nat.blt i 35 then 22 else 37) else (if Nat.blt i 37 then 65 else (if Nat.blt i 38 then 131 else 468))))))))) else (if Nat.blt w 90 then (if Nat.blt w 84 then (if Nat.blt w 81 then (if Nat.blt w 80 then (if Nat.blt i 34 then (if Nat.blt i 32 then (if Nat.blt i 31 then 1 else 3) else (if Nat.blt i 33 then 6 else 11)) else (if Nat.blt i 36 then (if Nat.blt i 35 then 18 else 30) else (if Nat.blt i 37 then 50 else (if Nat.blt i 38 then 92 else 221)))) else (if Nat.blt i 35 then (if Nat.blt i 32 then (if Nat.blt i 31 then 0 else 2) else (if Nat.blt i 33 then 5 else (if Nat.blt i 34 then 9 else 15))) else (if Nat.blt i 37 then (if Nat.blt i 36 then 24 else 40) else (if Nat.blt i 38 then 69 else (if Nat.blt i 39 then 139 else 493))))) else (if Nat.blt w 82 then (if Nat.blt i 35 then (if Nat.blt i 32 then (if Nat.blt i 31 then 0 else 1) else (if Nat.blt i 33 then 3 else (if Nat.blt i 34 then 7 else 12))) else (if Nat.blt i 37 then (if Nat.blt i 36 then 20 else 32) else (if Nat.blt i 38 then 54 else (if Nat.blt i 39 then 98 else 233)))) else (if Nat.blt w 83 then (if Nat.blt i 36 then (if Nat.blt i 33 then (if Nat.blt i 32 then 0 else 2) else (if Nat.blt i 34 then 5 else (if Nat.blt i 35 then 10 else 16))) else (if Nat.blt i 38 then (if Nat.blt i 37 then 26 else 43) else (if Nat.blt i 39 then 73 else (if Nat.blt i 40 then 147 else 519)))) else (if Nat.blt i 36 then (if Nat.blt i 33 then (if Nat.blt i 32 then 0 else 2) else (if Nat.blt i 34 then 4 else (if Nat.blt i 35 then 8 else 13))) else (if Nat.blt i 38 then (if Nat.blt i 37 then 21 else 34) else (if Nat.blt i 39 then 57 else (if Nat.blt i 40 then 104 else 246))))))) else (if Nat.blt w 87 then (if Nat.blt w 85 then (if Nat.blt i 37 then (if Nat.blt i 34 then (if Nat.blt i 33 then 1 else 3) else (if Nat.blt i 35 then 6 else (if Nat.blt i 36 then 11 else 18))) else (if Nat.blt i 39 then (if Nat.blt i 38 then 28 else 46) else (if Nat.blt i 40 then 78 else (if Nat.blt i 41 then 155 else 546)))) else (if Nat.blt w 86 then (if Nat.blt i 37 then (if Nat.blt i 34 then (if Nat.blt i 33 then 0 else 2) else (if Nat.blt i 35 then 5 else (if Nat.blt i 36 then 9 else 15))) else (if Nat.blt i 39 then (if Nat.blt i 38 then 23 else 37) else (if Nat.blt i 40 then 61 else (if Nat.blt i 41 then 110 else 259)))) else (if Nat.blt i 37 then (if Nat.blt i 34 then (if Nat.blt i 33 then 0 else 1) else (if Nat.blt i 35 then 4 else (if Nat.blt i 36 then 7 else 12))) else (if Nat.blt i 40 then (if Nat.blt i 38 then 19 else (if Nat.blt i 39 then 30 else 49)) else (if Nat.blt i 41 then 83 else (if Nat.blt i 42 then 163 else 573)))))) else (if Nat.blt w 88 then (if Nat.blt i 38 then (if Nat.blt i 35 then (if Nat.blt i 34 then 1 else 3) else (if Nat.blt i 36 then 6 else (if Nat.blt i 37 then 10 else 16))) else (if Nat.blt i 40 then (if Nat.blt i 39 then 25 else 40) else (if Nat.blt i 41 then 65 else (if Nat.blt i 42 then 116 else 272)))) else (if Nat.blt w 89 then (if Nat.blt i 38 then (if Nat.blt i 35 then (if Nat.blt i 34 then 0 else 2) else (if Nat.blt i 36 then 4 else (if Nat.blt i 37 then 8 else 13))) else (if Nat.blt i 41 then (if Nat.blt i 39 then 21 else (if Nat.blt i 40 then 33 else 52)) else (if Nat.blt i 42 then 87 else (if Nat.blt i 43 then 172 else 601)))) else (if Nat.blt i 38 then (if Nat.blt i 35 then (if Nat.blt i 34 then 0 else 1) else (if Nat.blt i 36 then 3 else (if Nat.blt i 37 then 6 else 11))) else (if Nat.blt i 41 then (if Nat.blt i 39 then 17 else (if Nat.blt i 40 then 27 else 42)) else (if Nat.blt i 42 then 68 else (if Nat.blt i 43 then 122 else 286)))))))) else (if Nat.blt w 95 then (if Nat.blt w 92 then (if Nat.blt w 91 then (if Nat.blt i 39 then (if Nat.blt i 36 then (if Nat.blt i 35 then 0 else 2) else (if Nat.blt i 37 then 5 else (if Nat.blt i 38 then 9 else 14))) else (if Nat.blt i 42 then (if Nat.blt i 40 then 23 else (if Nat.blt i 41 then 35 else 55)) else (if Nat.blt i 43 then 92 else (if Nat.blt i 44 then 181 else 630)))) else (if Nat.blt i 39 then (if Nat.blt i 36 then (if Nat.blt i 35 then 0 else 1) else (if Nat.blt i 37 then 4 else (if Nat.blt i 38 then 7 else 12))) else (if Nat.blt i 42 then (if Nat.blt i 40 then 19 else (if Nat.blt i 41 then 29 else 45)) else (if Nat.blt i 43 then 72 else (if Nat.blt i 44 then 129 else 300))))) else (if Nat.blt w 93 then (if Nat.blt i 40 then (if Nat.blt i 37 then (if Nat.blt i 36 then 1 else 3) else (if Nat.blt i 38 then 6 else (if Nat.blt i 39 then 10 else 16))) else (if Nat.blt i 43 then (if Nat.blt i 41 then 24 else (if Nat.blt i 42 then 37 else 58)) else (if Nat.blt i 44 then 97 else (if Nat.blt i 45 then 190 else 659)))) else (if Nat.blt w 94 then (if Nat.blt i 40 then (if Nat.blt i 37 then (if Nat.blt i 36 then 0 else 2) else (if Nat.blt i 38 then 5 else (if Nat.blt i 39 then 8 else 13))) else (if Nat.blt i 43 then (if Nat.blt i 41 then 20 else (if Nat.blt i 42 then 31 else 48)) else (if Nat.blt i 44 then 77 else (if Nat.blt i 45 then 135 else 314)))) else (if Nat.blt i 41 then (if Nat.blt i 38 then (if Nat.blt i 36 then 0 else (if Nat.blt i 37 then 1 else 3)) else (if Nat.blt i 39 then 7 else (if Nat.blt i 40 then 11 else 17))) else (if Nat.blt i 44 then (if Nat.blt i 42 then 26 else (if Nat.blt i 43 then 40 else 62)) else (if Nat.blt i 45 then 103 else (if Nat.blt i 46 then 199 else 689))))))) else (if Nat.blt w 98 then (if Nat.blt w 96 then (if Nat.blt i 41 then (if Nat.blt i 38 then (if Nat.blt i 37 then 1 else 3) else (if Nat.blt i 39 then 5 else (if Nat.blt i 40 then 9 else 14))) else (if Nat.blt i 44 then (if Nat.blt i 42 then 22 else (if Nat.blt i 43 then 33 else 51)) else (if Nat.blt i 45 then 81 else (if Nat.blt i 46 then 142 else 329)))) else (if Nat.blt w 97 then (if Nat.blt i 42 then (if Nat.blt i 39 then (if Nat.blt i 37 then 0 else (if Nat.blt i 38 then 2 else 4)) else (if Nat.blt i 40 then 7 else (if Nat.blt i 41 then 12 else 19))) else (if Nat.blt i 45 then (if Nat.blt i 43 then 28 else (if Nat.blt i 44 then 42 else 65)) else (if Nat.blt i 46 then 108 else (if Nat.blt i 47 then 209 else 720)))) else (if Nat.blt i 42 then (if Nat.blt i 39 then (if Nat.blt i 37 then 0 else (if Nat.blt i 38 then 1 else 3)) else (if Nat.blt i 40 then 6 else (if Nat.blt i 41 then 10 else 16))) else (if Nat.blt i 45 then (if Nat.blt i 43 then 24 else (if Nat.blt i 44 then 35 else 54)) else (if Nat.blt i 46 then 85 else (if Nat.blt i 47 then 149 else 344)))))) else (if Nat.blt w 99 then (if Nat.blt i 43 then (if Nat.blt i 40 then (if Nat.blt i 38 then 0 else (if Nat.blt i 39 then 2 else 5)) else (if Nat.blt i 41 then 8 else (if Nat.blt i 42 then 13 else 20))) else (if Nat.blt i 46 then (if Nat.blt i 44 then 30 else (if Nat.blt i 45 then 45 else 69)) else (if Nat.blt i 47 then 113 else (if Nat.blt i 48 then 219 else 751)))) else (if Nat.blt w 100 then (if Nat.blt i 43 then (if Nat.blt i 40 then (if Nat.blt i 38 then 0 else (if Nat.blt i 39 then 1 else 4)) else (if Nat.blt i 41 then 7 else (if Nat.blt i 42 then 11 else 17))) else (if Nat.blt i 46 then (if Nat.blt i 44 then 25 else (if Nat.blt i 45 then 38 else 57)) else (if Nat.blt i 47 then 90 else (if Nat.blt i 48 then 156 else 359)))) else (if Nat.blt i 43 then (if Nat.blt i 40 then (if Nat.blt i 38 then 0 else (if Nat.blt i 39 then 1 else 3)) else (if Nat.blt i 41 then 6 else (if Nat.blt i 42 then 9 else 14))) else (if Nat.blt i 46 then (if Nat.blt i 44 then 22 else (if Nat.blt i 45 then 32 else 47)) else (if Nat.blt i 48 then (if Nat.blt i 47 then 73 else 119) else (if Nat.blt i 49 then 229 else 783)))))))))))

def mo_checkI (w pow2 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n + 1 =>
    let r := w - 1 - i
    let m := mo_tMax w i
    let H := mo_fpHi w i m
    let Q := pow2 - w + r + 1
    Nat.ble mo_fpB (mo_fpLo w i (m + 1)) &&
      Nat.blt H mo_fpB &&
      Nat.blt (w * r * mo_fpB) ((mo_fpB - H) * Q) &&
      mo_checkI w pow2 (i + 1) n

def mo_checkW : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | w, pow2, k + 1 =>
    let im := mo_iMin w
    let imax := (w - 2) / 2
    Nat.ble 1 im &&
      Nat.ble im imax &&
      Nat.ble mo_fpB (mo_fpLo w im 0) &&
      mo_checkI w pow2 (im + 1) (imax - im) &&
      mo_checkW (w + 1) (2 * pow2) k

theorem mo_checkI_spec (w pow2 i₀ n : ℕ) (h : mo_checkI w pow2 i₀ n = true) :
    ∀ i : ℕ, i₀ ≤ i → i < i₀ + n →
      let r := w - 1 - i
      let m := mo_tMax w i
      let H := mo_fpHi w i m
      let Q := pow2 - w + r + 1
      mo_fpB ≤ mo_fpLo w i (m + 1) ∧ H < mo_fpB ∧ w * r * mo_fpB < (mo_fpB - H) * Q := by
  induction n generalizing i₀ with
  | zero => intro i hi1 hi2; omega
  | succ n ih =>
    dsimp [mo_checkI] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with rfl | hgt
    · exact ⟨h1, h2, h3⟩
    · exact ih (i₀ + 1) hrest i (by omega) (by omega)

theorem mo_checkW_spec (w₀ k : ℕ) (h : mo_checkW w₀ (2 ^ w₀) k = true) :
    ∀ w : ℕ, w₀ ≤ w → w < w₀ + k →
      1 ≤ mo_iMin w ∧ mo_iMin w ≤ (w - 2) / 2 ∧ mo_fpB ≤ mo_fpLo w (mo_iMin w) 0 ∧
      ∀ i : ℕ, mo_iMin w < i → i ≤ (w - 2) / 2 →
        let r := w - 1 - i
        let m := mo_tMax w i
        let H := mo_fpHi w i m
        let Q := 2 ^ w - w + r + 1
        mo_fpB ≤ mo_fpLo w i (m + 1) ∧ H < mo_fpB ∧ w * r * mo_fpB < (mo_fpB - H) * Q := by
  induction k generalizing w₀ with
  | zero => intro w hw1 hw2; omega
  | succ k ih =>
    dsimp [mo_checkW] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, hI⟩, hrest⟩
    rw [← pow_succ'] at hrest
    intro w hw1 hw2
    rcases eq_or_lt_of_le hw1 with rfl | hgt
    · refine ⟨h1, h2, h3, fun i hi1 hi2 => ?_⟩
      exact mo_checkI_spec w₀ (2 ^ w₀) (mo_iMin w₀ + 1) ((w₀ - 2) / 2 - mo_iMin w₀) hI i hi1 (by omega)
    · exact ih (w₀ + 1) hrest w (by omega) (by omega)

set_option maxRecDepth 8192 in
theorem mo_checkW_c1 : mo_checkW 13 8192 4 = true := rfl
theorem mo_checkW_p1 : mo_checkW 13 (2 ^ 13) 4 = true := by
  rw [show 2 ^ 13 = 8192 by norm_num]
  exact mo_checkW_c1
set_option maxRecDepth 8192 in
theorem mo_checkW_c2 : mo_checkW 17 131072 4 = true := rfl
theorem mo_checkW_p2 : mo_checkW 17 (2 ^ 17) 4 = true := by
  rw [show 2 ^ 17 = 131072 by norm_num]
  exact mo_checkW_c2
set_option maxRecDepth 8192 in
theorem mo_checkW_c3 : mo_checkW 21 2097152 4 = true := rfl
theorem mo_checkW_p3 : mo_checkW 21 (2 ^ 21) 4 = true := by
  rw [show 2 ^ 21 = 2097152 by norm_num]
  exact mo_checkW_c3
set_option maxRecDepth 8192 in
theorem mo_checkW_c4 : mo_checkW 25 33554432 4 = true := rfl
theorem mo_checkW_p4 : mo_checkW 25 (2 ^ 25) 4 = true := by
  rw [show 2 ^ 25 = 33554432 by norm_num]
  exact mo_checkW_c4
set_option maxRecDepth 8192 in
theorem mo_checkW_c5 : mo_checkW 29 536870912 4 = true := rfl
theorem mo_checkW_p5 : mo_checkW 29 (2 ^ 29) 4 = true := by
  rw [show 2 ^ 29 = 536870912 by norm_num]
  exact mo_checkW_c5
set_option maxRecDepth 8192 in
theorem mo_checkW_c6 : mo_checkW 33 8589934592 4 = true := rfl
theorem mo_checkW_p6 : mo_checkW 33 (2 ^ 33) 4 = true := by
  rw [show 2 ^ 33 = 8589934592 by norm_num]
  exact mo_checkW_c6
set_option maxRecDepth 8192 in
theorem mo_checkW_c7 : mo_checkW 37 137438953472 4 = true := rfl
theorem mo_checkW_p7 : mo_checkW 37 (2 ^ 37) 4 = true := by
  rw [show 2 ^ 37 = 137438953472 by norm_num]
  exact mo_checkW_c7
set_option maxRecDepth 8192 in
theorem mo_checkW_c8 : mo_checkW 41 2199023255552 4 = true := rfl
theorem mo_checkW_p8 : mo_checkW 41 (2 ^ 41) 4 = true := by
  rw [show 2 ^ 41 = 2199023255552 by norm_num]
  exact mo_checkW_c8
set_option maxRecDepth 8192 in
theorem mo_checkW_c9 : mo_checkW 45 35184372088832 4 = true := rfl
theorem mo_checkW_p9 : mo_checkW 45 (2 ^ 45) 4 = true := by
  rw [show 2 ^ 45 = 35184372088832 by norm_num]
  exact mo_checkW_c9
set_option maxRecDepth 8192 in
theorem mo_checkW_c10 : mo_checkW 49 562949953421312 4 = true := rfl
theorem mo_checkW_p10 : mo_checkW 49 (2 ^ 49) 4 = true := by
  rw [show 2 ^ 49 = 562949953421312 by norm_num]
  exact mo_checkW_c10
set_option maxRecDepth 8192 in
theorem mo_checkW_c11 : mo_checkW 53 9007199254740992 4 = true := rfl
theorem mo_checkW_p11 : mo_checkW 53 (2 ^ 53) 4 = true := by
  rw [show 2 ^ 53 = 9007199254740992 by norm_num]
  exact mo_checkW_c11
set_option maxRecDepth 8192 in
theorem mo_checkW_c12 : mo_checkW 57 144115188075855872 4 = true := rfl
theorem mo_checkW_p12 : mo_checkW 57 (2 ^ 57) 4 = true := by
  rw [show 2 ^ 57 = 144115188075855872 by norm_num]
  exact mo_checkW_c12
set_option maxRecDepth 8192 in
theorem mo_checkW_c13 : mo_checkW 61 2305843009213693952 4 = true := rfl
theorem mo_checkW_p13 : mo_checkW 61 (2 ^ 61) 4 = true := by
  rw [show 2 ^ 61 = 2305843009213693952 by norm_num]
  exact mo_checkW_c13
set_option maxRecDepth 8192 in
theorem mo_checkW_c14 : mo_checkW 65 36893488147419103232 4 = true := rfl
theorem mo_checkW_p14 : mo_checkW 65 (2 ^ 65) 4 = true := by
  rw [show 2 ^ 65 = 36893488147419103232 by norm_num]
  exact mo_checkW_c14
set_option maxRecDepth 8192 in
theorem mo_checkW_c15 : mo_checkW 69 590295810358705651712 4 = true := rfl
theorem mo_checkW_p15 : mo_checkW 69 (2 ^ 69) 4 = true := by
  rw [show 2 ^ 69 = 590295810358705651712 by norm_num]
  exact mo_checkW_c15
set_option maxRecDepth 8192 in
theorem mo_checkW_c16 : mo_checkW 73 9444732965739290427392 4 = true := rfl
theorem mo_checkW_p16 : mo_checkW 73 (2 ^ 73) 4 = true := by
  rw [show 2 ^ 73 = 9444732965739290427392 by norm_num]
  exact mo_checkW_c16
set_option maxRecDepth 8192 in
theorem mo_checkW_c17 : mo_checkW 77 151115727451828646838272 4 = true := rfl
theorem mo_checkW_p17 : mo_checkW 77 (2 ^ 77) 4 = true := by
  rw [show 2 ^ 77 = 151115727451828646838272 by norm_num]
  exact mo_checkW_c17
set_option maxRecDepth 8192 in
theorem mo_checkW_c18 : mo_checkW 81 2417851639229258349412352 4 = true := rfl
theorem mo_checkW_p18 : mo_checkW 81 (2 ^ 81) 4 = true := by
  rw [show 2 ^ 81 = 2417851639229258349412352 by norm_num]
  exact mo_checkW_c18
set_option maxRecDepth 8192 in
theorem mo_checkW_c19 : mo_checkW 85 38685626227668133590597632 4 = true := rfl
theorem mo_checkW_p19 : mo_checkW 85 (2 ^ 85) 4 = true := by
  rw [show 2 ^ 85 = 38685626227668133590597632 by norm_num]
  exact mo_checkW_c19
set_option maxRecDepth 8192 in
theorem mo_checkW_c20 : mo_checkW 89 618970019642690137449562112 4 = true := rfl
theorem mo_checkW_p20 : mo_checkW 89 (2 ^ 89) 4 = true := by
  rw [show 2 ^ 89 = 618970019642690137449562112 by norm_num]
  exact mo_checkW_c20
set_option maxRecDepth 8192 in
theorem mo_checkW_c21 : mo_checkW 93 9903520314283042199192993792 4 = true := rfl
theorem mo_checkW_p21 : mo_checkW 93 (2 ^ 93) 4 = true := by
  rw [show 2 ^ 93 = 9903520314283042199192993792 by norm_num]
  exact mo_checkW_c21
set_option maxRecDepth 8192 in
theorem mo_checkW_c22 : mo_checkW 97 158456325028528675187087900672 4 = true := rfl
theorem mo_checkW_p22 : mo_checkW 97 (2 ^ 97) 4 = true := by
  rw [show 2 ^ 97 = 158456325028528675187087900672 by norm_num]
  exact mo_checkW_c22

theorem mo_checkW_ok : ∀ w : ℕ, 12 < w → w ≤ 100 →
    1 ≤ mo_iMin w ∧ mo_iMin w ≤ (w - 2) / 2 ∧ mo_fpB ≤ mo_fpLo w (mo_iMin w) 0 ∧
    ∀ i : ℕ, mo_iMin w < i → i ≤ (w - 2) / 2 →
      let r := w - 1 - i
      let m := mo_tMax w i
      let H := mo_fpHi w i m
      let Q := 2 ^ w - w + r + 1
      mo_fpB ≤ mo_fpLo w i (m + 1) ∧ H < mo_fpB ∧ w * r * mo_fpB < (mo_fpB - H) * Q := by
  intro w hw1 hw2
  by_cases h_57 : w < 57
  · by_cases h_33 : w < 33
    · by_cases h_21 : w < 21
      · by_cases h_17 : w < 17
        · exact mo_checkW_spec 13 4 mo_checkW_p1 w (by omega) (by omega)
        · exact mo_checkW_spec 17 4 mo_checkW_p2 w (by omega) (by omega)
      · by_cases h_25 : w < 25
        · exact mo_checkW_spec 21 4 mo_checkW_p3 w (by omega) (by omega)
        · by_cases h_29 : w < 29
          · exact mo_checkW_spec 25 4 mo_checkW_p4 w (by omega) (by omega)
          · exact mo_checkW_spec 29 4 mo_checkW_p5 w (by omega) (by omega)
    · by_cases h_45 : w < 45
      · by_cases h_37 : w < 37
        · exact mo_checkW_spec 33 4 mo_checkW_p6 w (by omega) (by omega)
        · by_cases h_41 : w < 41
          · exact mo_checkW_spec 37 4 mo_checkW_p7 w (by omega) (by omega)
          · exact mo_checkW_spec 41 4 mo_checkW_p8 w (by omega) (by omega)
      · by_cases h_49 : w < 49
        · exact mo_checkW_spec 45 4 mo_checkW_p9 w (by omega) (by omega)
        · by_cases h_53 : w < 53
          · exact mo_checkW_spec 49 4 mo_checkW_p10 w (by omega) (by omega)
          · exact mo_checkW_spec 53 4 mo_checkW_p11 w (by omega) (by omega)
  · by_cases h_77 : w < 77
    · by_cases h_65 : w < 65
      · by_cases h_61 : w < 61
        · exact mo_checkW_spec 57 4 mo_checkW_p12 w (by omega) (by omega)
        · exact mo_checkW_spec 61 4 mo_checkW_p13 w (by omega) (by omega)
      · by_cases h_69 : w < 69
        · exact mo_checkW_spec 65 4 mo_checkW_p14 w (by omega) (by omega)
        · by_cases h_73 : w < 73
          · exact mo_checkW_spec 69 4 mo_checkW_p15 w (by omega) (by omega)
          · exact mo_checkW_spec 73 4 mo_checkW_p16 w (by omega) (by omega)
    · by_cases h_89 : w < 89
      · by_cases h_81 : w < 81
        · exact mo_checkW_spec 77 4 mo_checkW_p17 w (by omega) (by omega)
        · by_cases h_85 : w < 85
          · exact mo_checkW_spec 81 4 mo_checkW_p18 w (by omega) (by omega)
          · exact mo_checkW_spec 85 4 mo_checkW_p19 w (by omega) (by omega)
      · by_cases h_93 : w < 93
        · exact mo_checkW_spec 89 4 mo_checkW_p20 w (by omega) (by omega)
        · by_cases h_97 : w < 97
          · exact mo_checkW_spec 93 4 mo_checkW_p21 w (by omega) (by omega)
          · exact mo_checkW_spec 97 4 mo_checkW_p22 w (by omega) (by omega)

end OMA_mo_80550_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_80550_R1_H1_R1.H1 := by
  intro w hw1 hw2 i r t s hw hi hir P A hlt _ hright heq
  change mo_P w t < A at hlt
  change (A - mo_P w t) * (s + r + 1) ≤ w * r * A at hright
  change mo_P w t * (s + r + 1) ^ w = mo_P w s * A at heq
  have h2pow : 2 ^ w ≤ s + w := mo_two_pow_le_of_eq w i r t s hw hi hir heq
  have hw_le_2pow : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
  have hr_eq : w - 1 - i = r := by omega
  have hQ_le : 2 ^ w - w + r + 1 ≤ s + r + 1 := by omega
  obtain ⟨_, _, hlo0, hspan⟩ := mo_checkW_ok w hw1 hw2
  have hB_pos : 0 < mo_fpB := by norm_num [mo_fpB]
  by_cases him : i ≤ mo_iMin w
  · have hsound0 := mo_fpLo_sound w (mo_iMin w) 0
    have him_ge : (0 + mo_iMin w + 1) ^ w ≤ mo_P w 0 := by
      have hm1 : mo_fpB * (0 + mo_iMin w + 1) ^ w ≤ mo_fpLo w (mo_iMin w) 0 * (0 + mo_iMin w + 1) ^ w :=
        Nat.mul_le_mul_right _ hlo0
      exact Nat.le_of_mul_le_mul_left (hm1.trans hsound0) hB_pos
    have hi_pow : (0 + i + 1) ^ w ≤ (0 + mo_iMin w + 1) ^ w := Nat.pow_le_pow_left (by omega) w
    have ht_ge := mo_ge_one_of_ge w i r 0 hw hi hir (hi_pow.trans him_ge) t (Nat.zero_le t)
    dsimp only [A] at hlt
    omega
  · have him_lt : mo_iMin w < i := lt_of_not_ge him
    have himax : i ≤ (w - 2) / 2 := by omega
    have hspan_i := hspan i him_lt himax
    rw [hr_eq] at hspan_i
    obtain ⟨hlo1, hH_lt, hkey⟩ := hspan_i
    set m := mo_tMax w i
    set H := mo_fpHi w i m
    set Q := 2 ^ w - w + r + 1
    have hm1_ge : (m + 1 + i + 1) ^ w ≤ mo_P w (m + 1) := by
      have hsound1 := mo_fpLo_sound w i (m + 1)
      have hm1 : mo_fpB * (m + 1 + i + 1) ^ w ≤ mo_fpLo w i (m + 1) * (m + 1 + i + 1) ^ w :=
        Nat.mul_le_mul_right _ hlo1
      exact Nat.le_of_mul_le_mul_left (hm1.trans hsound1) hB_pos
    have ht_le_m : t ≤ m := by
      by_contra! hm_lt_t
      have ht_ge := mo_ge_one_of_ge w i r (m + 1) hw hi hir hm1_ge t (by omega)
      dsimp only [A] at hlt
      omega
    have hm_lt : mo_P w m < (m + i + 1) ^ w := by
      have hsound_m := mo_fpHi_sound w i m
      have hH_mul : H * (m + i + 1) ^ w < mo_fpB * (m + i + 1) ^ w :=
        Nat.mul_lt_mul_of_pos_right hH_lt (Nat.pow_pos (by omega))
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hsound_m hH_mul)
    have hmono_t := mo_le_of_le_tMax w i r m hw hi hir hm_lt hm1_ge t ht_le_m
    have hBPt : mo_fpB * mo_P w t ≤ H * A := by
      have hm_pos : 0 < (m + i + 1) ^ w := Nat.pow_pos (by omega)
      have hsound_m := mo_fpHi_sound w i m
      have hc1 : (mo_fpB * mo_P w t) * (m + i + 1) ^ w ≤ (H * A) * (m + i + 1) ^ w := by
        calc (mo_fpB * mo_P w t) * (m + i + 1) ^ w
            = mo_fpB * (mo_P w t * (m + i + 1) ^ w) := by ring
        _ ≤ mo_fpB * (mo_P w m * A) := Nat.mul_le_mul_left _ hmono_t
        _ = (mo_fpB * mo_P w m) * A := by ring
        _ ≤ (H * (m + i + 1) ^ w) * A := Nat.mul_le_mul_right _ hsound_m
        _ = (H * A) * (m + i + 1) ^ w := by ring
      exact Nat.le_of_mul_le_mul_right hc1 hm_pos
    have hgap_A : (mo_fpB - H) * A ≤ mo_fpB * (A - mo_P w t) := by
      have heqB : (mo_fpB - H) * A + H * A = mo_fpB * A := by rw [← Nat.add_mul, Nat.sub_add_cancel hH_lt.le]
      have heqA : mo_fpB * (A - mo_P w t) + mo_fpB * mo_P w t = mo_fpB * A := by rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
      omega
    have hcontr : w * r * A < (A - mo_P w t) * Q := by
      have hc2 : (w * r * A) * mo_fpB < ((A - mo_P w t) * Q) * mo_fpB := by
        have hA_pos : 0 < A := Nat.pow_pos (by omega)
        calc (w * r * A) * mo_fpB
            = (w * r * mo_fpB) * A := by ring
        _ < ((mo_fpB - H) * Q) * A := Nat.mul_lt_mul_of_pos_right hkey hA_pos
        _ = ((mo_fpB - H) * A) * Q := by ring
        _ ≤ (mo_fpB * (A - mo_P w t)) * Q := Nat.mul_le_mul_right _ hgap_A
        _ = ((A - mo_P w t) * Q) * mo_fpB := by ring
      exact Nat.lt_of_mul_lt_mul_right hc2
    have hQ_mul : (A - mo_P w t) * Q ≤ (A - mo_P w t) * (s + r + 1) := Nat.mul_le_mul_left _ hQ_le
    omega
