import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R2

/-!
Gowers `U^4` non-uniformity for 5-AP-free subsets of `ZMod p`. A recursive `m`-step
Cauchy-Schwarz generalized von Neumann inequality (`gvn_ind`) bounds any `m`-term
linear form with pairwise distinct shifts by `(p ^ (2 * 2^m - (m + 1)) * U^m(f)) ^ (1 / 2^m)`.
Telescoping `1_E = f + α` on 5-APs and instantiating `m = 4` yields the `U^4` lower bound.
-/

open Finset

lemma sum_pow_two_pow_le {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) (X : ZMod p → ℝ),
      (∑ h : ZMod p, X h) ^ (2 ^ (m + 1)) ≤
        (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ h : ZMod p, X h ^ (2 ^ (m + 1))
  | 0, X => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p)) (fun _ => (1 : ℝ)) X
      have hcard : ∑ _h : ZMod p, (1 : ℝ) ^ 2 = (p : ℝ) := by simp
      simpa [pow_one, one_mul, hcard] using hcs
  | m + 1, X => by
      have ih := sum_pow_two_pow_le m X
      have hnn : 0 ≤ (∑ h : ZMod p, X h) ^ (2 ^ (m + 1)) := by
        rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul]
        exact sq_nonneg _
      have hsq : (∑ h : ZMod p, X h) ^ (2 ^ (m + 2)) ≤
          (p : ℝ) ^ (2 * (2 ^ (m + 1) - 1)) * (∑ h : ZMod p, X h ^ (2 ^ (m + 1))) ^ 2 := by
        calc (∑ h : ZMod p, X h) ^ (2 ^ (m + 2))
            = ((∑ h : ZMod p, X h) ^ (2 ^ (m + 1))) ^ 2 := by
              rw [show 2 ^ (m + 2) = 2 ^ (m + 1) * 2 by ring, pow_mul]
          _ ≤ ((p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ h : ZMod p, X h ^ (2 ^ (m + 1))) ^ 2 :=
              pow_le_pow_left₀ hnn ih 2
          _ = (p : ℝ) ^ (2 * (2 ^ (m + 1) - 1)) * (∑ h : ZMod p, X h ^ (2 ^ (m + 1))) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ (m + 1) - 1) 2]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
        (fun _ => (1 : ℝ)) (fun h => X h ^ (2 ^ (m + 1)))
      have hcard : ∑ _h : ZMod p, (1 : ℝ) ^ 2 = (p : ℝ) := by simp
      have hcs' : (∑ h : ZMod p, X h ^ (2 ^ (m + 1))) ^ 2 ≤
          (p : ℝ) * ∑ h : ZMod p, X h ^ (2 ^ (m + 2)) := by
        have hpow : ∑ h : ZMod p, (X h ^ (2 ^ (m + 1))) ^ 2 = ∑ h : ZMod p, X h ^ (2 ^ (m + 2)) :=
          Finset.sum_congr rfl fun h _ => by
            rw [← pow_mul, show 2 ^ (m + 1) * 2 = 2 ^ (m + 2) by ring]
        simpa only [one_mul, hcard, hpow] using hcs
      have hpow1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 2) - 1 := by
        rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring]
        omega
      calc (∑ h : ZMod p, X h) ^ (2 ^ (m + 2))
          ≤ (p : ℝ) ^ (2 * (2 ^ (m + 1) - 1)) * ((p : ℝ) * ∑ h : ZMod p, X h ^ (2 ^ (m + 2))) :=
            hsq.trans (mul_le_mul_of_nonneg_left hcs' (by positivity))
        _ = (p : ℝ) ^ (2 ^ (m + 2) - 1) * ∑ h : ZMod p, X h ^ (2 ^ (m + 2)) := by
            rw [← mul_assoc, ← pow_succ, hexp]

def uSum {p : ℕ} [NeZero p] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, f => ∑ x : ZMod p, f x
  | 1, f => ∑ h : ZMod p, ∑ x : ZMod p, f x * f (x + h)
  | m + 2, f => ∑ h : ZMod p, uSum (m + 1) (fun x => f x * f (x + h))

lemma uSum_succ {p : ℕ} [NeZero p] (m : ℕ) (hm : 1 ≤ m) (f : ZMod p → ℝ) :
    uSum (m + 1) f = ∑ h : ZMod p, uSum m (fun x => f x * f (x + h)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rfl

lemma uSum_one {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    uSum 1 f = (∑ x : ZMod p, f x) ^ 2 := by
  dsimp [uSum]
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft x)
    (fun h => f x * f (x + h)) (fun y => f x * f y) fun _ => rfl

lemma uSum_nonneg {p : ℕ} [NeZero p] : ∀ (m : ℕ), 1 ≤ m → ∀ (f : ZMod p → ℝ), 0 ≤ uSum m f
  | 0, hm, _ => by omega
  | 1, _, f => by rw [uSum_one]; exact sq_nonneg _
  | m + 2, _, f => by
      dsimp [uSum]
      exact Finset.sum_nonneg fun _ _ => uSum_nonneg (m + 1) (by omega) _

lemma gvn_ind {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (c : Fin m → ZMod p) (cf : ZMod p),
      (∀ i j, i ≠ j → c i ≠ c j) → (∀ i, c i ≠ cf) →
    ∀ (b : Fin m → ZMod p → ℝ) (f : ZMod p → ℝ),
      (∀ i x, |b i x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, (∏ i : Fin m, b i (x + c i * d)) * f (x + cf * d)) ^ (2 ^ m) ≤
        (p : ℝ) ^ (2 * 2 ^ m - (m + 1)) * uSum m f
  | 0, hm, _, _, _, _, _, _, _ => by omega
  | 1, _, c, cf, _, hcf, b, f, hb => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hne : cf - c 0 ≠ 0 := sub_ne_zero.mpr (hcf 0).symm
      have hS :
          ∑ x : ZMod p, ∑ d : ZMod p, (∏ i : Fin 1, b i (x + c i * d)) * f (x + cf * d) =
          (∑ y : ZMod p, b 0 y) * (∑ w : ZMod p, f w) := by
        rw [Finset.sum_comm]
        have hinner : ∀ d : ZMod p,
            ∑ x : ZMod p, (∏ i : Fin 1, b i (x + c i * d)) * f (x + cf * d) =
            ∑ y : ZMod p, b 0 y * f (y + (cf - c 0) * d) := by
          intro d
          refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ fun x => ?_
          rw [Fin.prod_univ_one]
          have e1 : x + cf * d = (x + c 0 * d) + (cf - c 0) * d := by ring
          change b 0 (x + c 0 * d) * f (x + cf * d) = b 0 (x + c 0 * d) * f ((x + c 0 * d) + (cf - c 0) * d)
          rw [e1]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        have hfw : ∀ y : ZMod p, ∑ d : ZMod p, b 0 y * f (y + (cf - c 0) * d) =
            b 0 y * ∑ w : ZMod p, f w := by
          intro y
          rw [← Finset.mul_sum]
          congr 1
          exact Fintype.sum_equiv ((Equiv.mulLeft₀ (cf - c 0) hne).trans (Equiv.addLeft y))
            _ _ fun _ => rfl
        simp_rw [hfw]
        exact (Finset.sum_mul _ _ _).symm
      have hb_sum : (∑ y : ZMod p, b 0 y) ^ 2 ≤ (p : ℝ) ^ 2 := by
        have habs : |∑ y : ZMod p, b 0 y| ≤ (p : ℝ) := by
          calc |∑ y : ZMod p, b 0 y| ≤ ∑ y : ZMod p, |b 0 y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun y _ => hb 0 y
            _ = (p : ℝ) := by simp
        calc (∑ y : ZMod p, b 0 y) ^ 2 = |∑ y : ZMod p, b 0 y| ^ 2 := (sq_abs _).symm
          _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [show (2 ^ 1 : ℕ) = 2 by norm_num, hS, mul_pow, ← uSum_one f,
        show 2 * 2 - (1 + 1) = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right hb_sum (uSum_nonneg 1 le_rfl f)
  | m + 2, _, c, cf, hcij, hcf, b, f, hb => by
      have hm1 : 1 ≤ m + 1 := by omega
      let c₀ : ZMod p := c 0
      let c' : Fin (m + 1) → ZMod p := fun i => c i.succ - c₀
      let cf' : ZMod p := cf - c₀
      have hc'ij : ∀ i j, i ≠ j → c' i ≠ c' j := by
        intro i j hij h
        apply hcij i.succ j.succ (Fin.succ_injective _ |>.ne hij)
        dsimp [c'] at h
        linear_combination h
      have hc'f : ∀ i, c' i ≠ cf' := by
        intro i h
        apply hcf i.succ
        dsimp [c', cf'] at h
        linear_combination h
      have hcf'0 : cf' ≠ 0 := sub_ne_zero.mpr (hcf 0).symm
      let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
        (∏ i : Fin (m + 2), b i (x + c i * d)) * f (x + cf * d)
      let I (y : ZMod p) : ℝ :=
        ∑ d : ZMod p, (∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d)
      have hS_eq : S = ∑ y : ZMod p, b 0 y * I y := by
        dsimp [S]
        rw [Finset.sum_comm]
        have hinner : ∀ d : ZMod p,
            ∑ x : ZMod p, (∏ i : Fin (m + 2), b i (x + c i * d)) * f (x + cf * d) =
            ∑ y : ZMod p, b 0 y * ((∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d)) := by
          intro d
          refine Fintype.sum_equiv (Equiv.addRight (c₀ * d))
            (fun x => (∏ i : Fin (m + 2), b i (x + c i * d)) * f (x + cf * d))
            (fun y => b 0 y * ((∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d)))
            fun x => ?_
          rw [Fin.prod_univ_succ]
          have hprod : ∏ i : Fin (m + 1), b i.succ (x + c i.succ * d) =
              ∏ i : Fin (m + 1), b i.succ ((x + c₀ * d) + c' i * d) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            congr 1; dsimp [c', c₀]; ring
          have ef : x + cf * d = (x + c₀ * d) + cf' * d := by dsimp [cf', c₀]; ring
          change (b 0 (x + c₀ * d) * ∏ i : Fin (m + 1), b i.succ (x + c i.succ * d)) * f (x + cf * d) =
            b 0 (x + c₀ * d) * ((∏ i : Fin (m + 1), b i.succ ((x + c₀ * d) + c' i * d)) *
              f ((x + c₀ * d) + cf' * d))
          rw [hprod, ef, mul_assoc]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      let B (h : ZMod p) (i : Fin (m + 1)) (z : ZMod p) : ℝ := b i.succ z * b i.succ (z + c' i * h)
      let F (h z : ZMod p) : ℝ := f z * f (z + cf' * h)
      let X (h : ZMod p) : ℝ :=
        ∑ y : ZMod p, ∑ d : ZMod p, (∏ i : Fin (m + 1), B h i (y + c' i * d)) * F h (y + cf' * d)
      have hB_bd : ∀ h i z, |B h i z| ≤ 1 := fun h i z => by
        dsimp [B]; rw [abs_mul]; exact mul_le_one₀ (hb _ _) (abs_nonneg _) (hb _ _)
      have hb0_sq : ∑ y : ZMod p, b 0 y ^ 2 ≤ (p : ℝ) := by
        calc ∑ y : ZMod p, b 0 y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) :=
              Finset.sum_le_sum fun y _ => by nlinarith [abs_le.mp (hb 0 y)]
          _ = (p : ℝ) := by simp
      have hCS : S ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, X h := by
        have hI2 : ∑ y : ZMod p, I y ^ 2 = ∑ h : ZMod p, X h := by
          have hy2 : ∀ y : ZMod p, I y ^ 2 = ∑ h : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin (m + 1), B h i (y + c' i * d)) * F h (y + cf' * d) := by
            intro y
            dsimp [I]
            rw [sq, Finset.sum_mul]
            have hstep : ∀ d : ZMod p,
                (∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d) *
                  ∑ d' : ZMod p, (∏ i : Fin (m + 1), b i.succ (y + c' i * d')) * f (y + cf' * d') =
                ∑ h : ZMod p, (∏ i : Fin (m + 1), B h i (y + c' i * d)) * F h (y + cf' * d) := by
              intro d
              rw [Finset.mul_sum]
              refine (Fintype.sum_equiv (Equiv.addLeft d)
                (fun h => (∏ i : Fin (m + 1), B h i (y + c' i * d)) * F h (y + cf' * d))
                (fun d' => (∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d) *
                  ((∏ i : Fin (m + 1), b i.succ (y + c' i * d')) * f (y + cf' * d')))
                fun h => ?_).symm
              change (∏ i : Fin (m + 1), B h i (y + c' i * d)) * F h (y + cf' * d) =
                (∏ i : Fin (m + 1), b i.succ (y + c' i * d)) * f (y + cf' * d) *
                  ((∏ i : Fin (m + 1), b i.succ (y + c' i * (d + h))) * f (y + cf' * (d + h)))
              have hprod : ∏ i : Fin (m + 1), B h i (y + c' i * d) =
                  (∏ i : Fin (m + 1), b i.succ (y + c' i * d)) *
                  (∏ i : Fin (m + 1), b i.succ (y + c' i * (d + h))) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ => ?_
                dsimp [B]
                have e : y + c' i * (d + h) = y + c' i * d + c' i * h := by ring
                rw [e]
              have eF : F h (y + cf' * d) = f (y + cf' * d) * f (y + cf' * (d + h)) := by
                dsimp [F]; congr 2; ring
              rw [hprod, eF]; ring
            simp_rw [hstep]
            exact Finset.sum_comm
          simp_rw [hy2]
          exact Finset.sum_comm
        rw [hS_eq, ← hI2]
        exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b 0) I).trans
          (mul_le_mul_of_nonneg_right hb0_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hpow : S ^ (2 ^ (m + 2)) ≤
          (p : ℝ) ^ (2 ^ (m + 1)) * ((p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ h : ZMod p, X h ^ (2 ^ (m + 1))) := by
        have hraise : (S ^ 2) ^ (2 ^ (m + 1)) ≤ ((p : ℝ) * ∑ h : ZMod p, X h) ^ (2 ^ (m + 1)) :=
          pow_le_pow_left₀ (sq_nonneg _) hCS (2 ^ (m + 1))
        have hleft : S ^ (2 ^ (m + 2)) = (S ^ 2) ^ (2 ^ (m + 1)) := by
          rw [← pow_mul, show 2 * 2 ^ (m + 1) = 2 ^ (m + 2) by ring]
        rw [hleft]
        refine hraise.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (sum_pow_two_pow_le m X) (by positivity)
      have hIH : ∑ h : ZMod p, X h ^ (2 ^ (m + 1)) ≤
          (p : ℝ) ^ (2 * 2 ^ (m + 1) - (m + 2)) * ∑ h : ZMod p, uSum (m + 1) (F h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        exact gvn_ind (m + 1) hm1 c' cf' hc'ij hc'f (B h) (F h) (hB_bd h)
      have hU : ∑ h : ZMod p, uSum (m + 1) (F h) = uSum (m + 2) f := by
        rw [uSum_succ (m + 1) hm1 f]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ cf' hcf'0)
          (fun h => uSum (m + 1) (F h))
          (fun h' => uSum (m + 1) (fun x => f x * f (x + h')))
          fun _ => rfl
      have hm_le : m + 2 ≤ 2 * 2 ^ (m + 1) := by
        clear * -
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ 2 (m + 1)]; omega
      have h1pow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hexp : 2 ^ (m + 1) + (2 ^ (m + 1) - 1) + (2 * 2 ^ (m + 1) - (m + 2)) =
          2 * 2 ^ (m + 2) - (m + 3) := by
        rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring]
        omega
      calc S ^ (2 ^ (m + 2))
          ≤ (p : ℝ) ^ (2 ^ (m + 1)) *
              ((p : ℝ) ^ (2 ^ (m + 1) - 1) * ((p : ℝ) ^ (2 * 2 ^ (m + 1) - (m + 2)) * uSum (m + 2) f)) := by
            refine hpow.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity))
            simpa only [hU] using hIH
        _ = (p : ℝ) ^ (2 ^ (m + 1) + (2 ^ (m + 1) - 1) + (2 * 2 ^ (m + 1) - (m + 2))) * uSum (m + 2) f := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        _ = (p : ℝ) ^ (2 * 2 ^ (m + 2) - (m + 3)) * uSum (m + 2) f := by rw [hexp]

lemma uSum_four_eq {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    uSum 4 f =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  dsimp [uSum]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
    Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rw [show x + h₄ + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ + h₄ by ring,
      show x + h₄ + h₃ + h₂ = x + h₂ + h₃ + h₄ by ring,
      show x + h₄ + h₃ + h₁ = x + h₁ + h₃ + h₄ by ring,
      show x + h₄ + h₂ + h₁ = x + h₁ + h₂ + h₄ by ring,
      show x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ by ring,
      show x + h₄ + h₃ = x + h₃ + h₄ by ring,
      show x + h₄ + h₂ = x + h₂ + h₄ by ring,
      show x + h₄ + h₁ = x + h₁ + h₄ by ring,
      show x + h₃ + h₂ = x + h₂ + h₃ by ring,
      show x + h₃ + h₁ = x + h₁ + h₃ by ring,
      show x + h₂ + h₁ = x + h₁ + h₂ by ring]
  ring

def vec4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R2.H1 := by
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
    have h1_ne_0 : (1 : ZMod p) ≠ 0 := zero_ne_one.symm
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
      have hα4 : α ^ 4 * (2 : ℝ) ≤ 1 / 8 := by
        nlinarith [pow_le_pow_left₀ hα0 hα_half 4]
      norm_num at hdense; linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_23 : α ≤ 2 / 3 := by
        dsimp [α]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; norm_num; linarith
      have hα4 : α ^ 4 * (3 : ℝ) ≤ 16 / 27 := by
        nlinarith [pow_le_pow_left₀ hα0 hα_23 4]
      norm_num at hdense; linarith
  have hcast_ne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
    intro a b ha hb hab h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hab hval
  let g : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hα_abs : ∀ _ : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα0]; exact hα1
  have hsum_g : ∑ x : ZMod p, g x = α * (p : ℝ) := by
    dsimp [g, α]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    field_simp [hp_pos.ne']
  have h5ap : ∑ x : ZMod p, ∑ d : ZMod p,
      g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) = α * (p : ℝ) := by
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
      have hx4 : g (x + 4 * d) ≠ 0 := fun h0 => hnz (by simp [h0])
      apply hfree
      refine ⟨x, d, hd, fun i hi => ?_⟩
      rcases i with _ | _ | _ | _ | _ | i
      · simpa using hmem _ hx0
      · simpa using hmem _ hx1
      · simpa using hmem _ hx2
      · simpa using hmem _ hx3
      · simpa using hmem _ hx4
      · omega
    · intro hz; exact (hz (Finset.mem_univ 0)).elim
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f x * g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * f (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * f (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * f (x + 3 * d) * g (x + 4 * d)
  let T₄ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * α * f (x + 4 * d)
  have htel : α * (p : ℝ) - α ^ 5 * (p : ℝ) ^ 2 = T₀ + T₁ + T₂ + T₃ + T₄ := by
    have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 5 = α ^ 5 * (p : ℝ) ^ 2 := by simp; ring
    have h5ap' : ∑ x : ZMod p, ∑ d : ZMod p,
        g x * g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) = α * (p : ℝ) := by
      simpa only [one_mul] using h5ap
    rw [← h5ap', ← hconst]
    dsimp [T₀, T₁, T₂, T₃, T₄]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    have hg_eq : ∀ z, g z = f z + α := fun z => by dsimp [g, f]; ring
    rw [hg_eq x, hg_eq (x + 1 * d), hg_eq (x + 2 * d), hg_eq (x + 3 * d), hg_eq (x + 4 * d)]
    ring
  have hbound : (α ^ 5 / 2) * (p : ℝ) ^ 2 ≤ |T₀| + |T₁| + |T₂| + |T₃| + |T₄| := by
    have h2_le : α * (p : ℝ) ≤ (α ^ 5 / 2) * (p : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hdense hα0]
    have hsum_neg : (α ^ 5 / 2) * (p : ℝ) ^ 2 ≤ -(T₀ + T₁ + T₂ + T₃ + T₄) := by linarith
    have htri : -(T₀ + T₁ + T₂ + T₃ + T₄) ≤ |T₀| + |T₁| + |T₂| + |T₃| + |T₄| := by
      linarith [neg_le_abs T₀, neg_le_abs T₁, neg_le_abs T₂, neg_le_abs T₃, neg_le_abs T₄]
    exact hsum_neg.trans htri
  have hcases : (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T₀| ∨ (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T₁| ∨
      (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T₂| ∨ (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T₃| ∨
      (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T₄| := by
    by_contra! h
    linarith
  have hpow_elim : ∀ T : ℝ, (α ^ 5 / 10) * (p : ℝ) ^ 2 ≤ |T| → T ^ 16 ≤ (p : ℝ) ^ 27 * uSum 4 f →
      (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
    intro T hT hU
    rw [← uSum_four_eq f]
    have hT16 : (p : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 ≤ T ^ 16 := by
      have h1 : ((α ^ 5 / 10) * (p : ℝ) ^ 2) ^ 16 ≤ |T| ^ 16 :=
        pow_le_pow_left₀ (by positivity) hT 16
      have h2 : |T| ^ 16 = T ^ 16 := by
        rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, pow_mul, sq_abs]
      calc (p : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 = ((α ^ 5 / 10) * (p : ℝ) ^ 2) ^ 16 := by ring
        _ ≤ |T| ^ 16 := h1
        _ = T ^ 16 := h2
    have h27 : (p : ℝ) ^ 27 * ((p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) ≤ (p : ℝ) ^ 27 * uSum 4 f := by
      calc (p : ℝ) ^ 27 * ((p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16)
          = (p : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 := by ring
        _ ≤ T ^ 16 := hT16
        _ ≤ (p : ℝ) ^ 27 * uSum 4 f := hU
    exact le_of_mul_le_mul_left h27 (by positivity)
  have happly : ∀ (T : ℝ) (a₀ a₁ a₂ a₃ af : ℕ) (b : Fin 4 → ZMod p → ℝ),
      a₀ < 5 → a₁ < 5 → a₂ < 5 → a₃ < 5 → af < 5 →
      (∀ i j : Fin 4, i ≠ j → vec4 a₀ a₁ a₂ a₃ i ≠ vec4 a₀ a₁ a₂ a₃ j) →
      (∀ i : Fin 4, vec4 a₀ a₁ a₂ a₃ i ≠ af) →
      (∀ i x, |b i x| ≤ 1) →
      T = ∑ x : ZMod p, ∑ d : ZMod p,
        (∏ i : Fin 4, b i (x + ((vec4 a₀ a₁ a₂ a₃ i : ℕ) : ZMod p) * d)) * f (x + (af : ZMod p) * d) →
      T ^ 16 ≤ (p : ℝ) ^ 27 * uSum 4 f := by
    intro T a₀ a₁ a₂ a₃ af b ha0 ha1 ha2 ha3 haf haij haif hb hTeq
    rw [hTeq]
    have hlt5 : ∀ i : Fin 4, vec4 a₀ a₁ a₂ a₃ i < 5 := fun i => by
      fin_cases i <;> [exact ha0; exact ha1; exact ha2; exact ha3]
    have hcij : ∀ i j : Fin 4, i ≠ j →
        ((vec4 a₀ a₁ a₂ a₃ i : ℕ) : ZMod p) ≠ ((vec4 a₀ a₁ a₂ a₃ j : ℕ) : ZMod p) := fun i j hij =>
      hcast_ne _ _ (hlt5 i) (hlt5 j) (haij i j hij)
    have hcf' : ∀ i : Fin 4, ((vec4 a₀ a₁ a₂ a₃ i : ℕ) : ZMod p) ≠ (af : ZMod p) := fun i =>
      hcast_ne _ _ (hlt5 i) haf (haif i)
    simpa only [show 2 ^ 4 = 16 by norm_num, show 2 * 2 ^ 4 - (4 + 1) = 27 by norm_num] using
      gvn_ind 4 (by omega) (fun i => ((vec4 a₀ a₁ a₂ a₃ i : ℕ) : ZMod p)) (af : ZMod p) hcij hcf' b f hb
  rcases hcases with h | h | h | h | h
  · refine hpow_elim T₀ h ?_
    refine happly T₀ 1 2 3 4 0 (vec4 g g g g) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (fun i x => by fin_cases i <;> exact hg1 x) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_four]; dsimp [vec4]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero]
    ring
  · refine hpow_elim T₁ h ?_
    refine happly T₁ 0 2 3 4 1 (vec4 (fun _ => α) g g g) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (fun i x => by fin_cases i <;> [exact hα_abs x; exact hg1 x; exact hg1 x; exact hg1 x]) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_four]; dsimp [vec4]; simp only [Nat.cast_one]; ring
  · refine hpow_elim T₂ h ?_
    refine happly T₂ 0 1 3 4 2 (vec4 (fun _ => α) (fun _ => α) g g) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (fun i x => by fin_cases i <;> [exact hα_abs x; exact hα_abs x; exact hg1 x; exact hg1 x]) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_four]; dsimp [vec4]; ring
  · refine hpow_elim T₃ h ?_
    refine happly T₃ 0 1 2 4 3 (vec4 (fun _ => α) (fun _ => α) (fun _ => α) g) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (fun i x => by fin_cases i <;> [exact hα_abs x; exact hα_abs x; exact hα_abs x; exact hg1 x]) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_four]; dsimp [vec4]; ring
  · refine hpow_elim T₄ h ?_
    refine happly T₄ 0 1 2 3 4 (vec4 (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (fun i x => by fin_cases i <;> exact hα_abs x) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_four]; dsimp [vec4]
