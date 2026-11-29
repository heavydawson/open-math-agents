import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1
import Mathlib

/-!
# Evaluation-functional sampling bound for bivariate polynomials of degree at most `d`

Let `V` be the subspace of `MvPolynomial (Fin 2) ℝ` of total degree at most `d`, so
`finrank ℝ V ≤ (d + 1) ^ 2 = k`. For a sampled tuple `s : Fin k → ↥Q`, define the nested
kernels `K_m(s) = {P ∈ V | ∀ j < m, eval (f (s j)) P = 0}`. If `K_k(s) ≠ ⊥`, then since
`finrank ℝ (K_0(s)) ≤ k` and `finrank ℝ (K_k(s)) ≥ 1`, there must exist some index `i : Fin k`
where `K_i(s) ≠ ⊥` and `eval (f (s i))` vanishes on `K_i(s)` (otherwise the dimension drops by
at least `1` at every step). For fixed `i` and fixed coordinates `j ≠ i`, picking a nonzero
polynomial `P ∈ K_i` shows that if every nonzero `P ∈ V` vanishes on fewer than `(η / k) * |Q|`
points of `Q`, then fewer than `(η / k) * |Q| ^ k` tuples fail at step `i`. Summing over all
`i : Fin k` contradicts the lower bound `η * |Q| ^ k`.
-/

namespace EvalSamplingBound

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Submodule of bivariate real polynomials of total degree at most `d`. -/
def degSubmodule (d : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {P | P.totalDegree ≤ d}
  add_mem' {P Q} hP hQ := (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)
  zero_mem' := by simp
  smul_mem' c {P} hP := (MvPolynomial.totalDegree_smul_le c P).trans hP

/-- Spanning submodule of monomials `X 0 ^ a * X 1 ^ b` with `a, b ≤ d`. -/
noncomputable def boxSubmodule (d : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  Submodule.span ℝ (Set.range fun ab : Fin (d + 1) × Fin (d + 1) =>
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (ab.1 : ℕ) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (ab.2 : ℕ))

lemma degSubmodule_le_boxSubmodule (d : ℕ) : degSubmodule d ≤ boxSubmodule d := by
  intro P hP
  change P.totalDegree ≤ d at hP
  rw [MvPolynomial.as_sum P]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsum : s 0 + s 1 ≤ d := by
    have hle : s.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    have heq : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hmon : MvPolynomial.monomial s (MvPolynomial.coeff s P) =
      (MvPolynomial.coeff s P) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (s 0) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (s 1)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Algebra.smul_def]
    rfl
  rw [hmon]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), rfl⟩

lemma finiteDimensional_boxSubmodule (d : ℕ) : FiniteDimensional ℝ (boxSubmodule d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

lemma finiteDimensional_degSubmodule (d : ℕ) : FiniteDimensional ℝ (degSubmodule d) := by
  have : FiniteDimensional ℝ (boxSubmodule d) := finiteDimensional_boxSubmodule d
  let f : degSubmodule d →ₗ[ℝ] boxSubmodule d := Submodule.inclusion (degSubmodule_le_boxSubmodule d)
  exact FiniteDimensional.of_injective f (Submodule.inclusion_injective _)

lemma finrank_degSubmodule_le (d : ℕ) :
    Module.finrank ℝ (degSubmodule d) ≤ (d + 1) ^ 2 := by
  have : FiniteDimensional ℝ (boxSubmodule d) := finiteDimensional_boxSubmodule d
  have h1 : Module.finrank ℝ (degSubmodule d) ≤ Module.finrank ℝ (boxSubmodule d) :=
    Submodule.finrank_mono (degSubmodule_le_boxSubmodule d)
  have h2 : Module.finrank ℝ (boxSubmodule d) ≤ (d + 1) ^ 2 := by
    have hspan := finrank_span_le_card (R := ℝ)
      (Set.range fun ab : Fin (d + 1) × Fin (d + 1) =>
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (ab.1 : ℕ) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (ab.2 : ℕ))
    have hcard : (Set.range fun ab : Fin (d + 1) × Fin (d + 1) =>
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (ab.1 : ℕ) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (ab.2 : ℕ)).toFinset.card ≤ (d + 1) ^ 2 := by
      rw [Set.toFinset_card]
      calc Fintype.card _ ≤ Fintype.card (Fin (d + 1) × Fin (d + 1)) :=
            Fintype.card_range_le _
        _ = (d + 1) ^ 2 := by simp [pow_two]
    exact hspan.trans hcard
  exact h1.trans h2

/-- Point evaluation as a linear functional on `degSubmodule d`. -/
noncomputable def evalLin (d : ℕ) (v : Fin 2 → ℝ) : degSubmodule d →ₗ[ℝ] ℝ where
  toFun P := MvPolynomial.eval v P.1
  map_add' P Q := map_add (MvPolynomial.eval v) P.1 Q.1
  map_smul' r P := by
    change MvPolynomial.eval v (r • P.1) = r * MvPolynomial.eval v P.1
    simp [Algebra.smul_def]

/-- Prefix kernel after `m` evaluations along a tuple `s : Fin k → ↥Q`. -/
noncomputable def prefixKer {d k : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²) (s : Fin k → ↥Q) (m : ℕ) :
    Submodule ℝ (degSubmodule d) :=
  ⨅ (j : Fin k) (_ : j.1 < m), LinearMap.ker (evalLin d (fun r => f (s j).1 r))

lemma mem_prefixKer {d k : ℕ} {Q : Finset ℝ²} {f : ℝ² → ℝ²} {s : Fin k → ↥Q} {m : ℕ}
    {P : degSubmodule d} :
    P ∈ prefixKer f s m ↔ ∀ j : Fin k, j.1 < m → MvPolynomial.eval (fun r => f (s j).1 r) P.1 = 0 := by
  simp [prefixKer, evalLin]

lemma prefixKer_zero {d k : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²) (s : Fin k → ↥Q) :
    prefixKer (d := d) f s 0 = ⊤ := by
  ext P
  simp [mem_prefixKer]

lemma prefixKer_succ {d k : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²) (s : Fin k → ↥Q)
    {m : ℕ} (hm : m < k) :
    prefixKer (d := d) f s (m + 1) =
      prefixKer (d := d) f s m ⊓ LinearMap.ker (evalLin d (fun r => f (s ⟨m, hm⟩).1 r)) := by
  ext P
  simp only [mem_prefixKer, Submodule.mem_inf, LinearMap.mem_ker, evalLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor
  · intro h
    refine ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact h1 j hlt
    · have hj_eq : j = ⟨m, hm⟩ := Fin.ext heq
      rw [hj_eq]
      exact h2

/-- If `prefixKer f s k ≠ ⊥` where `k = (d + 1) ^ 2`, some step fails to decrease dimension. -/
lemma exists_stall_step {d : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²)
    (s : Fin ((d + 1) ^ 2) → ↥Q)
    (hne : prefixKer (d := d) f s ((d + 1) ^ 2) ≠ ⊥) :
    ∃ i : Fin ((d + 1) ^ 2),
      prefixKer (d := d) f s i.1 ≠ ⊥ ∧
      ∀ P ∈ prefixKer (d := d) f s i.1,
        MvPolynomial.eval (fun r => f (s i).1 r) P.1 = 0 := by
  have : FiniteDimensional ℝ (degSubmodule d) := finiteDimensional_degSubmodule d
  by_contra hno
  push Not at hno
  have hdrop : ∀ m : ℕ, m ≤ (d + 1) ^ 2 →
      prefixKer (d := d) f s m = ⊥ ∨
      Module.finrank ℝ (prefixKer (d := d) f s m) + m ≤ Module.finrank ℝ (degSubmodule d) := by
    intro m
    induction m with
    | zero =>
      intro _
      right
      rw [prefixKer_zero, finrank_top]
      omega
    | succ m ih =>
      intro hms
      have hm : m < (d + 1) ^ 2 := by omega
      rcases ih (by omega) with hbot | hrank
      · left
        rw [prefixKer_succ f s hm, hbot, bot_inf_eq]
      · by_cases hbotm : prefixKer (d := d) f s m = ⊥
        · left
          rw [prefixKer_succ f s hm, hbotm, bot_inf_eq]
        · right
          obtain ⟨P, hPm, hPnz⟩ := hno ⟨m, hm⟩ hbotm
          have hlt : prefixKer (d := d) f s (m + 1) < prefixKer (d := d) f s m := by
            rw [prefixKer_succ f s hm]
            refine lt_of_le_of_ne inf_le_left ?_
            intro heq
            have hmem : P ∈ prefixKer (d := d) f s m ⊓
                LinearMap.ker (evalLin d (fun r => f (s ⟨m, hm⟩).1 r)) := heq.symm ▸ hPm
            exact hPnz hmem.2
          have hflt : Module.finrank ℝ (prefixKer (d := d) f s (m + 1)) <
              Module.finrank ℝ (prefixKer (d := d) f s m) :=
            Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases hdrop ((d + 1) ^ 2) le_rfl with hbot | hrank
  · exact hne hbot
  · have hle : Module.finrank ℝ (degSubmodule d) ≤ (d + 1) ^ 2 := finrank_degSubmodule_le d
    have hz : Module.finrank ℝ (prefixKer (d := d) f s ((d + 1) ^ 2)) = 0 := by omega
    exact hne (Submodule.finrank_eq_zero.mp hz)

/-- Split a function `Fin k → α` into its value at `i` and its values away from `i`. -/
def splitAt {k : ℕ} {α : Type*} (i : Fin k) : (Fin k → α) ≃ α × ({j : Fin k // j ≠ i} → α) where
  toFun s := (s i, fun j => s j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv s := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv p := by
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.2]

lemma card_ne_subtype {k : ℕ} (i : Fin k) : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
  have h : Fintype.card {j : Fin k // j ≠ i} = (Finset.univ.erase i).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext j
    simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Prefix kernel depending only on coordinates `j ≠ i`. -/
noncomputable def prefixKerRest {d k : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²) (i : Fin k)
    (t : {j : Fin k // j ≠ i} → ↥Q) : Submodule ℝ (degSubmodule d) :=
  ⨅ (j : Fin k) (hj : j.1 < i.1),
    LinearMap.ker (evalLin d (fun r => f (t ⟨j, Fin.ne_of_lt hj⟩).1 r))

lemma prefixKer_splitAt_symm {d k : ℕ} {Q : Finset ℝ²} (f : ℝ² → ℝ²) (i : Fin k)
    (q : ↥Q) (t : {j : Fin k // j ≠ i} → ↥Q) :
    prefixKer (d := d) f ((splitAt i).symm (q, t)) i.1 = prefixKerRest f i t := by
  ext P
  simp only [mem_prefixKer, prefixKerRest, Submodule.mem_iInf, LinearMap.mem_ker, evalLin,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h j hj
    have hne : j ≠ i := Fin.ne_of_lt hj
    have hval := h j hj
    simpa [splitAt, hne] using hval
  · intro h j hj
    have hne : j ≠ i := Fin.ne_of_lt hj
    have hval := h j hj
    simpa [splitAt, hne] using hval

end EvalSamplingBound

open EuclideanGeometry MvPolynomial EvalSamplingBound in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1.H2 := by
  intro d η hη Q f
  dsimp only
  set k : ℕ := (d + 1) ^ 2
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  intro hbad
  by_cases hQ : Q = ∅
  · subst hQ
    refine ⟨1, one_ne_zero, MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
    simp
  have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQne.card_pos
  by_contra hnone
  push Not at hnone
  let S : Finset (Fin k → ↥Q) :=
    Finset.univ.filter fun s =>
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        ∀ i, MvPolynomial.eval (fun j => f (s i) j) P = 0
  let B (i : Fin k) : Finset (Fin k → ↥Q) :=
    Finset.univ.filter fun s =>
      prefixKer (d := d) f s i.1 ≠ ⊥ ∧
        ∀ P ∈ prefixKer (d := d) f s i.1,
          MvPolynomial.eval (fun r => f (s i).1 r) P.1 = 0
  have hSsub : S ⊆ Finset.univ.biUnion B := by
    intro s hs
    obtain ⟨P, hPnz, hPdeg, hPvan⟩ := (Finset.mem_filter.mp hs).2
    have hne : prefixKer (d := d) f s k ≠ ⊥ := by
      intro hbot
      have hmem : (⟨P, hPdeg⟩ : degSubmodule d) ∈ prefixKer (d := d) f s k := by
        rw [mem_prefixKer]
        intro j _
        exact hPvan j
      rw [hbot, Submodule.mem_bot] at hmem
      exact hPnz (congrArg Subtype.val hmem)
    obtain ⟨i, hi1, hi2⟩ := exists_stall_step f s hne
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi1, hi2⟩⟩
  have hBi_lt : ∀ i : Fin k, ((B i).card : ℝ) < (η / (k : ℝ)) * (Q.card : ℝ) ^ k := by
    intro i
    have hcard_eq : (B i).card =
        ∑ t : ({j : Fin k // j ≠ i} → ↥Q),
          ((Finset.univ : Finset ↥Q).filter fun q =>
            prefixKerRest (d := d) f i t ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i t,
                MvPolynomial.eval (fun r => f q.1 r) P.1 = 0).card := by
      have hbij : (B i).card =
          ((Finset.univ : Finset (↥Q × ({j : Fin k // j ≠ i} → ↥Q))).filter fun qt =>
            prefixKerRest (d := d) f i qt.2 ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i qt.2,
                MvPolynomial.eval (fun r => f qt.1.1 r) P.1 = 0).card := by
        refine Finset.card_bij (fun s _ => splitAt i s) ?_ ?_ ?_
        · intro s hs
          have hmem := (Finset.mem_filter.mp hs).2
          have hsym : (splitAt i).symm (splitAt i s) = s := (splitAt i).left_inv s
          have hker : prefixKerRest (d := d) f i (splitAt i s).2 = prefixKer (d := d) f s i.1 := by
            rw [← prefixKer_splitAt_symm f i (splitAt i s).1 (splitAt i s).2, hsym]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hker]
          exact hmem
        · intro s₁ _ s₂ _ heq
          exact (splitAt i).injective heq
        · intro qt hqt
          have hmem := (Finset.mem_filter.mp hqt).2
          refine ⟨(splitAt i).symm qt, ?_, (splitAt i).right_inv qt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [prefixKer_splitAt_symm f i qt.1 qt.2]
          have hsi : (splitAt i).symm qt i = qt.1 := by simp [splitAt]
          simpa [hsi] using hmem
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    have hterm_lt : ∀ t : ({j : Fin k // j ≠ i} → ↥Q),
        (((Finset.univ : Finset ↥Q).filter fun q =>
            prefixKerRest (d := d) f i t ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i t,
                MvPolynomial.eval (fun r => f q.1 r) P.1 = 0).card : ℝ) <
          (η / (k : ℝ)) * (Q.card : ℝ) := by
      intro t
      by_cases hbot : prefixKerRest (d := d) f i t = ⊥
      · have hemp : ((Finset.univ : Finset ↥Q).filter fun q =>
            prefixKerRest (d := d) f i t ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i t,
                MvPolynomial.eval (fun r => f q.1 r) P.1 = 0) = ∅ := by
          ext q; simp [hbot]
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨P, hPt, hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hPval_ne : P.1 ≠ 0 := fun h => hPne (Subtype.ext h)
        have hle_sub : ((Finset.univ : Finset ↥Q).filter fun q =>
            prefixKerRest (d := d) f i t ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i t,
                MvPolynomial.eval (fun r => f q.1 r) P.1 = 0).card ≤
            (Q.filter fun q => MvPolynomial.eval (fun r => f q r) P.1 = 0).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro q hq
            have hq2 := (Finset.mem_filter.mp hq).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨q.2, hq2.2 P hPt⟩)
          · intro q₁ _ q₂ _ heq
            exact Subtype.ext heq
        have hle_real : (((Finset.univ : Finset ↥Q).filter fun q =>
            prefixKerRest (d := d) f i t ≠ ⊥ ∧
              ∀ P ∈ prefixKerRest (d := d) f i t,
                MvPolynomial.eval (fun r => f q.1 r) P.1 = 0).card : ℝ) ≤
            ((Q.filter fun q => MvPolynomial.eval (fun r => f q r) P.1 = 0).card : ℝ) := by
          exact_mod_cast hle_sub
        exact lt_of_le_of_lt hle_real (hnone P.1 hPval_ne P.2)
    have : Nonempty ↥Q := hQne.coe_sort
    have huniv_ne : (Finset.univ : Finset ({j : Fin k // j ≠ i} → ↥Q)).Nonempty :=
      Finset.univ_nonempty
    rw [hcard_eq, Nat.cast_sum]
    calc
      ∑ t : ({j : Fin k // j ≠ i} → ↥Q),
          (((Finset.univ : Finset ↥Q).filter fun q =>
              prefixKerRest (d := d) f i t ≠ ⊥ ∧
                ∀ P ∈ prefixKerRest (d := d) f i t,
                  MvPolynomial.eval (fun r => f q.1 r) P.1 = 0).card : ℝ)
        < ∑ _t : ({j : Fin k // j ≠ i} → ↥Q), (η / (k : ℝ)) * (Q.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty huniv_ne (fun t _ => hterm_lt t)
      _ = ((Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℕ) : ℝ) *
            ((η / (k : ℝ)) * (Q.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (η / (k : ℝ)) * (Q.card : ℝ) ^ k := by
          rw [Fintype.card_fun, card_ne_subtype i, Fintype.card_coe]
          push_cast
          have hpow : (Q.card : ℝ) ^ (k - 1) * (Q.card : ℝ) = (Q.card : ℝ) ^ k := by
            rw [← pow_succ, Nat.sub_add_cancel hk_pos]
          calc (Q.card : ℝ) ^ (k - 1) * ((η / (k : ℝ)) * (Q.card : ℝ))
              = (η / (k : ℝ)) * ((Q.card : ℝ) ^ (k - 1) * (Q.card : ℝ)) := by ring
            _ = (η / (k : ℝ)) * (Q.card : ℝ) ^ k := by rw [hpow]
  have hS_le : (S.card : ℝ) ≤ ∑ i : Fin k, ((B i).card : ℝ) := by
    have hnat : S.card ≤ ∑ i : Fin k, (B i).card :=
      (Finset.card_le_card hSsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hFin_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  have hS_lt : (S.card : ℝ) < η * (Q.card : ℝ) ^ k := by
    calc (S.card : ℝ)
        ≤ ∑ i : Fin k, ((B i).card : ℝ) := hS_le
      _ < ∑ _i : Fin k, (η / (k : ℝ)) * (Q.card : ℝ) ^ k :=
          Finset.sum_lt_sum_of_nonempty hFin_ne (fun i _ => hBi_lt i)
      _ = (k : ℝ) * ((η / (k : ℝ)) * (Q.card : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = η * (Q.card : ℝ) ^ k := by
          field_simp [hk_real_pos.ne']
  exact not_lt_of_ge hbad hS_lt
