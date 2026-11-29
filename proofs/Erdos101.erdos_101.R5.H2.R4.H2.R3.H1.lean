import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R3

/-!
# Star-to-hypergraph collection and complete-4-line minimum-degree core peeling

Let `L0` be the finite set of all four-point lines of `V`. Since every `p ∈ W'` (`c * |V| ≤ |W'|`)
lies on at least `c * |V|` lines of `L0` and each line of `L0` contains exactly `4` points of `V`,
double counting yields `(c^2 / 4) * |V|^2 ≤ |L0|`. Repeatedly deleting any vertex `p ∈ A` incident
to fewer than `T = (c^2 / 8) * |V|` surviving lines preserves `l ∈ linesWithPointsFor 4 A` and
loses strictly fewer than `T` lines per deletion (`≤ T * |V| = (c^2 / 8) * |V|^2` total), leaving a
core `(V', L')` with `(c^2 / 8) * |V|^2 ≤ |L'|`, minimum degree at least `(c^2 / 8) * |V|`, and
`(3 * c^2 / 2) * |V|^2 ≤ 12 * |L'| ≤ |V'|^2`.
-/

namespace BarycentricCorePeeling

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma filter_split_card {α : Type*} (S : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x) :
    (S.filter N).card + (S.filter P).card = S.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ S, ((if N x then 1 else 0) + if P x then 1 else 0)
      = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x _ => by
          have := hPN x
          split_ifs <;> tauto
    _ = S.card := by simp

lemma peel_step_ineq {α : Type*} (L0 L : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x)
    (T : ℝ) (k n : ℕ) (hk : 0 < k)
    (hdrop : ((L.filter P).card : ℝ) < T)
    (hinv : (L0.card : ℝ) + T * (k : ℝ) ≤ (L.card : ℝ) + T * (n : ℝ)) :
    (L0.card : ℝ) + T * ((k - 1 : ℕ) : ℝ) ≤
      ((L.filter N).card : ℝ) + T * (n : ℝ) := by
  have hsplit : ((L.filter N).card : ℝ) + ((L.filter P).card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast filter_split_card L P N hPN
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  nlinarith

lemma peel_core (V : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (T : ℝ) (k : ℕ) :
    ∀ (A : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      A.card = k →
      A ⊆ V →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (A : Set ℝ²)) →
      (L0.card : ℝ) + T * (A.card : ℝ) ≤ (L.card : ℝ) + T * (V.card : ℝ) →
      ∃ (V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ V ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
        (L0.card : ℝ) + T * (V'.card : ℝ) ≤ (L'.card : ℝ) + T * (V.card : ℝ) ∧
        (∀ p ∈ V', T ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A L hk hAV hL hinv
    by_cases hdeg : ∀ p ∈ A, T ≤ ((L.filter (fun l => p ∈ l)).card : ℝ)
    · exact ⟨A, L, hAV, hL, hinv, hdeg⟩
    · push Not at hdeg
      obtain ⟨p, hpA, hlt⟩ := hdeg
      have hcard_er : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hpA
      have hk' : (A.erase p).card = k - 1 := by omega
      let L' : Finset (AffineSubspace ℝ ℝ²) := L.filter (fun l => p ∉ l)
      have hL' : ∀ l ∈ L', l ∈ linesWithPointsFor 4 ((A.erase p : Finset ℝ²) : Set ℝ²) := by
        intro l hl'
        obtain ⟨hlL, hpnot⟩ := Finset.mem_filter.mp hl'
        refine OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset
          (Finset.erase_subset p A) (hL l hlL) ?_
        intro q hq
        obtain ⟨hqA, hql⟩ := Finset.mem_filter.mp hq
        have hqp : q ≠ p := fun heq => hpnot (heq ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqp, hqA⟩
      have hinv' : (L0.card : ℝ) + T * ((A.erase p).card : ℝ) ≤ (L'.card : ℝ) + T * (V.card : ℝ) := by
        rw [hk']
        exact peel_step_ineq L0 L (fun l => p ∈ l) (fun l => p ∉ l)
          (fun _ => Iff.rfl) T k V.card (by omega) hlt (hk ▸ hinv)
      exact ih (k - 1) (by omega) (A.erase p) L' hk'
        ((Finset.erase_subset p A).trans hAV) hL' hinv'

end BarycentricCorePeeling

open EuclideanGeometry Finset BarycentricCorePeeling
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3.H1 := by
  intro c hc _ V W' hW'V _ hdeg hW'card
  let L0 : Finset (AffineSubspace ℝ ℝ²) := (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset
  have hL0 : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun l hl =>
    (Set.Finite.mem_toFinset _).mp hl
  have hdegL0 : ∀ p ∈ W', c * (V.card : ℝ) ≤ ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
    intro p hp
    obtain ⟨A, hAc, hA⟩ := hdeg p hp
    have hsub : A ⊆ L0.filter (fun l => p ∈ l) := by
      intro l hl
      obtain ⟨hpl, hl4⟩ := hA l hl
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hl4, hpl⟩
    have hle : (A.card : ℝ) ≤ ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hAc.trans hle
  have hsum_lb : (W'.card : ℝ) * (c * (V.card : ℝ)) ≤
      ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
    calc (W'.card : ℝ) * (c * (V.card : ℝ))
        = ∑ _p ∈ W', (c * (V.card : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) :=
          Finset.sum_le_sum fun p hp => hdegL0 p hp
  have hsum_le_V : ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) ≤
      ∑ p ∈ V, ((L0.filter (fun l => p ∈ l)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hW'V fun _ _ _ => Nat.cast_nonneg _
  have hsum_nat : ∑ p ∈ V, (L0.filter (fun l => p ∈ l)).card = 4 * L0.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ l ∈ L0, ∑ p ∈ V, (if p ∈ l then 1 else 0)
        = ∑ l ∈ L0, (V.filter (fun p => p ∈ l)).card := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _l ∈ L0, 4 := Finset.sum_congr rfl fun l hl =>
            OMA.R_Erdos101_erdos_101_R5.four_points (hL0 l hl)
      _ = 4 * L0.card := by simp [mul_comm]
  have hsum_ub : ∑ p ∈ V, ((L0.filter (fun l => p ∈ l)).card : ℝ) = 4 * (L0.card : ℝ) := by
    have hcast : ((∑ p ∈ V, (L0.filter (fun l => p ∈ l)).card : ℕ) : ℝ) = ((4 * L0.card : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    push_cast at hcast
    exact hcast
  have hL0_dense : (c ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ (L0.card : ℝ) := by
    have hcV_nonneg : 0 ≤ c * (V.card : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
    have hsq : c ^ 2 * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) * (c * (V.card : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hW'card hcV_nonneg
      linarith
    linarith
  let T : ℝ := (c ^ 2 / 8) * (V.card : ℝ)
  obtain ⟨V', L', hV'V, hL', hinv, hdegV'⟩ :=
    peel_core V L0 T V.card V L0 rfl Subset.rfl hL0 le_rfl
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hL'_dense : (c ^ 2 / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hTV' : 0 ≤ T * (V'.card : ℝ) := mul_nonneg hT_nonneg (Nat.cast_nonneg _)
    have hTV : T * (V.card : ℝ) = (c ^ 2 / 8) * (V.card : ℝ) ^ 2 := by dsimp [T]; ring
    nlinarith
  have hV'_dense : (3 * c ^ 2 / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 := by
    have hpack : 12 * L'.card ≤ V'.card * (V'.card - 1) :=
      OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3.four_line_pair_packing hL'
    have hsq : V'.card * (V'.card - 1) ≤ V'.card ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left V'.card (Nat.sub_le V'.card 1)
    have hcast : ((12 * L'.card : ℕ) : ℝ) ≤ ((V'.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpack.trans hsq
    push_cast at hcast
    linarith
  exact ⟨V', L', hV'V, hL', hL'_dense, hV'_dense, hdegV'⟩
