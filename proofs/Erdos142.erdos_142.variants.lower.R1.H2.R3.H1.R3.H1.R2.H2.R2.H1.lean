import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2
import Mathlib

/-!
# Behrend lower bound on `Erdos142.r 3 N`

Every three-term-progression-free subset of `Finset.range N` shifts by `+1` into a
three-term-progression-free subset of `Finset.Icc 1 N`, yielding `rothNumberNat N ≤ Erdos142.r 3 N`.
Combining this with Mathlib's `Behrend.roth_lower_bound` proves
`N * exp (-4 * sqrt (log N)) ≤ r 3 N` for all `N`.
-/

namespace BehrendLowerR3

open Erdos142

lemma shift_isAPOfLengthFree_three {t : Finset ℕ} (ht : ThreeAPFree (t : Set ℕ)) :
    ((t.image (fun x => x + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ∞) := by
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < 3) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hTsing : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, hd0]
        rintro _ ⟨i, -, rfl⟩
        simp
      · exact Set.singleton_subset_iff.mpr (by simpa using hmem 0 (by decide))
    rw [hTsing] at hcard
    simp at hcard
  have hshift : ∀ i < 3, ∃ x ∈ t, x + 1 = a + i * d := by
    intro i hi
    have hmemS : a + i * d ∈ t.image (fun x => x + 1) := Finset.mem_coe.mp (hsub (hmem i hi))
    exact Finset.mem_image.mp hmemS
  obtain ⟨x0, hx0, e0⟩ := hshift 0 (by decide)
  obtain ⟨x1, hx1, e1⟩ := hshift 1 (by decide)
  obtain ⟨x2, hx2, e2⟩ := hshift 2 (by decide)
  have heq : x0 = x1 := ht (Finset.mem_coe.mpr hx0) (Finset.mem_coe.mpr hx1)
    (Finset.mem_coe.mpr hx2) (by omega)
  omega

lemma roth_le_r (N : ℕ) : rothNumberNat N ≤ Erdos142.r 3 N := by
  classical
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  let S : Finset ℕ := t.image (fun x => x + 1)
  have hSc : S.card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hxlt : x < N := Finset.mem_range.mp (ht hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree (3 : ℕ∞) :=
    shift_isAPOfLengthFree_three hfree
  rw [← hcard, ← hSc]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ⟨N, ?_⟩ ⟨S, hsub, hSfree, rfl⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

end BehrendLowerR3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have h1 := Behrend.roth_lower_bound (N := N)
  have h2 : (rothNumberNat N : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
    exact_mod_cast BehrendLowerR3.roth_le_r N
  exact h1.trans h2
