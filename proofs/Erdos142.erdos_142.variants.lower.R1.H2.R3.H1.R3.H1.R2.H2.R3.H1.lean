import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3

/-!
Lifting a `k`-AP-free subset `E ⊆ ZMod p` to `{1, ..., p}` via `x ↦ x.val + 1`, showing that
`|E| ≤ Erdos142.r k p`. Any `k`-AP in the lifted set has positive common difference `< p`,
hence projects modulo `p` to a nontrivial `k`-AP in `E`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3.H1 := by
  intro k p hk hp E hfree
  haveI : NeZero p := ⟨by omega⟩
  let E' : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hsub : E' ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hlt : x.val < p := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : E'.card = E.card :=
    Finset.card_image_of_injective E fun x y h => ZMod.val_injective p (by omega)
  have hAP : (E' : Set ℕ).IsAPOfLengthFree k := by
    intro t htE ht
    obtain ⟨a, d, hcard_t, hterms⟩ := ht
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ t := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd_pos : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : t = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard_t
      have hk1 : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 1 < k)
      exact hk1.ne (by simpa using hcard_t)
    have hbd (i : ℕ) (hi : i < k) : 1 ≤ a + i * d ∧ a + i * d ≤ p :=
      Finset.mem_Icc.mp (hsub (htE (hmem i hi)))
    have ha1 := hbd 0 (by omega)
    have ha2 := hbd 1 (by omega)
    have hd_lt : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hval
      omega
    exfalso
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    have hi_mem : a + i * d ∈ E' := htE (hmem i hi)
    obtain ⟨x, hxE, hx_eq⟩ := Finset.mem_image.mp hi_mem
    have hx_val : x.val = (a - 1) + i * d := by omega
    have hx_cast : x = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      rw [← ZMod.natCast_zmod_val x, hx_val]
      push_cast
      rfl
    rwa [← hx_cast]
  rw [← hcard]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 p)
  · exact ⟨E', hsub, hAP, rfl⟩
