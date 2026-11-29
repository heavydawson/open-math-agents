import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R3

/-!
# Iterative 4-partite ordered-tuple minimum-degree peeling

Given a 4-partite family `Q ⊆ V0 × V1 × V2 × V3` on pairwise disjoint `V0, V1, V2, V3 ⊆ V` with
`ρ * |V| ^ 2 ≤ |Q|`, repeatedly erase any point `p ∈ Ai` whose `Q'`-degree falls below
`T = (ρ / 4) * |V|`, removing its incident tuples from `Q'`. Each vertex deletion loses strictly
fewer than `T` tuples, and initially `|V0| + |V1| + |V2| + |V3| ≤ |V|`, so at most `T * |V| =
(ρ / 4) * |V| ^ 2` tuples are lost in total. Thus the surviving core satisfies `(3 * ρ / 4) * |V| ^ 2
≤ |Q'|`, every vertex has degree at least `(ρ / 4) * |V|`, and pairwise two-coordinate uniqueness of
`Q` gives `(ρ / 4) * |V| ≤ |Ai|` for each part.
-/

namespace OrderedTuplePeeling

open EuclideanGeometry Finset
open scoped Classical

lemma filter_split_card {α : Type*} (S : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x) :
    (S.filter N).card + (S.filter P).card = S.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ S, ((if N x then 1 else 0) + if P x then 1 else 0)
      = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x _ => by
          have := hPN x
          split_ifs <;> tauto
    _ = S.card := by simp

lemma peel_step_ineq {α : Type*} (Q Q' : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x)
    (T : ℝ) (k M : ℕ) (hk : 0 < k)
    (hdrop : ((Q'.filter P).card : ℝ) < T)
    (hinv : (Q.card : ℝ) + T * (k : ℝ) ≤ (Q'.card : ℝ) + T * (M : ℝ)) :
    (Q.card : ℝ) + T * ((k - 1 : ℕ) : ℝ) ≤
      ((Q'.filter N).card : ℝ) + T * (M : ℝ) := by
  have hsplit : ((Q'.filter N).card : ℝ) + ((Q'.filter P).card : ℝ) = (Q'.card : ℝ) := by
    exact_mod_cast filter_split_card Q' P N hPN
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  nlinarith

lemma peel_core (V0 V1 V2 V3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (T : ℝ) (M k : ℕ) :
    ∀ (A0 A1 A2 A3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A0.card + A1.card + A2.card + A3.card = k →
      A0 ⊆ V0 → A1 ⊆ V1 → A2 ⊆ V2 → A3 ⊆ V3 → Q' ⊆ Q →
      (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3) →
      (Q.card : ℝ) + T * ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) ≤
        (Q'.card : ℝ) + T * (M : ℝ) →
      ∃ (B0 B1 B2 B3 : Finset ℝ²) (Q'' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        B0 ⊆ V0 ∧ B1 ⊆ V1 ∧ B2 ⊆ V2 ∧ B3 ⊆ V3 ∧ Q'' ⊆ Q ∧
        (∀ q ∈ Q'', q.1 ∈ B0 ∧ q.2.1 ∈ B1 ∧ q.2.2.1 ∈ B2 ∧ q.2.2.2 ∈ B3) ∧
        (Q.card : ℝ) + T * ((B0.card + B1.card + B2.card + B3.card : ℕ) : ℝ) ≤
          (Q''.card : ℝ) + T * (M : ℝ) ∧
        (∀ p ∈ B0, T ≤ ((Q''.filter (fun q => q.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B1, T ≤ ((Q''.filter (fun q => q.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B2, T ≤ ((Q''.filter (fun q => q.2.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B3, T ≤ ((Q''.filter (fun q => q.2.2.2 = p)).card : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A0 A1 A2 A3 Q' hsum hA0 hA1 hA2 hA3 hQQ' hmem hinv
    by_cases d0 : ∀ p ∈ A0, T ≤ ((Q'.filter (fun q => q.1 = p)).card : ℝ)
    · by_cases d1 : ∀ p ∈ A1, T ≤ ((Q'.filter (fun q => q.2.1 = p)).card : ℝ)
      · by_cases d2 : ∀ p ∈ A2, T ≤ ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ)
        · by_cases d3 : ∀ p ∈ A3, T ≤ ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ)
          · exact ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, hQQ', hmem, hinv, d0, d1, d2, d3⟩
          · push Not at d3
            obtain ⟨p, hp, hlt⟩ := d3
            have hcard_er : (A3.erase p).card + 1 = A3.card := Finset.card_erase_add_one hp
            have hsum' : A0.card + A1.card + A2.card + (A3.erase p).card = k - 1 := by omega
            refine ih (k - 1) (by omega) A0 A1 A2 (A3.erase p) (Q'.filter (fun q => q.2.2.2 ≠ p))
              hsum' hA0 hA1 hA2 ((Finset.erase_subset p A3).trans hA3)
              ((Finset.filter_subset _ _).trans hQQ') ?_ ?_
            · intro q hq
              obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
              obtain ⟨h0, h1, h2, h3⟩ := hmem q hqQ
              exact ⟨h0, h1, h2, Finset.mem_erase.mpr ⟨hne, h3⟩⟩
            · rw [hsum']
              exact peel_step_ineq Q Q' (fun q => q.2.2.2 = p) (fun q => q.2.2.2 ≠ p)
                (fun _ => Iff.rfl) T k M (by omega) hlt (hsum ▸ hinv)
        · push Not at d2
          obtain ⟨p, hp, hlt⟩ := d2
          have hcard_er : (A2.erase p).card + 1 = A2.card := Finset.card_erase_add_one hp
          have hsum' : A0.card + A1.card + (A2.erase p).card + A3.card = k - 1 := by omega
          refine ih (k - 1) (by omega) A0 A1 (A2.erase p) A3 (Q'.filter (fun q => q.2.2.1 ≠ p))
            hsum' hA0 hA1 ((Finset.erase_subset p A2).trans hA2) hA3
            ((Finset.filter_subset _ _).trans hQQ') ?_ ?_
          · intro q hq
            obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
            obtain ⟨h0, h1, h2, h3⟩ := hmem q hqQ
            exact ⟨h0, h1, Finset.mem_erase.mpr ⟨hne, h2⟩, h3⟩
          · rw [hsum']
            exact peel_step_ineq Q Q' (fun q => q.2.2.1 = p) (fun q => q.2.2.1 ≠ p)
              (fun _ => Iff.rfl) T k M (by omega) hlt (hsum ▸ hinv)
      · push Not at d1
        obtain ⟨p, hp, hlt⟩ := d1
        have hcard_er : (A1.erase p).card + 1 = A1.card := Finset.card_erase_add_one hp
        have hsum' : A0.card + (A1.erase p).card + A2.card + A3.card = k - 1 := by omega
        refine ih (k - 1) (by omega) A0 (A1.erase p) A2 A3 (Q'.filter (fun q => q.2.1 ≠ p))
          hsum' hA0 ((Finset.erase_subset p A1).trans hA1) hA2 hA3
          ((Finset.filter_subset _ _).trans hQQ') ?_ ?_
        · intro q hq
          obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
          obtain ⟨h0, h1, h2, h3⟩ := hmem q hqQ
          exact ⟨h0, Finset.mem_erase.mpr ⟨hne, h1⟩, h2, h3⟩
        · rw [hsum']
          exact peel_step_ineq Q Q' (fun q => q.2.1 = p) (fun q => q.2.1 ≠ p)
            (fun _ => Iff.rfl) T k M (by omega) hlt (hsum ▸ hinv)
    · push Not at d0
      obtain ⟨p, hp, hlt⟩ := d0
      have hcard_er : (A0.erase p).card + 1 = A0.card := Finset.card_erase_add_one hp
      have hsum' : (A0.erase p).card + A1.card + A2.card + A3.card = k - 1 := by omega
      refine ih (k - 1) (by omega) (A0.erase p) A1 A2 A3 (Q'.filter (fun q => q.1 ≠ p))
        hsum' ((Finset.erase_subset p A0).trans hA0) hA1 hA2 hA3
        ((Finset.filter_subset _ _).trans hQQ') ?_ ?_
      · intro q hq
        obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨h0, h1, h2, h3⟩ := hmem q hqQ
        exact ⟨Finset.mem_erase.mpr ⟨hne, h0⟩, h1, h2, h3⟩
      · rw [hsum']
        exact peel_step_ineq Q Q' (fun q => q.1 = p) (fun q => q.1 ≠ p)
          (fun _ => Iff.rfl) T k M (by omega) hlt (hsum ▸ hinv)

end OrderedTuplePeeling

open EuclideanGeometry Finset OrderedTuplePeeling in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R3.H1 := by
  intro ρ hρ _ V V0 V1 V2 V3 Q hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
    hQmem huniq hDense
  let T : ℝ := (ρ / 4) * (V.card : ℝ)
  let M : ℕ := V0.card + V1.card + V2.card + V3.card
  obtain ⟨B0, B1, B2, B3, Q'', hB0, hB1, hB2, hB3, hQQ'', hmem, hinv, hdB0, hdB1, hdB2, hdB3⟩ :=
    peel_core V0 V1 V2 V3 Q T M M V0 V1 V2 V3 Q rfl
      Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl hQmem le_rfl
  have hM_le : M ≤ V.card := by
    have hd012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hd0123 : Disjoint (V0 ∪ V1 ∪ V2) V3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    have hunion : (V0 ∪ V1 ∪ V2 ∪ V3).card = M := by
      rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
        Finset.card_union_of_disjoint hd01]
    have hsub : V0 ∪ V1 ∪ V2 ∪ V3 ⊆ V :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hV0 hV1) hV2) hV3
    exact hunion ▸ Finset.card_le_card hsub
  have hM_real : (M : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hM_le
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hQ''_dense : (ρ / 4) * (V.card : ℝ) ^ 2 ≤ (Q''.card : ℝ) := by
    have hTM : T * (M : ℝ) ≤ T * (V.card : ℝ) := mul_le_mul_of_nonneg_left hM_real hT_nonneg
    have hTV : T * (V.card : ℝ) = (ρ / 4) * (V.card : ℝ) ^ 2 := by dsimp [T]; ring
    have hsum_nonneg : (0 : ℝ) ≤ T * ((B0.card + B1.card + B2.card + B3.card : ℕ) : ℝ) :=
      mul_nonneg hT_nonneg (Nat.cast_nonneg _)
    nlinarith
  have hparts_size :
      T ≤ (B0.card : ℝ) ∧ T ≤ (B1.card : ℝ) ∧ T ≤ (B2.card : ℝ) ∧ T ≤ (B3.card : ℝ) := by
    by_cases hV0_card : V.card = 0
    · have hT0 : T = 0 := by simp [T, hV0_card]
      rw [hT0]
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    · have hV_pos : 0 < V.card := Nat.pos_of_ne_zero hV0_card
      have hV_real_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_pos
      have hQ''_pos : (0 : ℝ) < (Q''.card : ℝ) := lt_of_lt_of_le (by positivity) hQ''_dense
      have hQ''_ne : Q''.Nonempty := Finset.card_pos.mp (by
        by_contra h0
        have hc0 : Q''.card = 0 := by omega
        rw [hc0] at hQ''_pos
        simp at hQ''_pos)
      obtain ⟨q₀, hq₀⟩ := hQ''_ne
      obtain ⟨hq₀0, hq₀1, _, _⟩ := hmem q₀ hq₀
      have hB0_ge : T ≤ (B0.card : ℝ) := by
        have hnat : (Q''.filter (fun q => q.2.1 = q₀.2.1)).card ≤ B0.card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            exact Finset.mem_coe.mpr (hmem q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).1
          · intro q hq r hr heq
            obtain ⟨hqQ, hq1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            obtain ⟨hrQ, hr1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
            exact huniq q (hQQ'' hqQ) r (hQQ'' hrQ) (Or.inl ⟨heq, hq1.trans hr1.symm⟩)
        have hreal : ((Q''.filter (fun q => q.2.1 = q₀.2.1)).card : ℝ) ≤ (B0.card : ℝ) := by
          exact_mod_cast hnat
        exact (hdB1 q₀.2.1 hq₀1).trans hreal
      have hB1_ge : T ≤ (B1.card : ℝ) := by
        have hnat : (Q''.filter (fun q => q.1 = q₀.1)).card ≤ B1.card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2.1) ?_ ?_
          · intro q hq
            exact Finset.mem_coe.mpr (hmem q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).2.1
          · intro q hq r hr heq
            obtain ⟨hqQ, hq0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            obtain ⟨hrQ, hr0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
            exact huniq q (hQQ'' hqQ) r (hQQ'' hrQ) (Or.inl ⟨hq0.trans hr0.symm, heq⟩)
        have hreal : ((Q''.filter (fun q => q.1 = q₀.1)).card : ℝ) ≤ (B1.card : ℝ) := by
          exact_mod_cast hnat
        exact (hdB0 q₀.1 hq₀0).trans hreal
      have hB2_ge : T ≤ (B2.card : ℝ) := by
        have hnat : (Q''.filter (fun q => q.1 = q₀.1)).card ≤ B2.card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2.2.1) ?_ ?_
          · intro q hq
            exact Finset.mem_coe.mpr (hmem q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).2.2.1
          · intro q hq r hr heq
            obtain ⟨hqQ, hq0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            obtain ⟨hrQ, hr0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
            exact huniq q (hQQ'' hqQ) r (hQQ'' hrQ) (Or.inr (Or.inl ⟨hq0.trans hr0.symm, heq⟩))
        have hreal : ((Q''.filter (fun q => q.1 = q₀.1)).card : ℝ) ≤ (B2.card : ℝ) := by
          exact_mod_cast hnat
        exact (hdB0 q₀.1 hq₀0).trans hreal
      have hB3_ge : T ≤ (B3.card : ℝ) := by
        have hnat : (Q''.filter (fun q => q.1 = q₀.1)).card ≤ B3.card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2.2.2) ?_ ?_
          · intro q hq
            exact Finset.mem_coe.mpr (hmem q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).2.2.2
          · intro q hq r hr heq
            obtain ⟨hqQ, hq0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            obtain ⟨hrQ, hr0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
            exact huniq q (hQQ'' hqQ) r (hQQ'' hrQ)
              (Or.inr (Or.inr (Or.inl ⟨hq0.trans hr0.symm, heq⟩)))
        have hreal : ((Q''.filter (fun q => q.1 = q₀.1)).card : ℝ) ≤ (B3.card : ℝ) := by
          exact_mod_cast hnat
        exact (hdB0 q₀.1 hq₀0).trans hreal
      exact ⟨hB0_ge, hB1_ge, hB2_ge, hB3_ge⟩
  exact ⟨B0, B1, B2, B3, Q'', hB0, hB1, hB2, hB3, hQQ'', hmem, hQ''_dense,
    hparts_size.1, hparts_size.2.1, hparts_size.2.2.1, hparts_size.2.2.2,
    hdB0, hdB1, hdB2, hdB3⟩
