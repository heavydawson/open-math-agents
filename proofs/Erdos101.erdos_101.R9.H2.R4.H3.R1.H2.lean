import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1
import Mathlib.Data.Finset.Sort

namespace RankLocalizationR9

lemma unique_line_of_two_pts {p q l1 l2 : ℝ × ℝ} (hneq : p.1 ≠ q.1)
    (hp1 : p.2 = l1.1 * p.1 + l1.2) (hq1 : q.2 = l1.1 * q.1 + l1.2)
    (hp2 : p.2 = l2.1 * p.1 + l2.2) (hq2 : q.2 = l2.1 * q.1 + l2.2) : l1 = l2 := by
  have hm : (l1.1 - l2.1) * (q.1 - p.1) = 0 := by
    calc
      (l1.1 - l2.1) * (q.1 - p.1)
          = (l1.1 * q.1 + l1.2) - (l1.1 * p.1 + l1.2) -
              ((l2.1 * q.1 + l2.2) - (l2.1 * p.1 + l2.2)) := by ring
      _ = q.2 - p.2 - (q.2 - p.2) := by rw [← hq1, ← hp1, ← hq2, ← hp2]
      _ = 0 := by ring
  have hdx : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hneq.symm
  have hslope : l1.1 = l2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hdx)
  have hic : l1.2 = l2.2 := by
    rw [hslope] at hp1
    linarith
  exact Prod.ext hslope hic

end RankLocalizationR9

open RankLocalizationR9
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H2 := by
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (8 / ε)
  let K : ℕ := max K0 4
  have hK4 : 4 ≤ K := le_max_right K0 4
  have hK_pos : 0 < K := by omega
  have hK_gt : 8 < ε * (K : ℝ) := by
    have hK0_le : (K0 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left K0 4)
    have hlt := (div_lt_iff₀ hε).mp (hK0.trans_le hK0_le)
    linarith
  have hch_pos : 0 < Nat.choose K 4 := Nat.choose_pos hK4
  have hch_posR : (0 : ℝ) < (Nat.choose K 4 : ℝ) := Nat.cast_pos.mpr hch_pos
  let δ : ℝ := ε / (2 * (Nat.choose K 4 : ℝ))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hch_posR)
  refine ⟨δ, hδ, K * K, ?_⟩
  intro P L hN hfst hfour hdense
  let n : ℕ := P.card
  have hKK_le : K * K ≤ n := hN
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos hK_pos hK_pos) hKK_le
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let b : ℕ := n / K + 1
  have hb_pos : 0 < b := Nat.succ_pos _
  have hn_lt_Kb : n < K * b := by
    have hmod := Nat.div_add_mod n K
    have hmlt := Nat.mod_lt n hK_pos
    dsimp only [b]
    nlinarith
  have hKb_bound : K * (K * b ^ 2) ≤ 4 * n ^ 2 := by
    have hK_le_div : K ≤ n / K := (Nat.le_div_iff_mul_le hK_pos).mpr hKK_le
    have hb_le : b ≤ 2 * (n / K) := by
      dsimp only [b]
      omega
    have hdiv_le : K * (n / K) ≤ n := Nat.mul_div_le n K
    have hKb_le : K * b ≤ 2 * n := by nlinarith
    have hsq : (K * b) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hKb_le 2
    nlinarith
  let rank : (ℝ × ℝ) → ℕ := fun p => (P.filter (fun q => q.1 < p.1)).card
  have hrank_lt : ∀ p ∈ P, rank p < n := by
    intro p hp
    have hsub : P.filter (fun q => q.1 < p.1) ⊆ P.erase p := by
      intro q hq
      obtain ⟨hqP, hqlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_erase.mpr ⟨fun heq => lt_irrefl p.1 (heq ▸ hqlt), hqP⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at hle
    change rank p ≤ n - 1 at hle
    omega
  have hrank_lt_of_fst_lt : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → rank p < rank q := by
    intro p hp q hq hpq
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxP, hxlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxP, hxlt.trans hpq⟩
    · intro heq
      have hp_mem : p ∈ P.filter (fun x => x.1 < q.1) := Finset.mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hp_mem
      exact lt_irrefl p.1 (Finset.mem_filter.mp hp_mem).2
  have hfst_lt_of_rank_lt : ∀ p ∈ P, ∀ q ∈ P, rank p < rank q → p.1 < q.1 := by
    intro p hp q hq hrk
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpq : p = q := hfst hp hq heq
      rw [hpq] at hrk
      exact lt_irrefl (rank q) hrk
    · exfalso
      exact (lt_asymm hrk) (hrank_lt_of_fst_lt q hq p hp hgt)
  have hrank_inj : Set.InjOn rank (P : Set (ℝ × ℝ)) := by
    intro p hp q hq hrk
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact absurd hrk (hrank_lt_of_fst_lt p hp q hq hlt).ne
    · exact hfst hp hq heq
    · exact absurd hrk.symm (hrank_lt_of_fst_lt q hq p hp hgt).ne
  let B : Fin K → Finset (ℝ × ℝ) := fun r => P.filter (fun p => rank p / b = r.val)
  have hB_sub : ∀ r : Fin K, B r ⊆ P := fun r => Finset.filter_subset _ _
  have hB_disj : ∀ r s : Fin K, r ≠ s → Disjoint (B r) (B s) := by
    intro r s hrs
    rw [Finset.disjoint_left]
    intro p hpr hps
    have hr := (Finset.mem_filter.mp hpr).2
    have hs := (Finset.mem_filter.mp hps).2
    exact hrs (Fin.ext (hr.symm.trans hs))
  have hB_cover : P = Finset.univ.biUnion B := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter]
    constructor
    · intro hp
      have hdiv : rank p / b < K :=
        Nat.div_lt_of_lt_mul ((hrank_lt p hp).trans (by rw [mul_comm]; exact hn_lt_Kb))
      exact ⟨⟨rank p / b, hdiv⟩, hp, rfl⟩
    · rintro ⟨_, hp, _⟩
      exact hp
  have hB_ord : ∀ r s : Fin K, r < s → ∀ p ∈ B r, ∀ q ∈ B s, p.1 < q.1 := by
    intro r s hrs p hp q hq
    obtain ⟨hpP, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqs⟩ := Finset.mem_filter.mp hq
    apply hfst_lt_of_rank_lt p hpP q hqP
    by_contra hge
    push Not at hge
    have hdiv := Nat.div_le_div_right (c := b) hge
    rw [hpr, hqs] at hdiv
    exact (Nat.not_le_of_lt hrs) hdiv
  have hB_card : ∀ r : Fin K, (B r).card ≤ b := by
    intro r
    have hle : (B r).card ≤ (Finset.univ : Finset (Fin b)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (⟨rank p % b, Nat.mod_lt (rank p) hb_pos⟩ : Fin b))
      · intro p _
        exact Finset.mem_univ _
      · intro p hp q hq heq
        have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have hmod : rank p % b = rank q % b := Fin.mk.inj heq
        have hdiv : rank p / b = rank q / b := hp'.2.trans hq'.2.symm
        have hrk : rank p = rank q := by
          calc
            rank p = b * (rank p / b) + rank p % b := (Nat.div_add_mod (rank p) b).symm
            _ = b * (rank q / b) + rank q % b := by rw [hdiv, hmod]
            _ = rank q := Nat.div_add_mod (rank q) b
        exact hrank_inj hp'.1 hq'.1 hrk
    simpa [Finset.card_fin] using hle
  let onL : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun l p => p.2 = l.1 * p.1 + l.2
  let Lbad : Finset (ℝ × ℝ) := L.filter (fun l => ∃ r : Fin K, 2 ≤ ((B r).filter (onL l)).card)
  let Lgood : Finset (ℝ × ℝ) := L.filter (fun l => ¬ ∃ r : Fin K, 2 ≤ ((B r).filter (onL l)).card)
  have hL_split : Lbad.card + Lgood.card = L.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ l ∈ L,
        (if ∃ r : Fin K, 2 ≤ ((B r).filter (onL l)).card then 1 else 0) +
          (if ¬ ∃ r : Fin K, 2 ≤ ((B r).filter (onL l)).card then 1 else 0) = 1 := by
      intro l _
      by_cases hl : ∃ r : Fin K, 2 ≤ ((B r).filter (onL l)).card <;> simp [hl]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  let Pairs : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := Finset.univ.biUnion (fun r : Fin K => B r ×ˢ B r)
  have hPairs_card : Pairs.card ≤ K * b ^ 2 := by
    have h1 : Pairs.card ≤ ∑ r : Fin K, (B r ×ˢ B r).card := Finset.card_biUnion_le
    have h2 : ∑ r : Fin K, (B r ×ˢ B r).card ≤ ∑ _r : Fin K, b ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (hB_card r) (hB_card r)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h2
    exact h1.trans h2
  have hpick : ∀ l ∈ Lbad,
      ∃ pq : (ℝ × ℝ) × (ℝ × ℝ), pq ∈ Pairs ∧ pq.1.1 ≠ pq.2.1 ∧ onL l pq.1 ∧ onL l pq.2 := by
    intro l hl
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hl).2
    have hgt : 1 < ((B r).filter (onL l)).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hpB, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqB, hql⟩ := Finset.mem_filter.mp hq
    have hpq_fst : p.1 ≠ q.1 := fun h =>
      hpq (hfst (hB_sub r hpB) (hB_sub r hqB) h)
    refine ⟨(p, q), Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ _, Finset.mem_product.mpr ⟨hpB, hqB⟩⟩, hpq_fst, hpl, hql⟩
  let pickPair : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun l =>
    if h : l ∈ Lbad then (hpick l h).choose else ((0, 0), (0, 0))
  have pickPair_spec : ∀ l (hl : l ∈ Lbad),
      pickPair l ∈ Pairs ∧ (pickPair l).1.1 ≠ (pickPair l).2.1 ∧
        onL l (pickPair l).1 ∧ onL l (pickPair l).2 := by
    intro l hl
    dsimp only [pickPair]
    rw [dif_pos hl]
    exact (hpick l hl).choose_spec
  have hLbad_le_Pairs : Lbad.card ≤ Pairs.card := by
    apply Finset.card_le_card_of_injOn pickPair
    · intro l hl
      exact (pickPair_spec l (Finset.mem_coe.mp hl)).1
    · intro l1 hl1 l2 hl2 heq
      have h1 := pickPair_spec l1 (Finset.mem_coe.mp hl1)
      have h2 := pickPair_spec l2 (Finset.mem_coe.mp hl2)
      have h21 : onL l2 (pickPair l1).1 := by rw [heq]; exact h2.2.2.1
      have h22 : onL l2 (pickPair l1).2 := by rw [heq]; exact h2.2.2.2
      exact unique_line_of_two_pts h1.2.1 h1.2.2.1 h1.2.2.2 h21 h22
  have hLbad_bound : K * Lbad.card ≤ 4 * n ^ 2 := by
    have h1 : Lbad.card ≤ K * b ^ 2 := hLbad_le_Pairs.trans hPairs_card
    exact (Nat.mul_le_mul_left K h1).trans hKb_bound
  have hLbad_real : (Lbad.card : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    have hK_natR : (K : ℝ) * (Lbad.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast hLbad_bound
    have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have h1 : 8 * (n : ℝ) ^ 2 < ε * (K : ℝ) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hK_gt (sq_pos_of_pos hn_posR)
    apply lt_of_mul_lt_mul_left _ hK_posR.le
    calc
      (K : ℝ) * (Lbad.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := hK_natR
      _ = (8 * (n : ℝ) ^ 2) / 2 := by ring
      _ < (ε * (K : ℝ) * (n : ℝ) ^ 2) / 2 := div_lt_div_of_pos_right h1 (by norm_num)
      _ = (K : ℝ) * ((ε / 2) * (n : ℝ) ^ 2) := by ring
  have hLgood_real : (ε / 2) * (n : ℝ) ^ 2 < (Lgood.card : ℝ) := by
    have hL_sumR : (Lbad.card : ℝ) + (Lgood.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hL_split
    change ε * (n : ℝ) ^ 2 < (L.card : ℝ) at hdense
    linarith
  let Bset : (ℝ × ℝ) → Finset (Fin K) := fun l => Finset.univ.filter (fun r => ∃ p ∈ B r, onL l p)
  have hBset_card : ∀ l ∈ Lgood, (Bset l).card = 4 := by
    intro l hl
    have hlL : l ∈ L := (Finset.mem_filter.mp hl).1
    have hl_le1 : ∀ r : Fin K, ((B r).filter (onL l)).card ≤ 1 := by
      intro r
      by_contra hgt
      apply (Finset.mem_filter.mp hl).2
      exact ⟨r, by omega⟩
    have hP_split : P.filter (onL l) = Finset.univ.biUnion (fun r : Fin K => (B r).filter (onL l)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpP, hpl⟩
        rw [hB_cover] at hpP
        obtain ⟨r, _, hrp⟩ := Finset.mem_biUnion.mp hpP
        exact ⟨r, hrp, hpl⟩
      · rintro ⟨r, hpB, hpl⟩
        exact ⟨hB_sub r hpB, hpl⟩
    have h4 : ∑ r : Fin K, ((B r).filter (onL l)).card = 4 := by
      rw [← Finset.card_biUnion]
      · rw [← hP_split]
        exact hfour l hlL
      · intro r _ s _ hrs
        exact (hB_disj r s hrs).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_eq : ∑ r : Fin K, (if r ∈ Bset l then 1 else 0) =
        ∑ r : Fin K, ((B r).filter (onL l)).card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ Bset l
      · rw [if_pos hr]
        obtain ⟨p, hpB, hpl⟩ := (Finset.mem_filter.mp hr).2
        have hpos : 1 ≤ ((B r).filter (onL l)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, hpl⟩⟩
        have hle := hl_le1 r
        omega
      · rw [if_neg hr]
        have hempty : (B r).filter (onL l) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hpB hpl
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, p, hpB, hpl⟩)
        rw [hempty, Finset.card_empty]
    have hcard_Bset : (Bset l).card = ∑ r : Fin K, (if r ∈ Bset l then 1 else 0) := by
      have hfilt : (Finset.univ : Finset (Fin K)).filter (fun r => r ∈ Bset l) = Bset l := by
        ext r
        simp
      conv_lhs => rw [← hfilt]
      rw [Finset.card_filter]
    omega
  let Img : Finset (Finset (Fin K)) := Lgood.image Bset
  have hLgood_ne : Lgood.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (Lgood.card : ℝ) := lt_trans (mul_pos (half_pos hε) (sq_pos_of_pos hn_posR)) hLgood_real
    exact Nat.cast_pos.mp hpos
  have hImg_ne : Img.Nonempty := hLgood_ne.image Bset
  have hImg_sub : Img ⊆ (Finset.univ : Finset (Fin K)).powersetCard 4 := by
    intro S hS
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBset_card l hl⟩
  have hImg_card : Img.card ≤ Nat.choose K 4 := by
    have h1 := Finset.card_le_card hImg_sub
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let fib : Finset (Fin K) → ℕ := fun S => (Lgood.filter (fun l => Bset l = S)).card
  obtain ⟨S0, hS0_mem, hS0_max⟩ := Img.exists_max_image fib hImg_ne
  have hfib_sum : Lgood.card = ∑ S ∈ Img, fib S :=
    Finset.card_eq_sum_card_fiberwise (f := Bset) (s := Lgood) (t := Img)
      (fun l hl => Finset.mem_image_of_mem Bset hl)
  have hLgood_le_fib : Lgood.card ≤ Nat.choose K 4 * fib S0 := by
    have h1 : ∑ S ∈ Img, fib S ≤ ∑ _S ∈ Img, fib S0 := Finset.sum_le_sum fun S hS => hS0_max S hS
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : Img.card * fib S0 ≤ Nat.choose K 4 * fib S0 := Nat.mul_le_mul_right _ hImg_card
    omega
  have hfib_real : δ * (n : ℝ) ^ 2 < (fib S0 : ℝ) := by
    have h1 : (Lgood.card : ℝ) ≤ (Nat.choose K 4 : ℝ) * (fib S0 : ℝ) := by exact_mod_cast hLgood_le_fib
    have h2 : (ε / 2) * (n : ℝ) ^ 2 < (Nat.choose K 4 : ℝ) * (fib S0 : ℝ) := hLgood_real.trans_le h1
    have hmul : (Nat.choose K 4 : ℝ) * (δ * (n : ℝ) ^ 2) = (ε / 2) * (n : ℝ) ^ 2 := by
      dsimp only [δ]
      have hch_ne : (Nat.choose K 4 : ℝ) ≠ 0 := hch_posR.ne'
      calc
        (Nat.choose K 4 : ℝ) * (ε / (2 * (Nat.choose K 4 : ℝ)) * (n : ℝ) ^ 2)
            = ((Nat.choose K 4 : ℝ) * (ε / (2 * (Nat.choose K 4 : ℝ)))) * (n : ℝ) ^ 2 := by ring
        _ = (ε / 2) * (n : ℝ) ^ 2 := by
            have hfrac : (Nat.choose K 4 : ℝ) * (ε / (2 * (Nat.choose K 4 : ℝ))) = ε / 2 := by
              calc
                (Nat.choose K 4 : ℝ) * (ε / (2 * (Nat.choose K 4 : ℝ)))
                    = ((2 * (Nat.choose K 4 : ℝ)) * (ε / (2 * (Nat.choose K 4 : ℝ)))) / 2 := by ring
                _ = ε / 2 := by rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hch_ne)]
            rw [hfrac]
    exact lt_of_mul_lt_mul_left (hmul.symm ▸ h2) hch_posR.le
  obtain ⟨l0, hl0, hl0_eq⟩ := Finset.mem_image.mp hS0_mem
  have hS0_card : S0.card = 4 := by
    rw [← hl0_eq]
    exact hBset_card l0 hl0
  let eS : Fin 4 ↪o Fin K := S0.orderEmbOfFin hS0_card
  let A : Fin 4 → Finset (ℝ × ℝ) := fun i => B (eS i)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i
    exact hB_sub (eS i)
  · intro i j hij p hp q hq
    exact hB_ord (eS i) (eS j) (eS.strictMono hij) p hp q hq
  · have hsub : Lgood.filter (fun l => Bset l = S0) ⊆
        L.filter (fun l => ∀ i, ∃ p ∈ A i, p.2 = l.1 * p.1 + l.2) := by
      intro l hl
      obtain ⟨hlGood, hlBset⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hlGood).1, fun i => ?_⟩
      have hmemS0 : eS i ∈ S0 := Finset.orderEmbOfFin_mem S0 hS0_card i
      rw [← hlBset] at hmemS0
      exact (Finset.mem_filter.mp hmemS0).2
    have hleR : (fib S0 : ℝ) ≤
        ((L.filter (fun l => ∀ i, ∃ p ∈ A i, p.2 = l.1 * p.1 + l.2)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hfib_real.trans_le hleR
