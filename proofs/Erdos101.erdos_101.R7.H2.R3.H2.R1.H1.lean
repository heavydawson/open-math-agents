import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1

/-!
# Four-coordinate conflict-free hypergraph thinning

Given a finite vertex set `W`, a family `A` of 4-element edges `e a ⊆ W`, and four label maps
`f : Fin 4 → α → ℝ` whose fibers in `W` have size at most 4 and which are injective on each edge,
we average over all subsets `S ⊆ W` and retain `keep S = {p ∈ S | ∀ q ∈ S, q ≠ p → ∀ i, f i q ≠ f i p}`.
Every vertex has at most 12 external rivals, so each edge `e a` has at most 48 external rivals
disjoint from `e a`. Thus at least `2 ^ (|W| - 52)` subsets `S ⊆ W` satisfy `e a ⊆ keep S`.
Double counting yields some `S ⊆ W` retaining at least `|A| / 2 ^ 52` edges.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H1 := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 52, by positivity, ?_⟩
  intro α β W A e f hfib hedge
  let rivals (p : α) : Finset α :=
    W.filter (fun q => q ≠ p ∧ ∃ i : Fin 4, f i q = f i p)
  have hrivals_sub : ∀ p, rivals p ⊆ W := fun p => Finset.filter_subset _ _
  have hrivals_card : ∀ p ∈ W, (rivals p).card ≤ 12 := by
    intro p hpW
    have hsub : rivals p ⊆
        Finset.univ.biUnion (fun i : Fin 4 => (W.filter (fun q => f i q = f i p)).erase p) := by
      intro q hq
      obtain ⟨hqW, hqp, i, hi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqW, hi⟩⟩⟩
    calc (rivals p).card
        ≤ (Finset.univ.biUnion (fun i : Fin 4 =>
            (W.filter (fun q => f i q = f i p)).erase p)).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin 4, ((W.filter (fun q => f i q = f i p)).erase p).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 3 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hmem : p ∈ W.filter (fun q => f i q = f i p) :=
              Finset.mem_filter.mpr ⟨hpW, rfl⟩
            rw [Finset.card_erase_of_mem hmem]
            have hle := hfib i (f i p)
            omega
      _ = 12 := by simp
  let extN (a : β) : Finset α := (e a).biUnion rivals
  let keep (S : Finset α) : Finset α :=
    S.filter (fun p => ∀ q ∈ S, q ≠ p → ∀ i : Fin 4, f i q ≠ f i p)
  have hkeep_inj : ∀ S : Finset α, ∀ i : Fin 4, Set.InjOn (f i) (keep S : Set α) := by
    intro S i p hp q hq hEq
    by_contra hne
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    exact hp'.2 q hq'.1 (Ne.symm hne) i hEq.symm
  have hcount : ∀ a ∈ A,
      2 ^ W.card ≤ 2 ^ 52 * (W.powerset.filter (fun S => e a ⊆ keep S)).card := by
    intro a ha
    obtain ⟨heaW, heacard, heainj⟩ := hedge a ha
    have hextW : extN a ⊆ W := by
      intro q hq
      obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
      exact hrivals_sub p hqp
    have hdisj : Disjoint (e a) (extN a) := by
      rw [Finset.disjoint_left]
      intro q hqe hqn
      obtain ⟨p, hpe, hqp⟩ := Finset.mem_biUnion.mp hqn
      obtain ⟨_, hqp_ne, i, hi⟩ := Finset.mem_filter.mp hqp
      exact hqp_ne (heainj i (Finset.mem_coe.mpr hqe) (Finset.mem_coe.mpr hpe) hi)
    have hext_card : (extN a).card ≤ 48 := by
      calc (extN a).card
          ≤ ∑ p ∈ e a, (rivals p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ e a, 12 := Finset.sum_le_sum fun p hp => hrivals_card p (heaW hp)
        _ = 48 := by rw [Finset.sum_const, heacard]; rfl
    have hunion_sub : e a ∪ extN a ⊆ W := Finset.union_subset heaW hextW
    have hunion_card : (e a ∪ extN a).card ≤ 52 := by
      calc (e a ∪ extN a).card
          ≤ (e a).card + (extN a).card := Finset.card_union_le _ _
        _ ≤ 4 + 48 := by omega
        _ = 52 := rfl
    let U : Finset α := W \ (e a ∪ extN a)
    have hU_card : W.card ≤ U.card + 52 := by
      have hadd : U.card + (e a ∪ extN a).card = W.card :=
        Finset.card_sdiff_add_card_eq_card hunion_sub
      omega
    have hpow_le : 2 ^ U.card ≤ (W.powerset.filter (fun S => e a ⊆ keep S)).card := by
      rw [← Finset.card_powerset]
      refine Finset.card_le_card_of_injOn (fun T => e a ∪ T) ?_ ?_
      · intro T hT
        have hTU : T ⊆ U := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
        have hTW : T ⊆ W := hTU.trans Finset.sdiff_subset
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset heaW hTW), ?_⟩)
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left T hp, ?_⟩
        intro q hq hqp i hEq
        have hqW : q ∈ W := (Finset.union_subset heaW hTW) hq
        have hq_riv : q ∈ rivals p := Finset.mem_filter.mpr ⟨hqW, hqp, i, hEq⟩
        have hq_ext : q ∈ extN a := Finset.mem_biUnion.mpr ⟨p, hp, hq_riv⟩
        rcases Finset.mem_union.mp hq with hqe | hqT
        · exact Finset.disjoint_left.mp hdisj hqe hq_ext
        · exact (Finset.mem_sdiff.mp (hTU hqT)).2 (Finset.mem_union_right _ hq_ext)
      · intro T₁ hT₁ T₂ hT₂ hEq
        dsimp only at hEq
        have hT₁U : T₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)
        have hT₂U : T₂ ⊆ U := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)
        ext x
        constructor
        · intro hx
          have hxnot : x ∉ e a := fun h =>
            (Finset.mem_sdiff.mp (hT₁U hx)).2 (Finset.mem_union_left _ h)
          have hxin : x ∈ e a ∪ T₂ := hEq ▸ Finset.mem_union_right _ hx
          exact (Finset.mem_union.mp hxin).resolve_left hxnot
        · intro hx
          have hxnot : x ∉ e a := fun h =>
            (Finset.mem_sdiff.mp (hT₂U hx)).2 (Finset.mem_union_left _ h)
          have hxin : x ∈ e a ∪ T₁ := hEq.symm ▸ Finset.mem_union_right _ hx
          exact (Finset.mem_union.mp hxin).resolve_left hxnot
    calc 2 ^ W.card
        ≤ 2 ^ (U.card + 52) := Nat.pow_le_pow_right (by decide) hU_card
      _ = 2 ^ 52 * 2 ^ U.card := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ 52 * (W.powerset.filter (fun S => e a ⊆ keep S)).card :=
            Nat.mul_le_mul_left _ hpow_le
  have hsum : W.powerset.card * A.card ≤
      2 ^ 52 * ∑ S ∈ W.powerset, (A.filter (fun a => e a ⊆ keep S)).card := by
    calc W.powerset.card * A.card
        = A.card * 2 ^ W.card := by rw [Finset.card_powerset, mul_comm]
      _ = ∑ _a ∈ A, 2 ^ W.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A, 2 ^ 52 * (W.powerset.filter (fun S => e a ⊆ keep S)).card :=
            Finset.sum_le_sum fun a ha => hcount a ha
      _ = 2 ^ 52 * ∑ a ∈ A, (W.powerset.filter (fun S => e a ⊆ keep S)).card := by
            rw [← Finset.mul_sum]
      _ = 2 ^ 52 * ∑ S ∈ W.powerset, (A.filter (fun a => e a ⊆ keep S)).card := by
            congr 1
            simp only [Finset.card_filter]
            exact Finset.sum_comm
  have hex : ∃ S ∈ W.powerset, A.card ≤ 2 ^ 52 * (A.filter (fun a => e a ⊆ keep S)).card := by
    by_contra hno
    push Not at hno
    have hne : W.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset W⟩
    have hlt : 2 ^ 52 * ∑ S ∈ W.powerset, (A.filter (fun a => e a ⊆ keep S)).card <
        W.powerset.card * A.card := by
      calc 2 ^ 52 * ∑ S ∈ W.powerset, (A.filter (fun a => e a ⊆ keep S)).card
          = ∑ S ∈ W.powerset, 2 ^ 52 * (A.filter (fun a => e a ⊆ keep S)).card := by
              rw [Finset.mul_sum]
        _ < ∑ _S ∈ W.powerset, A.card :=
              Finset.sum_lt_sum_of_nonempty hne fun S hS => hno S hS
        _ = W.powerset.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨S, hSW, hSbound⟩ := hex
  refine ⟨keep S, (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hSW), hkeep_inj S,
    A.filter (fun a => e a ⊆ keep S), Finset.filter_subset _ _,
    fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  have hR : (A.card : ℝ) ≤ (2 : ℝ) ^ 52 * ((A.filter (fun a => e a ⊆ keep S)).card : ℝ) := by
    exact_mod_cast hSbound
  linarith
