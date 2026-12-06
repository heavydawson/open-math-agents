import OMAReductions.R_OeisA38107_conjecture_R2

/-!
# Proof of `OeisA38107.conjecture.R2.H1`

Certifies the uniform tail bounds and finite crossing estimates for
`a i = (Nat.primesBelow (i ^ 2)).card`:
1. Fast `Nat.gcd` primality oracle up to `65536` via the `251`-primorial verifies the exact
   lookup table `a i = a38107_tbl.getD i 0` for `i ≤ 255`.
2. Parameterized fixed-point rational sum certificates at precision `B = 10^9` verify
   `Icc 3 17 ≤ 1`, `Icc 3 18 ≥ 1 + 1/3000`, `Icc 4 73 ≤ 1`, `Icc 4 74 ≥ 1 + 1/3000`, and
   `Icc 5 255 ≤ 235 / 255`.
3. Pure-`ℕ` Chebyshev central-binomial lower bounds `i * (i - 1) ≤ (2 * r + 2) * a i` on
   `[2^r, 2^(r+1))` telescope via `(2*r + 4)/(2^r - 1)` to prove `∑_(Icc 256 K) < 20 / 255` and
   `∑_(Icc 262144 K) < 1 / 3000` for every `K : ℕ`.
-/

open Finset OeisA38107
open scoped BigOperators

def a38107_primes251 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

def a38107_primorial251 : ℕ :=
  64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

theorem a38107_primorial251_eq : a38107_primes251.prod = a38107_primorial251 := by
  decide

def a38107_isPrimeFast (n : ℕ) : Bool :=
  if n < 16 then
    (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13)
  else if n % 2 == 0 then false
  else if n < 256 then (Nat.gcd n 30030 == 1)
  else (Nat.gcd n a38107_primorial251 == 1)

theorem a38107_prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by simp at h; exact absurd h hp.ne_one
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨q, hq, hd⟩ := a38107_prime_dvd_list_prod hp xs hxs
      exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩

theorem a38107_isPrimeSmall_iff {n : ℕ} (hn : n < 256) :
    a38107_isPrimeFast n = true ↔ n.Prime := by
  by_cases h16 : n < 16
  · interval_cases n <;> decide
  have h16le : 16 ≤ n := by omega
  by_cases heven : n % 2 = 0
  · simp only [a38107_isPrimeFast, if_neg h16, beq_iff_eq, if_pos heven, Bool.false_eq_true,
      false_iff]
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero heven) (by omega) (by omega)
  · simp only [a38107_isPrimeFast, if_neg h16, beq_iff_eq, if_neg heven, if_pos hn]
    constructor
    · intro hgcd
      by_contra hnp
      set q := n.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqn : q ∣ n := Nat.minFac_dvd n
      have hsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hq16 : q < 16 := by
        by_contra hge
        have : 16 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hq30030 : q ∣ 30030 := by
        interval_cases q <;> first | exact absurd hq (by decide) | decide
      have hqdvd : q ∣ Nat.gcd n 30030 := Nat.dvd_gcd hqn hq30030
      rw [hgcd] at hqdvd
      exact hq.not_dvd_one hqdvd
    · intro hn_prime
      by_contra hne
      set g := Nat.gcd n 30030
      have hg_ne0 : g ≠ 0 := by
        intro h0
        have : n = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
        omega
      set q := g.minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqg : q ∣ g := Nat.minFac_dvd g
      have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n 30030)
      have hq30030 : q ∣ 30030 := hqg.trans (Nat.gcd_dvd_right n 30030)
      have heq : q = n := (Nat.prime_dvd_prime_iff_eq hq hn_prime).mp hqn
      rw [heq] at hq30030
      rw [show (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) by decide] at hq30030
      simp only [hn_prime.dvd_mul] at hq30030
      have h2 := (show Nat.Prime 2 by decide)
      have h3 := (show Nat.Prime 3 by decide)
      have h5 := (show Nat.Prime 5 by decide)
      have h7 := (show Nat.Prime 7 by decide)
      have h11 := (show Nat.Prime 11 by decide)
      have h13 := (show Nat.Prime 13 by decide)
      simp only [Nat.prime_dvd_prime_iff_eq hn_prime h2,
        Nat.prime_dvd_prime_iff_eq hn_prime h3,
        Nat.prime_dvd_prime_iff_eq hn_prime h5,
        Nat.prime_dvd_prime_iff_eq hn_prime h7,
        Nat.prime_dvd_prime_iff_eq hn_prime h11,
        Nat.prime_dvd_prime_iff_eq hn_prime h13] at hq30030
      omega

def a38107_checkPrimes251 : Bool :=
  (List.range 256).all (fun k => a38107_isPrimeFast k == decide (k ∈ a38107_primes251))

set_option maxRecDepth 8192 in
theorem a38107_checkPrimes251_ok : a38107_checkPrimes251 = true := rfl

theorem a38107_primes251_lt :
    a38107_primes251.all (fun p => decide (p < 256)) = true := rfl

theorem a38107_mem_primes251_of_prime {q : ℕ} (hq : q.Prime) (hlt : q < 256) :
    q ∈ a38107_primes251 := by
  have h1 := List.all_eq_true.mp a38107_checkPrimes251_ok q (List.mem_range.mpr hlt)
  simp only [beq_iff_eq] at h1
  have hfast : a38107_isPrimeFast q = true := (a38107_isPrimeSmall_iff hlt).mpr hq
  rw [hfast] at h1
  exact of_decide_eq_true h1.symm

theorem a38107_prime_of_mem_primes251 {p : ℕ} (hp : p ∈ a38107_primes251) :
    p.Prime ∧ p < 256 := by
  have hlt : p < 256 := of_decide_eq_true (List.all_eq_true.mp a38107_primes251_lt p hp)
  have h1 := List.all_eq_true.mp a38107_checkPrimes251_ok p (List.mem_range.mpr hlt)
  simp only [beq_iff_eq] at h1
  have hcont : decide (p ∈ a38107_primes251) = true := decide_eq_true hp
  rw [hcont] at h1
  exact ⟨(a38107_isPrimeSmall_iff hlt).mp h1, hlt⟩

theorem a38107_isPrimeFast_iff {n : ℕ} (hn : n < 65536) :
    a38107_isPrimeFast n = true ↔ n.Prime := by
  by_cases h256 : n < 256
  · exact a38107_isPrimeSmall_iff h256
  have h256le : 256 ≤ n := by omega
  have h16 : ¬ n < 16 := by omega
  by_cases heven : n % 2 = 0
  · simp only [a38107_isPrimeFast, if_neg h16, beq_iff_eq, if_pos heven, Bool.false_eq_true,
      false_iff]
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero heven) (by omega) (by omega)
  · simp only [a38107_isPrimeFast, if_neg h16, beq_iff_eq, if_neg heven, if_neg h256]
    constructor
    · intro hgcd
      by_contra hnp
      set q := n.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqn : q ∣ n := Nat.minFac_dvd n
      have hsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hq256 : q < 256 := by
        by_contra hge
        have : 256 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hmem : q ∈ a38107_primes251 := a38107_mem_primes251_of_prime hq hq256
      have hqp : q ∣ a38107_primorial251 := by
        rw [← a38107_primorial251_eq]
        exact List.dvd_prod hmem
      have hqdvd : q ∣ Nat.gcd n a38107_primorial251 := Nat.dvd_gcd hqn hqp
      rw [hgcd] at hqdvd
      exact hq.not_dvd_one hqdvd
    · intro hn_prime
      by_contra hne
      set g := Nat.gcd n a38107_primorial251
      set q := g.minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqg : q ∣ g := Nat.minFac_dvd g
      have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n a38107_primorial251)
      have hqp : q ∣ a38107_primorial251 := hqg.trans (Nat.gcd_dvd_right n a38107_primorial251)
      have heq : q = n := (Nat.prime_dvd_prime_iff_eq hq hn_prime).mp hqn
      rw [heq] at hqp
      rw [← a38107_primorial251_eq] at hqp
      obtain ⟨p, hp_mem, hnp⟩ := a38107_prime_dvd_list_prod hn_prime a38107_primes251 hqp
      obtain ⟨hp_prime, hp_lt⟩ := a38107_prime_of_mem_primes251 hp_mem
      have heqp : n = p := (Nat.prime_dvd_prime_iff_eq hn_prime hp_prime).mp hnp
      omega

def a38107_countP (start : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | len + 1, acc =>
    a38107_countP (start + 1) len (if a38107_isPrimeFast start then acc + 1 else acc)

theorem a38107_countP_eq :
    ∀ (len start acc : ℕ), start + len ≤ 65536 →
      a38107_countP start len acc = acc + ((Finset.Ico start (start + len)).filter Nat.Prime).card
  | 0, start, acc, _ => by simp [a38107_countP]
  | len + 1, start, acc, h => by
    rw [a38107_countP, a38107_countP_eq len (start + 1) _ (by omega)]
    have hIco : Finset.Ico start (start + (len + 1)) =
        insert start (Finset.Ico (start + 1) (start + 1 + len)) := by
      ext x
      simp only [mem_insert, mem_Ico]
      omega
    have hnot : start ∉ (Finset.Ico (start + 1) (start + 1 + len)).filter Nat.Prime := by
      simp
    rw [hIco, Finset.filter_insert]
    have hiff := a38107_isPrimeFast_iff (n := start) (by omega)
    by_cases hp : start.Prime
    · have hfast : a38107_isPrimeFast start = true := hiff.mpr hp
      rw [if_pos hp, hfast, if_pos rfl, Finset.card_insert_of_notMem hnot]
      omega
    · have hfast : a38107_isPrimeFast start = false := by
        cases h0 : a38107_isPrimeFast start
        · rfl
        · exact absurd (hiff.mp h0) hp
      rw [if_neg hp, hfast]
      simp

theorem a38107_a_step (i : ℕ) (hi : i < 255) :
    a (i + 1) = a38107_countP (i * i) (2 * i + 1) (a i) := by
  have hle : i * i + (2 * i + 1) ≤ 65536 := by nlinarith
  rw [a38107_countP_eq (2 * i + 1) (i * i) (a i) hle]
  have hunion : Nat.primesBelow ((i + 1) ^ 2) =
      Nat.primesBelow (i ^ 2) ∪ (Finset.Ico (i * i) (i * i + (2 * i + 1))).filter Nat.Prime := by
    ext p
    simp only [mem_union, Nat.mem_primesBelow, mem_filter, mem_Ico]
    have h1 : (i + 1) ^ 2 = i * i + (2 * i + 1) := by ring
    have h2 : i ^ 2 = i * i := pow_two i
    rw [h1, h2]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases hlt' : p < i * i
      · exact Or.inl ⟨hlt', hp⟩
      · exact Or.inr ⟨⟨by omega, hlt⟩, hp⟩
    · rintro (⟨hlt, hp⟩ | ⟨⟨_, hlt⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hlt, hp⟩
  have hdisj : Disjoint (Nat.primesBelow (i ^ 2))
      ((Finset.Ico (i * i) (i * i + (2 * i + 1))).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    rw [Nat.mem_primesBelow, pow_two] at hp1
    simp only [mem_filter, mem_Ico] at hp2
    omega
  change (Nat.primesBelow ((i + 1) ^ 2)).card =
    (Nat.primesBelow (i ^ 2)).card + ((Finset.Ico (i * i) (i * i + (2 * i + 1))).filter Nat.Prime).card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

def a38107_tbl : List ℕ :=
  [
  0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48,
  54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162,
  172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329,
  342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503, 519, 532, 549,
  564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757, 779, 793, 811,
  834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121,
  1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381, 1400, 1423, 1447, 1471,
  1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667, 1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877,
  1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310,
  2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788,
  2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302,
  3338, 3377, 3407, 3436, 3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868,
  3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480,
  4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106,
  5152, 5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
  5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454, 6495
]

def a38107_checkChunk (lo len : ℕ) : Bool :=
  (List.range len).all (fun t =>
    let k := lo + t
    a38107_countP (k * k) (2 * k + 1) (a38107_tbl.getD k 0) == a38107_tbl.getD (k + 1) 0)

theorem a38107_checkChunk_sound (lo len : ℕ) (h : a38107_checkChunk lo len = true) :
    ∀ k : ℕ, lo ≤ k → k < lo + len →
      a38107_countP (k * k) (2 * k + 1) (a38107_tbl.getD k 0) = a38107_tbl.getD (k + 1) 0 := by
  intro k hlo hhi
  have h1 := List.all_eq_true.mp h (k - lo) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h1
  rwa [show lo + (k - lo) = k by omega] at h1

set_option maxRecDepth 8192 in
theorem a38107_chunk_0 : a38107_checkChunk 0 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_1 : a38107_checkChunk 16 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_2 : a38107_checkChunk 32 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_3 : a38107_checkChunk 48 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_4 : a38107_checkChunk 64 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_5 : a38107_checkChunk 80 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_6 : a38107_checkChunk 96 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_7 : a38107_checkChunk 112 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_8 : a38107_checkChunk 128 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_9 : a38107_checkChunk 144 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_10 : a38107_checkChunk 160 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_11 : a38107_checkChunk 176 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_12 : a38107_checkChunk 192 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_13 : a38107_checkChunk 208 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_14 : a38107_checkChunk 224 16 = true := rfl
set_option maxRecDepth 8192 in
theorem a38107_chunk_15 : a38107_checkChunk 240 15 = true := rfl


theorem a38107_step_ok (i : ℕ) (hi : i < 255) :
    a38107_countP (i * i) (2 * i + 1) (a38107_tbl.getD i 0) = a38107_tbl.getD (i + 1) 0 := by
  exact if h0 : i < 16 then a38107_checkChunk_sound 0 16 a38107_chunk_0 i (by omega) h0
    else if h1 : i < 32 then a38107_checkChunk_sound 16 16 a38107_chunk_1 i (by omega) h1
    else if h2 : i < 48 then a38107_checkChunk_sound 32 16 a38107_chunk_2 i (by omega) h2
    else if h3 : i < 64 then a38107_checkChunk_sound 48 16 a38107_chunk_3 i (by omega) h3
    else if h4 : i < 80 then a38107_checkChunk_sound 64 16 a38107_chunk_4 i (by omega) h4
    else if h5 : i < 96 then a38107_checkChunk_sound 80 16 a38107_chunk_5 i (by omega) h5
    else if h6 : i < 112 then a38107_checkChunk_sound 96 16 a38107_chunk_6 i (by omega) h6
    else if h7 : i < 128 then a38107_checkChunk_sound 112 16 a38107_chunk_7 i (by omega) h7
    else if h8 : i < 144 then a38107_checkChunk_sound 128 16 a38107_chunk_8 i (by omega) h8
    else if h9 : i < 160 then a38107_checkChunk_sound 144 16 a38107_chunk_9 i (by omega) h9
    else if h10 : i < 176 then a38107_checkChunk_sound 160 16 a38107_chunk_10 i (by omega) h10
    else if h11 : i < 192 then a38107_checkChunk_sound 176 16 a38107_chunk_11 i (by omega) h11
    else if h12 : i < 208 then a38107_checkChunk_sound 192 16 a38107_chunk_12 i (by omega) h12
    else if h13 : i < 224 then a38107_checkChunk_sound 208 16 a38107_chunk_13 i (by omega) h13
    else if h14 : i < 240 then a38107_checkChunk_sound 224 16 a38107_chunk_14 i (by omega) h14
    else a38107_checkChunk_sound 240 15 a38107_chunk_15 i (by omega) (by omega)

theorem a38107_a_eq_tbl : ∀ i : ℕ, i ≤ 255 → a i = a38107_tbl.getD i 0
  | 0, _ => by rw [a_0]; rfl
  | i + 1, hi => by
    rw [a38107_a_step i (by omega), a38107_a_eq_tbl i (by omega), a38107_step_ok i (by omega)]

def a38107_sumUp (B lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (B / a38107_tbl.getD lo 0 + 1) + a38107_sumUp B (lo + 1) len

def a38107_sumLo (B lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (B / a38107_tbl.getD lo 0) + a38107_sumLo B (lo + 1) len

set_option maxRecDepth 8192 in
theorem a38107_tbl_pos :
    (List.range 254).all (fun t => decide (0 < a38107_tbl.getD (t + 2) 0)) = true := rfl

theorem a38107_a_pos {i : ℕ} (hi2 : 2 ≤ i) (hi255 : i ≤ 255) : 0 < a i := by
  rw [a38107_a_eq_tbl i hi255]
  have h := List.all_eq_true.mp a38107_tbl_pos (i - 2) (List.mem_range.mpr (by omega))
  have hlt := of_decide_eq_true h
  rwa [show i - 2 + 2 = i by omega] at hlt

theorem a38107_sum_le_sumUp (B : ℕ) (hB : 0 < B) :
    ∀ (len lo : ℕ), 2 ≤ lo → lo + len ≤ 256 →
      (∑ i ∈ Finset.Ico lo (lo + len), (1 : ℝ) / (a i : ℝ)) ≤
        (a38107_sumUp B lo len : ℝ) / (B : ℝ)
  | 0, lo, _, _ => by simp [a38107_sumUp]
  | len + 1, lo, hlo, hhi => by
    have hIco : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [mem_insert, mem_Ico]; omega
    have hnot : lo ∉ Finset.Ico (lo + 1) (lo + 1 + len) := by simp
    rw [hIco, Finset.sum_insert hnot, a38107_sumUp]
    have ha_pos : 0 < a lo := a38107_a_pos hlo (by omega)
    have hnat : B < a lo * (B / a lo + 1) := Nat.lt_mul_div_succ B ha_pos
    have htbl : a lo = a38107_tbl.getD lo 0 := a38107_a_eq_tbl lo (by omega)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have ha_pos_r : (0 : ℝ) < (a lo : ℝ) := by exact_mod_cast ha_pos
    have hterm : (1 : ℝ) / (a lo : ℝ) ≤ ((B / a38107_tbl.getD lo 0 + 1 : ℕ) : ℝ) / (B : ℝ) := by
      rw [← htbl, div_le_div_iff₀ ha_pos_r hB_pos, one_mul, mul_comm]
      exact_mod_cast hnat.le
    have hrest := a38107_sum_le_sumUp B hB len (lo + 1) (by omega) (by omega)
    calc
      1 / (a lo : ℝ) + ∑ i ∈ Finset.Ico (lo + 1) (lo + 1 + len), (1 : ℝ) / (a i : ℝ)
          ≤ ((B / a38107_tbl.getD lo 0 + 1 : ℕ) : ℝ) / (B : ℝ) +
              (a38107_sumUp B (lo + 1) len : ℝ) / (B : ℝ) := add_le_add hterm hrest
      _ = ((B / a38107_tbl.getD lo 0 + 1 + a38107_sumUp B (lo + 1) len : ℕ) : ℝ) / (B : ℝ) := by
            rw [Nat.cast_add (B / a38107_tbl.getD lo 0 + 1), add_div]

theorem a38107_sumLo_le_sum (B : ℕ) (hB : 0 < B) :
    ∀ (len lo : ℕ), 2 ≤ lo → lo + len ≤ 256 →
      (a38107_sumLo B lo len : ℝ) / (B : ℝ) ≤
        ∑ i ∈ Finset.Ico lo (lo + len), (1 : ℝ) / (a i : ℝ)
  | 0, lo, _, _ => by simp [a38107_sumLo]
  | len + 1, lo, hlo, hhi => by
    have hIco : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [mem_insert, mem_Ico]; omega
    have hnot : lo ∉ Finset.Ico (lo + 1) (lo + 1 + len) := by simp
    rw [hIco, Finset.sum_insert hnot, a38107_sumLo]
    have ha_pos : 0 < a lo := a38107_a_pos hlo (by omega)
    have hnat : a lo * (B / a lo) ≤ B := Nat.mul_div_le B (a lo)
    have htbl : a lo = a38107_tbl.getD lo 0 := a38107_a_eq_tbl lo (by omega)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have ha_pos_r : (0 : ℝ) < (a lo : ℝ) := by exact_mod_cast ha_pos
    have hterm : ((B / a38107_tbl.getD lo 0 : ℕ) : ℝ) / (B : ℝ) ≤ (1 : ℝ) / (a lo : ℝ) := by
      rw [← htbl, div_le_div_iff₀ hB_pos ha_pos_r, one_mul, mul_comm]
      exact_mod_cast hnat
    have hrest := a38107_sumLo_le_sum B hB len (lo + 1) (by omega) (by omega)
    calc
      ((B / a38107_tbl.getD lo 0 + a38107_sumLo B (lo + 1) len : ℕ) : ℝ) / (B : ℝ)
          = ((B / a38107_tbl.getD lo 0 : ℕ) : ℝ) / (B : ℝ) +
              (a38107_sumLo B (lo + 1) len : ℝ) / (B : ℝ) := by
            rw [Nat.cast_add, add_div]
      _ ≤ 1 / (a lo : ℝ) + ∑ i ∈ Finset.Ico (lo + 1) (lo + 1 + len), (1 : ℝ) / (a i : ℝ) :=
            add_le_add hterm hrest

set_option maxRecDepth 8192 in
theorem a38107_chk_3_17 : a38107_sumUp 1000000000 3 15 ≤ 1000000000 := by decide
set_option maxRecDepth 8192 in
theorem a38107_chk_3_18 : 3001 * 1000000000 ≤ 3000 * a38107_sumLo 1000000000 3 16 := by decide
set_option maxRecDepth 8192 in
theorem a38107_chk_4_73 : a38107_sumUp 1000000000 4 70 ≤ 1000000000 := by decide
set_option maxRecDepth 8192 in
theorem a38107_chk_4_74 : 3001 * 1000000000 ≤ 3000 * a38107_sumLo 1000000000 4 71 := by decide
set_option maxRecDepth 8192 in
theorem a38107_chk_5_255 : 255 * a38107_sumUp 1000000000 5 251 ≤ 235 * 1000000000 := by decide

theorem a38107_two_mul_add_three_le_pow : ∀ r : ℕ, 4 ≤ r → 2 * r + 3 ≤ 2 ^ r
  | 4, _ => by decide
  | r + 5, _ => by
    have ih := a38107_two_mul_add_three_le_pow (r + 4) (by omega)
    rw [pow_succ]
    omega

theorem a38107_chebyshev_bound (r i : ℕ) (hr : 4 ≤ r) (hlo : 2 ^ r ≤ i) (hhi : i < 2 ^ (r + 1)) :
    i * (i - 1) ≤ (2 * r + 2) * a i := by
  have h16_pow : 16 ≤ 2 ^ r := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hi16 : 16 ≤ i := h16_pow.trans hlo
  have hi2r : 2 * r + 3 ≤ i := (a38107_two_mul_add_three_le_pow r hr).trans hlo
  let m := (i ^ 2 - 1) / 2
  have hi2 : 256 ≤ i ^ 2 := by nlinarith
  have hm_bounds : i ^ 2 - 2 ≤ 2 * m ∧ 2 * m < i ^ 2 := by
    dsimp [m]
    omega
  have hm4 : 4 ≤ m := by omega
  have hcb_lt : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have h4pow : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2m_lt_r : 2 * m < 2 ^ (2 * r + 2) := by
    have hpow2 : i ^ 2 < 2 ^ (2 * r + 2) := by
      calc
        i ^ 2 < (2 ^ (r + 1)) ^ 2 := Nat.pow_lt_pow_left hhi (by decide)
        _ = 2 ^ ((r + 1) * 2) := (pow_mul 2 (r + 1) 2).symm
        _ = 2 ^ (2 * r + 2) := by ring_nf
    omega
  have hm_lt_r : m < 2 ^ (2 * r + 2) := by omega
  have hsub : m.centralBinom.primeFactors ⊆ Nat.primesBelow (i ^ 2) := by
    intro p hp
    obtain ⟨hp_prime, hpd, hm0⟩ := Nat.mem_primeFactors.mp hp
    have hpos : 0 < m.centralBinom.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hm0).mp hpd
    have hp_le : p ≤ 2 * m := Nat.le_two_mul_of_factorization_centralBinom_pos hpos
    exact Nat.mem_primesBelow.mpr ⟨by omega, hp_prime⟩
  have hcb_prod : m.centralBinom = ∏ p ∈ m.centralBinom.primeFactors, p ^ m.centralBinom.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self (Nat.centralBinom_ne_zero m)
    simpa only [Finsupp.prod, Nat.support_factorization] using h.symm
  have hcb_bound : m.centralBinom ≤ (2 ^ (2 * r + 2)) ^ a i := by
    calc
      m.centralBinom = ∏ p ∈ m.centralBinom.primeFactors, p ^ m.centralBinom.factorization p := hcb_prod
      _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, 2 ^ (2 * r + 2) := by
        refine Finset.prod_le_prod' fun p _ => ?_
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact (Nat.pow_factorization_choose_le (by omega : 0 < 2 * m)).trans h2m_lt_r.le
      _ = (2 ^ (2 * r + 2)) ^ m.centralBinom.primeFactors.card := Finset.prod_const _
      _ ≤ (2 ^ (2 * r + 2)) ^ a i :=
        Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hsub)
  have hpow_chain : 2 ^ (2 * m) < 2 ^ ((2 * r + 2) * (a i + 1)) := by
    calc
      2 ^ (2 * m) = 4 ^ m := h4pow.symm
      _ < m * m.centralBinom := hcb_lt
      _ < 2 ^ (2 * r + 2) * (2 ^ (2 * r + 2)) ^ a i :=
        Nat.mul_lt_mul_of_lt_of_le' hm_lt_r hcb_bound (Nat.centralBinom_pos m)
      _ = (2 ^ (2 * r + 2)) ^ (a i + 1) := (pow_succ' (2 ^ (2 * r + 2)) (a i)).symm
      _ = 2 ^ ((2 * r + 2) * (a i + 1)) := (pow_mul 2 (2 * r + 2) (a i + 1)).symm
  have hexp_lt : 2 * m < (2 * r + 2) * a i + (2 * r + 2) := by
    have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_chain
    have hmul_exp : (2 * r + 2) * (a i + 1) = (2 * r + 2) * a i + (2 * r + 2) := by ring
    omega
  have hii : i * (i - 1) = i ^ 2 - i := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
  omega

theorem a38107_inv_telescope (u : ℕ) (hu : 2 ≤ u) :
    ∀ n : ℕ, (∑ i ∈ Finset.Ico u (u + n), ((1 : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 / (i : ℝ))) =
      1 / ((u - 1 : ℕ) : ℝ) - 1 / ((u + n - 1 : ℕ) : ℝ)
  | 0 => by simp
  | n + 1 => by
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega),
      a38107_inv_telescope u hu n]
    have hsub : u + n + 1 - 1 = u + n := by omega
    rw [hsub]
    ring

theorem a38107_block_bound (r : ℕ) (hr : 4 ≤ r) :
    (∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (1 : ℝ) / (a i : ℝ)) ≤
      (2 * (r : ℝ) + 4) / ((2 ^ r : ℝ) - 1) -
        (2 * ((r + 1 : ℕ) : ℝ) + 4) / ((2 ^ (r + 1) : ℝ) - 1) := by
  have h16 : 16 ≤ 2 ^ r := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hterm : ∀ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
      (1 : ℝ) / (a i : ℝ) ≤ (2 * (r : ℝ) + 2) * ((1 : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 / (i : ℝ)) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi16 : 16 ≤ i := h16.trans hi.1
    have hnat : i * (i - 1) ≤ (2 * r + 2) * a i := a38107_chebyshev_bound r i hr hi.1 hi.2
    have hprod_pos : 0 < i * (i - 1) := Nat.mul_pos (by omega) (by omega)
    have ha_pos : 0 < a i := by
      by_contra h0
      have hz : a i = 0 := by omega
      rw [hz, Nat.mul_zero] at hnat
      omega
    have hr_i : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hr_im1 : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < i - 1 by omega)
    have hr_a : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha_pos
    have hsub : (1 : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 / (i : ℝ) =
        1 / (((i - 1 : ℕ) : ℝ) * (i : ℝ)) := by
      have him1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have him1_ne : (i : ℝ) - 1 ≠ 0 := by linarith [him1, hr_im1]
      rw [him1]
      field_simp [hr_i.ne', him1_ne]
      ring
    rw [hsub, mul_one_div, div_le_div_iff₀ hr_a (mul_pos hr_im1 hr_i), one_mul]
    have hreal : ((i : ℝ) * ((i - 1 : ℕ) : ℝ)) ≤ (2 * (r : ℝ) + 2) * (a i : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum : (∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (1 : ℝ) / (a i : ℝ)) ≤
      (2 * (r : ℝ) + 2) * (1 / ((2 ^ r - 1 : ℕ) : ℝ) - 1 / ((2 ^ (r + 1) - 1 : ℕ) : ℝ)) := by
    calc
      (∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (1 : ℝ) / (a i : ℝ))
          ≤ ∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
              (2 * (r : ℝ) + 2) * ((1 : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 / (i : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = (2 * (r : ℝ) + 2) * ∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
            ((1 : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 / (i : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = (2 * (r : ℝ) + 2) * (1 / ((2 ^ r - 1 : ℕ) : ℝ) - 1 / ((2 ^ (r + 1) - 1 : ℕ) : ℝ)) := by
            have hadd : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
            rw [hadd, a38107_inv_telescope (2 ^ r) (by omega) (2 ^ r), ← hadd]
  have hc1 : ((2 ^ r - 1 : ℕ) : ℝ) = (2 ^ r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hc2 : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) = (2 ^ (r + 1) : ℝ) - 1 := by
    have h32 : 1 ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
    rw [Nat.cast_sub h32]
    push_cast
    rfl
  rw [hc1, hc2] at hsum
  have hx16 : (16 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hcast : ((16 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h16
    push_cast at hcast
    exact hcast
  have hx1 : (0 : ℝ) < (2 ^ r : ℝ) - 1 := by linarith
  have hpow_r1 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := pow_succ' 2 r
  have h2x1 : (0 : ℝ) < 2 * (2 : ℝ) ^ r - 1 := by linarith
  have halg : (2 * (r : ℝ) + 2) * (1 / ((2 ^ r : ℝ) - 1) - 1 / ((2 ^ (r + 1) : ℝ) - 1)) ≤
      (2 * (r : ℝ) + 4) / ((2 ^ r : ℝ) - 1) -
        (2 * ((r + 1 : ℕ) : ℝ) + 4) / ((2 ^ (r + 1) : ℝ) - 1) := by
    rw [← sub_nonneg, hpow_r1]
    have hdiff : ((2 * (r : ℝ) + 4) / ((2 ^ r : ℝ) - 1) -
        (2 * ((r + 1 : ℕ) : ℝ) + 4) / (2 * (2 ^ r : ℝ) - 1)) -
        (2 * (r : ℝ) + 2) * (1 / ((2 ^ r : ℝ) - 1) - 1 / (2 * (2 ^ r : ℝ) - 1)) =
        2 / (((2 ^ r : ℝ) - 1) * (2 * (2 ^ r : ℝ) - 1)) := by
      push_cast
      field_simp [hx1.ne', h2x1.ne']
      ring
    rw [hdiff]
    exact div_nonneg (by norm_num) (mul_pos hx1 h2x1).le
  exact hsum.trans halg

theorem a38107_dyadic_sum_bound (R : ℕ) (hR : 4 ≤ R) :
    ∀ m : ℕ, (∑ i ∈ Finset.Ico (2 ^ R) (2 ^ (R + m)), (1 : ℝ) / (a i : ℝ)) ≤
      (2 * (R : ℝ) + 4) / ((2 ^ R : ℝ) - 1) -
        (2 * ((R + m : ℕ) : ℝ) + 4) / ((2 ^ (R + m) : ℝ) - 1)
  | 0 => by simp
  | m + 1 => by
    have h12 : 2 ^ R ≤ 2 ^ (R + m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h23 : 2 ^ (R + m) ≤ 2 ^ (R + (m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hunion : Finset.Ico (2 ^ R) (2 ^ (R + (m + 1))) =
        Finset.Ico (2 ^ R) (2 ^ (R + m)) ∪ Finset.Ico (2 ^ (R + m)) (2 ^ (R + (m + 1))) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico (2 ^ R) (2 ^ (R + m)))
        (Finset.Ico (2 ^ (R + m)) (2 ^ (R + (m + 1)))) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
    have ih := a38107_dyadic_sum_bound R hR m
    have hb := a38107_block_bound (R + m) (by omega)
    rw [show R + m + 1 = R + (m + 1) by omega] at hb
    linarith

theorem a38107_tail_lt (R K : ℕ) (hR : 4 ≤ R) :
    (∑ i ∈ Finset.Icc (2 ^ R) K, (1 : ℝ) / (a i : ℝ)) <
      (2 * (R : ℝ) + 4) / ((2 ^ R : ℝ) - 1) := by
  let m := K + 1
  have hKlt : K < 2 ^ (R + m) := by
    calc
      K < 2 ^ K := Nat.lt_two_pow_self
      _ ≤ 2 ^ (R + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : Finset.Icc (2 ^ R) K ⊆ Finset.Ico (2 ^ R) (2 ^ (R + m)) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    exact ⟨hi.1, hi.2.trans_lt hKlt⟩
  have hle : (∑ i ∈ Finset.Icc (2 ^ R) K, (1 : ℝ) / (a i : ℝ)) ≤
      ∑ i ∈ Finset.Ico (2 ^ R) (2 ^ (R + m)), (1 : ℝ) / (a i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hbound := a38107_dyadic_sum_bound R hR m
  have h16 : 16 ≤ 2 ^ (R + m) := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ (R + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos_num : (0 : ℝ) < 2 * ((R + m : ℕ) : ℝ) + 4 := by positivity
  have hpos_den : (0 : ℝ) < (2 ^ (R + m) : ℝ) - 1 := by
    have : (16 : ℝ) ≤ (2 : ℝ) ^ (R + m) := by
      have hcast : ((16 : ℕ) : ℝ) ≤ ((2 ^ (R + m) : ℕ) : ℝ) := by exact_mod_cast h16
      push_cast at hcast
      exact hcast
    linarith
  have hpos_rem : (0 : ℝ) < (2 * ((R + m : ℕ) : ℝ) + 4) / ((2 ^ (R + m) : ℝ) - 1) :=
    div_pos hpos_num hpos_den
  linarith

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2.H1 := by
  refine ⟨fun K => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hsub : Finset.Icc 5 K ⊆ Finset.Ico 5 256 ∪ Finset.Icc 256 K := by
      intro i hi
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hi ⊢
      omega
    have hdisj : Disjoint (Finset.Ico 5 256) (Finset.Icc 256 K) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
      omega
    have hle : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / (a i : ℝ)) ≤
        (∑ i ∈ Finset.Ico 5 256, (1 : ℝ) / (a i : ℝ)) +
          ∑ i ∈ Finset.Icc 256 K, (1 : ℝ) / (a i : ℝ) := by
      have h1 : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / (a i : ℝ)) ≤
          ∑ i ∈ Finset.Ico 5 256 ∪ Finset.Icc 256 K, (1 : ℝ) / (a i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg (a i)))
      rwa [Finset.sum_union hdisj] at h1
    have hhead_up := a38107_sum_le_sumUp 1000000000 (by decide) 251 5 (by decide) (by decide)
    rw [show 5 + 251 = 256 by decide] at hhead_up
    have hhead_num : (a38107_sumUp 1000000000 5 251 : ℝ) / (1000000000 : ℝ) ≤ 235 / 255 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hnat : ((255 * a38107_sumUp 1000000000 5 251 : ℕ) : ℝ) ≤
          ((235 * 1000000000 : ℕ) : ℝ) := by
        exact_mod_cast a38107_chk_5_255
      push_cast at hnat
      linarith
    have htail := a38107_tail_lt 8 K (by decide)
    have htail_num : (2 * ((8 : ℕ) : ℝ) + 4) / ((2 ^ 8 : ℝ) - 1) = 20 / 255 := by norm_num
    rw [htail_num] at htail
    linarith
  · have htail := a38107_tail_lt 18 K (by decide)
    have htail_num : (2 * ((18 : ℕ) : ℝ) + 4) / ((2 ^ 18 : ℝ) - 1) ≤ 1 / 3000 := by norm_num
    exact htail.trans_le htail_num
  · rw [show Finset.Icc 3 17 = Finset.Ico 3 (3 + 15) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    have hup := a38107_sum_le_sumUp 1000000000 (by decide) 15 3 (by decide) (by decide)
    have hnat : (a38107_sumUp 1000000000 3 15 : ℝ) / (1000000000 : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact_mod_cast a38107_chk_3_17
    linarith
  · rw [show Finset.Icc 3 18 = Finset.Ico 3 (3 + 16) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    have hlo := a38107_sumLo_le_sum 1000000000 (by decide) 16 3 (by decide) (by decide)
    have hnat : 1 + 1 / (3000 : ℝ) ≤ (a38107_sumLo 1000000000 3 16 : ℝ) / (1000000000 : ℝ) := by
      have hcast : ((3001 * 1000000000 : ℕ) : ℝ) ≤
          ((3000 * a38107_sumLo 1000000000 3 16 : ℕ) : ℝ) := by
        exact_mod_cast a38107_chk_3_18
      push_cast at hcast
      rw [le_div_iff₀ (by norm_num)]
      linarith
    linarith
  · rw [show Finset.Icc 4 73 = Finset.Ico 4 (4 + 70) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    have hup := a38107_sum_le_sumUp 1000000000 (by decide) 70 4 (by decide) (by decide)
    have hnat : (a38107_sumUp 1000000000 4 70 : ℝ) / (1000000000 : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact_mod_cast a38107_chk_4_73
    linarith
  · rw [show Finset.Icc 4 74 = Finset.Ico 4 (4 + 71) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    have hlo := a38107_sumLo_le_sum 1000000000 (by decide) 71 4 (by decide) (by decide)
    have hnat : 1 + 1 / (3000 : ℝ) ≤ (a38107_sumLo 1000000000 4 71 : ℝ) / (1000000000 : ℝ) := by
      have hcast : ((3001 * 1000000000 : ℕ) : ℝ) ≤
          ((3000 * a38107_sumLo 1000000000 4 71 : ℕ) : ℝ) := by
        exact_mod_cast a38107_chk_4_74
      push_cast at hcast
      rw [le_div_iff₀ (by norm_num)]
      linarith
    linarith
