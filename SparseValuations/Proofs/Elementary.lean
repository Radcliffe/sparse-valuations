import SparseValuations.Common

open Finset

namespace SparseValuations.ElementaryAux

open SparseValuations

theorem digits_ex : Nat.digits 10 9003008 = [8,0,0,3,0,0,9] := by norm_num
theorem positions_ex : digitPositions 10 9003008 = [0,3,6] := by
  unfold digitPositions; rw [digits_ex]; rfl
theorem kpos1 : kpos 10 9003008 1 = 0 := by unfold kpos; rw [positions_ex]; rfl
theorem kpos2 : kpos 10 9003008 2 = 3 := by unfold kpos; rw [positions_ex]; rfl
theorem kpos3 : kpos 10 9003008 3 = 6 := by unfold kpos; rw [positions_ex]; rfl
theorem dig1 : dig 10 9003008 1 = 8 := by unfold dig; rw [kpos1, digits_ex]; rfl
theorem dig2 : dig 10 9003008 2 = 3 := by unfold dig; rw [kpos2, digits_ex]; rfl
theorem nz_ex : nzDigits 10 9003008 = 3 := by unfold nzDigits; rw [digits_ex]; rfl
theorem v2_10 : padicValNat 2 10 = 1 := by
  have : padicValNat 2 (2 * 5) = padicValNat 2 2 + padicValNat 2 5 :=
    padicValNat.mul (by norm_num) (by norm_num)
  rw [show (10:ℕ) = 2 * 5 from rfl, this, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
theorem v2_N : padicValNat 2 9003008 = 13 := by
  have : padicValNat 2 (2 ^ 13 * 1099) = padicValNat 2 (2 ^ 13) + padicValNat 2 1099 :=
    padicValNat.mul (by norm_num) (by norm_num)
  rw [show (9003008:ℕ) = 2 ^ 13 * 1099 by norm_num, this, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
theorem trunc1 : trunc 10 9003008 1 = 8 := by
  simp [trunc, dig1, kpos1]
theorem trunc2 : trunc 10 9003008 2 = 3008 := by
  rw [trunc, Finset.sum_Icc_succ_top (by norm_num)]
  simp [dig1, kpos1, dig2, kpos2]
theorem tIndex_ex : tIndex 10 2 9003008 = 3 := by
  have h : ¬ ∃ j, 1 ≤ j ∧ j < nzDigits 10 9003008 ∧
      padicValNat 2 9003008 < padicValNat 2 10 * kpos 10 9003008 (j + 1) := by
    rintro ⟨j, h1, h2, h3⟩
    rw [nz_ex] at h2
    rw [v2_N, v2_10] at h3
    interval_cases j
    · rw [kpos2] at h3; norm_num at h3
    · rw [kpos3] at h3; norm_num at h3
  unfold tIndex
  rw [dite_cond_eq_false (eq_false h), nz_ex]

set_option exponentiation.threshold 400 in
theorem lam_ex : 3.32 < lam 10 2 ∧ lam 10 2 < 3.33 := by
  unfold lam
  rw [v2_10, pow_one]
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have a1 := Real.log_pow (2:ℝ) 332
  have a2 := Real.log_pow (2:ℝ) 333
  have a3 := Real.log_pow (10:ℝ) 100
  push_cast at a1 a2 a3
  have l1 : Real.log ((2:ℝ) ^ 332) < Real.log ((10:ℝ) ^ 100) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by decide : (2:ℕ) ^ 332 < 10 ^ 100))
  have l2 : Real.log ((10:ℝ) ^ 100) < Real.log ((2:ℝ) ^ 333) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by decide : (10:ℕ) ^ 100 < 2 ^ 333))
  push_cast
  constructor
  · rw [lt_div_iff₀ h2]; linarith
  · rw [div_lt_iff₀ h2]; linarith

theorem example_5_aux :
    padicValNat 2 10 = 1 ∧ 3.32 < lam 10 2 ∧ lam 10 2 < 3.33 ∧
    (9003008 : ℕ) = 9 * 10 ^ 6 + 3 * 10 ^ 3 + 8 ∧ (9003008 : ℕ) = 2 ^ 13 * 1099 ∧
    nzDigits 10 9003008 = 3 ∧
    kpos 10 9003008 1 = 0 ∧ kpos 10 9003008 2 = 3 ∧ kpos 10 9003008 3 = 6 ∧
    padicValNat 2 9003008 = 13 ∧ tIndex 10 2 9003008 = 3 ∧
    trunc 10 9003008 1 = 8 ∧ (8 : ℕ) = 2 ^ 3 ∧
    trunc 10 9003008 2 = 3008 ∧ (3008 : ℕ) = 2 ^ 6 * 47 ∧
    2 ^ kpos 10 9003008 2 ∣ trunc 10 9003008 1 ∧ 2 ^ kpos 10 9003008 3 ∣ trunc 10 9003008 2 ∧
    (∀ k M : ℕ, 0 < M → M < 10 → 2 ^ k ∣ M → k ≤ 3) ∧
    (∀ k M : ℕ, 0 < M → M < 10 ^ 4 → 2 ^ k ∣ M → k ≤ 13) := by
  refine ⟨v2_10, lam_ex.1, lam_ex.2, by norm_num, by norm_num, nz_ex, kpos1, kpos2, kpos3, v2_N,
    tIndex_ex, trunc1, by norm_num, trunc2, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [kpos2, trunc1]; norm_num
  · rw [kpos3, trunc2]; norm_num
  · intro k M hM hM10 hk
    have h1 := Nat.le_of_dvd hM hk
    by_contra hc
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro k M hM hM10 hk
    have h1 := Nat.le_of_dvd hM hk
    by_contra hc
    have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hM10 this
    omega

theorem remark_14_i_aux : ∀ n q : ℕ, 1 ≤ n → q.Prime → padicValNat q (lcmUpTo n) = Nat.log q n := by
  intro n q _ hq
  rw [← Nat.factorization_def _ hq]
  exact Nat.factorization_lcmUpto n hq

theorem remark_14_iii_aux : ∀ b n q : ℕ, 2 ≤ b → 1 ≤ n → q.Prime →
      padicValNat q (stripB b (lcmUpTo n)) ≤ padicValNat q (lcmUpTo n) ∧
      (padicValNat q (lcmUpTo n) : ℝ) ≤ Real.logb 2 n := by
  intro b n q hb hn hq
  have := Fact.mk hq
  have hL : lcmUpTo n ≠ 0 := Nat.lcmUpto_ne_zero n
  constructor
  · unfold stripB
    rw [padicValNat.div_of_dvd (pow_multiplicity_dvd b (lcmUpTo n))]
    exact Nat.sub_le _ _
  · rw [remark_14_i_aux n q hn hq]
    calc (Nat.log q n : ℝ) ≤ Nat.log 2 n := by
          exact_mod_cast Nat.log_anti_left (by norm_num) hq.two_le
      _ ≤ Real.logb 2 n := by exact_mod_cast Real.natLog_le_logb n 2

/-! ## Lemma 11 -/

/-- The length of `[a, a + len] ∩ (-∞, x]` (for `len ≥ 0`). -/
def psi (a len x : ℝ) : ℝ := min len (max 0 (x - a))

theorem psi_nonneg {a len : ℝ} (h : 0 ≤ len) (x : ℝ) : 0 ≤ psi a len x :=
  le_min h (le_max_left _ _)

theorem psi_le (a len x : ℝ) : psi a len x ≤ len := min_le_left _ _

theorem psi_mono (a len : ℝ) {x y : ℝ} (h : x ≤ y) : psi a len x ≤ psi a len y :=
  min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem psi_eq {a len x : ℝ} (h : x ∈ Set.Icc a (a + len)) : psi a len x = x - a := by
  unfold psi
  rw [max_eq_right (by linarith [h.1]), min_eq_right (by linarith [h.2])]

open Classical in
/-- The number of intervals `I i` met by `u 1, …, u j`. -/
noncomputable def ecount {k : ℕ} (I : Fin k → Set ℝ) (u : ℕ → ℝ) (j : ℕ) : ℕ :=
  (univ.filter (fun i => ∃ j' ∈ Icc 1 j, u j' ∈ I i)).card

theorem ecount_mono {k : ℕ} (I : Fin k → Set ℝ) (u : ℕ → ℝ) {j₁ j : ℕ} (h : j₁ ≤ j) :
    ecount I u j₁ ≤ ecount I u j := by
  classical
  unfold ecount
  apply card_le_card
  intro i
  simp only [mem_filter, mem_univ, true_and, mem_Icc]
  rintro ⟨j', hj', hu⟩
  exact ⟨j', ⟨hj'.1, hj'.2.trans h⟩, hu⟩

theorem ecount_le {k : ℕ} (I : Fin k → Set ℝ) (u : ℕ → ℝ) (j : ℕ) : ecount I u j ≤ k := by
  classical
  unfold ecount
  exact (card_le_univ _).trans (by simp)

theorem lemma_11_aux (J n : ℕ) (θ η c₀ ℓ M : ℝ) (hJ : 1 ≤ J) (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hc₀ : 0 ≤ c₀) (u : ℕ → ℝ) (hu1 : u 1 = 0)
    (hmono : ∀ j, 1 ≤ j → j < J → u j ≤ u (j + 1))
    (hinc : ∀ j, 1 ≤ j → j < J → u (j + 1) - u j ≤ θ)
    (W : Set ℝ) (k : ℕ) (I : Fin k → Set ℝ) (a len : Fin k → ℝ) (hk : (k : ℝ) ≤ M)
    (hW : W = ⋃ i, I i) (hI : ∀ i, (I i).OrdConnected) (hIa : ∀ i, I i ⊆ Set.Icc (a i) (a i + len i))
    (hlen0 : ∀ i, 0 ≤ len i) (hlen : ∑ i, len i ≤ ℓ)
    (hslow : ∀ j, 1 ≤ j → j ≤ J → c₀ < u j → u j ∉ W → n ≤ j ∧ u j - u (j - n + 1) ≤ η) :
    u J ≤ c₀ + ℓ + M * θ + (J - 1 : ℝ) * η / (n - 1 : ℝ) := by
  classical
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- `u` is nondecreasing on `[1, J]`
  have hmono' : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → u i ≤ u j := by
    intro i j hi hij hjJ
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hmono j (by omega) (by omega))
  set S : ℕ → ℝ := fun j => ∑ i, psi (a i) (len i) (u j) with hS
  have hSmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → S i ≤ S j := fun i j h1 h2 h3 =>
    sum_le_sum fun x _ => psi_mono _ _ (hmono' i j h1 h2 h3)
  have hSnonneg : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun x _ => psi_nonneg (hlen0 x) _
  have hfrac : ∀ j₁ j : ℕ, j₁ ≤ j → ((j₁ : ℝ) - 1) * η / ((n : ℝ) - 1) ≤ ((j : ℝ) - 1) * η / ((n : ℝ) - 1) := by
    intro j₁ j h
    have : (j₁ : ℝ) ≤ j := by exact_mod_cast h
    apply div_le_div_of_nonneg_right _ hn1.le
    exact mul_le_mul_of_nonneg_right (by linarith) hη
  have hE : ∀ j₁ j : ℕ, j₁ ≤ j → θ * (ecount I u j₁ : ℝ) ≤ θ * (ecount I u j : ℝ) := by
    intro j₁ j h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ecount_mono I u h) hθ
  have claim : ∀ j, 1 ≤ j → j ≤ J →
      u j ≤ c₀ + S j + θ * (ecount I u j : ℝ) + ((j : ℝ) - 1) * η / ((n : ℝ) - 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro h1 hjJ
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have hfr0 : 0 ≤ ((j : ℝ) - 1) * η / ((n : ℝ) - 1) :=
      div_nonneg (mul_nonneg (by linarith) hη) hn1.le
    have hθE : 0 ≤ θ * (ecount I u j : ℝ) := mul_nonneg hθ (by positivity)
    by_cases hc : u j ≤ c₀
    · linarith [hSnonneg j]
    rw [not_le] at hc
    by_cases hWj : u j ∈ W
    · rw [hW] at hWj
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hWj
      have hj2 : 2 ≤ j := by
        by_contra h'
        have : j = 1 := by omega
        subst this
        linarith
      obtain ⟨j₁, rfl⟩ : ∃ j₁, j = j₁ + 1 := ⟨j - 1, by omega⟩
      have ih₁ := ih j₁ (by omega) (by omega) (by omega)
      have hfr := hfrac j₁ (j₁ + 1) (by omega)
      have hle := hmono' j₁ (j₁ + 1) (by omega) (by omega) hjJ
      by_cases hi₁ : u j₁ ∈ I i
      · -- a step inside the interval `I i`
        have hd : u (j₁ + 1) - u j₁ ≤ S (j₁ + 1) - S j₁ := by
          simp only [hS, ← sum_sub_distrib]
          have hterm : u (j₁ + 1) - u j₁ =
              psi (a i) (len i) (u (j₁ + 1)) - psi (a i) (len i) (u j₁) := by
            rw [psi_eq (hIa i hi), psi_eq (hIa i hi₁)]; ring
          rw [hterm]
          exact single_le_sum (f := fun x => psi (a x) (len x) (u (j₁ + 1)) - psi (a x) (len x) (u j₁))
            (fun x _ => sub_nonneg.mpr (psi_mono _ _ hle)) (mem_univ i)
        linarith [hE j₁ (j₁ + 1) (by omega)]
      · -- a step leaving the interval `I i`
        have hstep := hinc j₁ (by omega) (by omega)
        have hcount : ecount I u j₁ + 1 ≤ ecount I u (j₁ + 1) := by
          unfold ecount
          apply card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              exact ⟨j₁ + 1, mem_Icc.mpr ⟨h1, le_rfl⟩, hi⟩
            · simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
              intro j' hj' hu'
              rw [mem_Icc] at hj'
              have h₁ := hmono' j' j₁ hj'.1 hj'.2 (by omega)
              exact hi₁ ((hI i).out hu' hi ⟨h₁, hle⟩)
          · intro x
            simp only [mem_filter, mem_univ, true_and, mem_Icc]
            rintro ⟨j', hj', hu⟩
            exact ⟨j', ⟨hj'.1, by omega⟩, hu⟩
        have hcount' : (ecount I u j₁ : ℝ) + 1 ≤ ecount I u (j₁ + 1) := by exact_mod_cast hcount
        have : θ * (ecount I u j₁ : ℝ) + θ ≤ θ * (ecount I u (j₁ + 1) : ℝ) := by
          nlinarith
        linarith [hSmono j₁ (j₁ + 1) (by omega) (by omega) hjJ]
    · -- a jump of length `n - 1`
      obtain ⟨hnj, hη'⟩ := hslow j h1 hjJ hc hWj
      have ih' := ih (j - n + 1) (by omega) (by omega) (by omega)
      have hcast : ((j - n + 1 : ℕ) : ℝ) = (j : ℝ) - n + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hnj]; simp
      have key : (((j - n + 1 : ℕ) : ℝ) - 1) * η / ((n : ℝ) - 1) + η =
          ((j : ℝ) - 1) * η / ((n : ℝ) - 1) := by
        rw [hcast]; field_simp; ring
      linarith [hSmono (j - n + 1) j (by omega) (by omega) hjJ, hE (j - n + 1) j (by omega)]
  have hfin := claim J hJ le_rfl
  have h1 : S J ≤ ℓ := (sum_le_sum fun i _ => psi_le (a i) (len i) (u J)).trans hlen
  have h2 : θ * (ecount I u J : ℝ) ≤ M * θ := by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left
      ((show (ecount I u J : ℝ) ≤ k by exact_mod_cast ecount_le I u J).trans hk) hθ
  linarith

/-! ## Lemma 4: digit positions and truncations -/

theorem filter_length_aux (L : List ℕ) :
    ((List.range L.length).filter (fun i => L.getD i 0 ≠ 0)).length =
      L.countP (fun d => d ≠ 0) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.countP_cons, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    split_ifs <;> simp_all

theorem length_positions (b N : ℕ) : (digitPositions b N).length = nzDigits b N :=
  filter_length_aux _

theorem mem_positions {b N x : ℕ} :
    x ∈ digitPositions b N ↔ x < (Nat.digits b N).length ∧ (Nat.digits b N).getD x 0 ≠ 0 := by
  simp [digitPositions]

theorem positions_pairwise (b N : ℕ) : (digitPositions b N).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem kpos_eq_getElem {b N i : ℕ} (h : i < (digitPositions b N).length) :
    kpos b N (i + 1) = (digitPositions b N)[i] := by
  simp [kpos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem kpos_spec {b N i : ℕ} (h : i < nzDigits b N) :
    kpos b N (i + 1) < (Nat.digits b N).length ∧ (Nat.digits b N).getD (kpos b N (i + 1)) 0 ≠ 0 := by
  rw [← length_positions] at h
  rw [kpos_eq_getElem h, ← mem_positions]
  exact List.getElem_mem h

theorem kpos_strict {b N i i' : ℕ} (h : i < i') (h' : i' < nzDigits b N) :
    kpos b N (i + 1) < kpos b N (i' + 1) := by
  rw [← length_positions] at h'
  rw [kpos_eq_getElem (by omega), kpos_eq_getElem h']
  exact List.pairwise_iff_getElem.mp (positions_pairwise b N) i i' (by omega) h' h

theorem kpos_lt_iff {b N i i' : ℕ} (h : i < nzDigits b N) (h' : i' < nzDigits b N) :
    kpos b N (i + 1) < kpos b N (i' + 1) ↔ i < i' := by
  constructor
  · intro hk
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with hc | hc
    · exact absurd (kpos_strict hc h) (by omega)
    · subst hc; omega
  · intro hi; exact kpos_strict hi h'

theorem exists_kpos {b N x : ℕ} (hx : (Nat.digits b N).getD x 0 ≠ 0) :
    ∃ i < nzDigits b N, kpos b N (i + 1) = x := by
  have hlt : x < (Nat.digits b N).length := by
    by_contra hc
    exact hx (List.getD_eq_default _ _ (by omega))
  have hmem : x ∈ digitPositions b N := mem_positions.mpr ⟨hlt, hx⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨i, by rw [← length_positions]; exact hi, kpos_eq_getElem hi⟩

/-- `G c = ∑_{x < c} D_x b^x`: the number formed by the lowest `c` base-`b` digits of `N`. -/
def G (b N c : ℕ) : ℕ := Nat.ofDigits b ((Nat.digits b N).take c)

theorem G_zero (b N : ℕ) : G b N 0 = 0 := by simp [G]

theorem G_succ (b N c : ℕ) : G b N (c + 1) = G b N c + (Nat.digits b N).getD c 0 * b ^ c := by
  unfold G
  rw [List.take_add_one, List.getD_eq_getElem?_getD]
  cases h : (Nat.digits b N)[c]? with
  | none => simp
  | some x =>
    have hc : c < (Nat.digits b N).length := (List.getElem?_eq_some_iff.mp h).1
    rw [Nat.ofDigits_append, List.length_take, min_eq_left hc.le]
    simp [Nat.ofDigits_singleton]
    ring

theorem G_lt {b : ℕ} (hb : 2 ≤ b) (N c : ℕ) : G b N c < b ^ c := by
  unfold G
  calc Nat.ofDigits b ((Nat.digits b N).take c) < b ^ ((Nat.digits b N).take c).length :=
        Nat.ofDigits_lt_base_pow_length (by omega)
          (fun x hx => Nat.digits_lt_base (by omega) (List.mem_of_mem_take hx))
    _ ≤ b ^ c := Nat.pow_le_pow_right (by omega) (List.length_take_le _ _)

theorem G_split (b N c : ℕ) (hc : c ≤ (Nat.digits b N).length) :
    N = G b N c + b ^ c * Nat.ofDigits b ((Nat.digits b N).drop c) := by
  conv_lhs => rw [← Nat.ofDigits_digits b N, ← List.take_append_drop c (Nat.digits b N)]
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hc]
  rfl

theorem G_full (b N c : ℕ) (hc : (Nat.digits b N).length ≤ c) : G b N c = N := by
  unfold G
  rw [List.take_of_length_le hc, Nat.ofDigits_digits]

theorem G_gap (b N c c' : ℕ) (h : c ≤ c')
    (hz : ∀ x, c ≤ x → x < c' → (Nat.digits b N).getD x 0 = 0) : G b N c' = G b N c := by
  induction c', h using Nat.le_induction with
  | base => rfl
  | succ c' hcc ih =>
    rw [G_succ, ih (fun x h1 h2 => hz x h1 (by omega)), hz c' hcc (by omega)]
    simp

theorem trunc_zero (b N : ℕ) : trunc b N 0 = 0 := by simp [trunc]

theorem trunc_succ (b N j : ℕ) :
    trunc b N (j + 1) = trunc b N j + dig b N (j + 1) * b ^ kpos b N (j + 1) := by
  unfold trunc
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- The truncation `N_j` equals `G c` for every cut `c` between `k_j` and `k_{j+1}`. -/
theorem trunc_eq_G (b N : ℕ) : ∀ j, j ≤ nzDigits b N → ∀ c,
    (∀ i < j, kpos b N (i + 1) < c) →
    (∀ i, j ≤ i → i < nzDigits b N → c ≤ kpos b N (i + 1)) → trunc b N j = G b N c := by
  intro j
  induction j with
  | zero =>
    intro _ c _ h2
    rw [trunc_zero, G_gap b N 0 c (Nat.zero_le _), G_zero]
    intro x _ hx
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := exists_kpos hne
    have := h2 i (Nat.zero_le _) hi
    omega
  | succ j ih =>
    intro hj c h1 h2
    have hjm : j < nzDigits b N := by omega
    have e1 : trunc b N j = G b N (kpos b N (j + 1)) := by
      apply ih (by omega)
      · intro i hi; exact kpos_strict hi hjm
      · intro i hi him
        rcases Nat.lt_or_eq_of_le hi with hi | hi
        · exact (kpos_strict hi him).le
        · rw [hi]
    have hc : kpos b N (j + 1) < c := h1 j (by omega)
    rw [trunc_succ, e1, G_gap b N (kpos b N (j + 1) + 1) c hc, G_succ]
    · rfl
    · intro x hx1 hx2
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := exists_kpos hne
      have hji : j < i := (kpos_lt_iff hjm hi).mp (by omega)
      have := h2 i (by omega) hi
      omega

theorem trunc_eq_G_top {b N j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ nzDigits b N) :
    trunc b N j = G b N (kpos b N j + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  apply trunc_eq_G b N _ h2
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | hi
    · have := kpos_strict hi (by omega : j < nzDigits b N); omega
    · rw [hi]; omega
  · intro i hi him
    have := kpos_strict (by omega : j < i) him
    omega

theorem trunc_eq_G_next {b N j : ℕ} (h : j < nzDigits b N) :
    trunc b N j = G b N (kpos b N (j + 1)) := by
  apply trunc_eq_G b N _ h.le
  · intro i hi; exact kpos_strict hi h
  · intro i hi him
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · exact (kpos_strict hi him).le
    · rw [hi]

theorem trunc_full (b N : ℕ) : trunc b N (nzDigits b N) = N := by
  rw [trunc_eq_G b N _ le_rfl ((Nat.digits b N).length), G_full b N _ le_rfl]
  · intro i hi; exact (kpos_spec hi).1
  · intro i hi him; omega

theorem trunc_pos {b N j : ℕ} (hb : 2 ≤ b) (h1 : 1 ≤ j) (h2 : j ≤ nzDigits b N) : 0 < trunc b N j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [trunc_succ]
  have hd : dig b N (j + 1) ≠ 0 := (kpos_spec (by omega : j < nzDigits b N)).2
  have : 0 < b ^ kpos b N (j + 1) := pow_pos (by omega) _
  have : 0 < dig b N (j + 1) * b ^ kpos b N (j + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hd) this
  omega

theorem trunc_lt {b N j : ℕ} (hb : 2 ≤ b) (h1 : 1 ≤ j) (h2 : j ≤ nzDigits b N) :
    trunc b N j < b ^ kappa b N j := by
  rw [trunc_eq_G_top h1 h2]
  exact G_lt hb N _

/-- For `j < m`, anything dividing `N` and `b^{k_{j+1}}` divides `N_j`. -/
theorem dvd_trunc {b N j x : ℕ} (h : j < nzDigits b N) (hN : x ∣ N)
    (hb : x ∣ b ^ kpos b N (j + 1)) : x ∣ trunc b N j := by
  have hs := G_split b N (kpos b N (j + 1)) (kpos_spec h).1.le
  rw [trunc_eq_G_next h]
  have h2 : x ∣ b ^ kpos b N (j + 1) * Nat.ofDigits b ((Nat.digits b N).drop (kpos b N (j + 1))) :=
    Dvd.dvd.mul_right hb _
  rw [hs] at hN
  exact (Nat.dvd_add_right h2).mp (by rwa [add_comm] at hN)

theorem log_ineq {p b a κ : ℕ} (hp : 0 < p) (h : p ^ a < b ^ κ) :
    (a : ℝ) * Real.log p < κ * Real.log b := by
  have h' : ((p : ℝ)) ^ a < (b : ℝ) ^ κ := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

theorem lemma_4_aux {b p N : ℕ} (h : Hyp b p N) :
    (∀ j, 1 ≤ j → j < tIndex b p N →
      padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
      (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
      lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
    (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b := by
  have := Fact.mk h.prime
  have hb := h.two_le
  have hp2 := h.prime.two_le
  set m := nzDigits b N with hm
  set V := padicValNat p N with hV
  set e := padicValNat p b with he
  have he1 : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) h.dvd
  have hm1 : 1 ≤ m := by
    by_contra hc
    have h0 : m = 0 := by omega
    have := trunc_full b N
    rw [← hm, h0, trunc_zero] at this
    exact absurd this.symm (Nat.pos_iff_ne_zero.mp h.pos)
  -- facts about `t`
  have ht : tIndex b p N ≤ m ∧ 1 ≤ tIndex b p N ∧
      (∀ j, 1 ≤ j → j < tIndex b p N → e * kpos b N (j + 1) ≤ V) ∧
      (tIndex b p N < m → V < e * kpos b N (tIndex b p N + 1)) := by
    unfold tIndex
    split_ifs with hex
    · obtain ⟨s1, s2, s3⟩ := Nat.find_spec hex
      refine ⟨s2.le, s1, ?_, fun _ => s3⟩
      intro j hj1 hj2
      have := Nat.find_min hex hj2
      simp only [not_and, not_lt] at this
      exact this hj1 (hj2.trans s2)
    · simp only [not_exists, not_and, not_lt] at hex
      refine ⟨le_rfl, hm1, fun j hj1 hj2 => hex j hj1 hj2, fun h' => absurd h' (lt_irrefl _)⟩
  obtain ⟨htm, ht1, htlt, htspec⟩ := ht
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogpe : Real.log ((p : ℝ) ^ e) = e * Real.log p := Real.log_pow _ _
  have hlogpe_pos : 0 < Real.log ((p : ℝ) ^ e) := by
    rw [hlogpe]; exact mul_pos (by exact_mod_cast he1) hlogp
  have hpe_dvd : p ^ e ∣ b := pow_padicValNat_dvd
  have hpV : p ^ V ∣ N := pow_padicValNat_dvd
  refine ⟨?_, ?_⟩
  · intro j hj1 hjt
    have hjm : j < m := lt_of_lt_of_le hjt htm
    have hev := htlt j hj1 hjt
    set k' := kpos b N (j + 1) with hk'
    have hdvd : p ^ (e * k') ∣ trunc b N j := by
      apply dvd_trunc hjm
      · exact (pow_dvd_pow p hev).trans hpV
      · rw [pow_mul]; exact pow_dvd_pow_of_dvd hpe_dvd k'
    have htpos := trunc_pos hb hj1 hjm.le
    refine ⟨(padicValNat_dvd_iff_le htpos.ne').mp hdvd, ?_, ?_⟩
    · have hlt : p ^ (e * k') < b ^ kappa b N j :=
        lt_of_le_of_lt (Nat.le_of_dvd htpos hdvd) (trunc_lt hb hj1 hjm.le)
      have hl := log_ineq (by omega) hlt
      have hlam : lam b p * kappa b N j = Real.log b * kappa b N j / Real.log ((p : ℝ) ^ e) := by
        unfold lam; rw [← he]; ring
      rw [hlam, show (kappa b N (j + 1) : ℝ) = k' + 1 by simp [kappa, hk']]
      have : (k' : ℝ) < Real.log b * kappa b N j / Real.log ((p : ℝ) ^ e) := by
        rw [lt_div_iff₀ hlogpe_pos, hlogpe]
        push_cast at hl
        linarith
      linarith
    · have : (1 : ℝ) ≤ kappa b N j := by unfold kappa; push_cast; linarith [(Nat.cast_nonneg (kpos b N j) : (0:ℝ) ≤ _)]
      linarith
  · set t := tIndex b p N with htdef
    have hdvd : p ^ V ∣ trunc b N t := by
      rcases Nat.lt_or_eq_of_le htm with htm' | htm'
      · apply dvd_trunc htm' hpV
        exact (pow_dvd_pow p (htspec htm').le).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hpe_dvd _)
      · rw [htm', hm, trunc_full]; exact hpV
    have htpos := trunc_pos hb ht1 htm
    have hlt : p ^ V < b ^ kappa b N t :=
      lt_of_le_of_lt (Nat.le_of_dvd htpos hdvd) (trunc_lt hb ht1 htm)
    have hl := log_ineq (by omega) hlt
    rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlogp]
    exact hl

end SparseValuations.ElementaryAux
