import SparseValuations.Common

open Finset

namespace SparseValuations.AssemblyAux

open SparseValuations

/-! ## Digits -/

lemma length_filter_range (l : List ℕ) :
    ((List.range l.length).filter (fun i => l.getD i 0 ≠ 0)).length = l.countP (· ≠ 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.countP_cons]
    have : ((fun i => decide ((a :: l).getD i 0 ≠ 0)) ∘ Nat.succ) = fun i => decide (l.getD i 0 ≠ 0) := by
      funext i; simp
    rw [this]
    by_cases ha : a = 0 <;> simp [ha] <;> simpa using ih

lemma length_digitPositions (b N : ℕ) : (digitPositions b N).length = nzDigits b N := by
  unfold digitPositions nzDigits
  exact length_filter_range _

lemma digitPositions_pairwise (b N : ℕ) : (digitPositions b N).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma kpos_lt_succ {b N j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ nzDigits b N) :
    kpos b N j < kpos b N (j + 1) := by
  unfold kpos
  have hl := length_digitPositions b N
  have h1 : j - 1 < (digitPositions b N).length := by omega
  have h2 : j + 1 - 1 < (digitPositions b N).length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  exact List.pairwise_iff_getElem.mp (digitPositions_pairwise b N) _ _ h1 h2 (by omega)

lemma digits_head {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) :
    Nat.digits b N = N % b :: Nat.digits b (N / b) := Nat.digits_def' (by omega) hN

lemma kpos_one {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hbN : ¬ b ∣ N) : kpos b N 1 = 0 := by
  have hmod : N % b ≠ 0 := fun h => hbN (Nat.dvd_of_mod_eq_zero h)
  unfold kpos digitPositions
  rw [digits_head hb hN, List.length_cons, List.range_succ_eq_map, List.filter_cons]
  simp [hmod]

lemma nzDigits_pos {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hbN : ¬ b ∣ N) : 1 ≤ nzDigits b N := by
  have hmod : N % b ≠ 0 := fun h => hbN (Nat.dvd_of_mod_eq_zero h)
  unfold nzDigits
  rw [digits_head hb hN, List.countP_cons]
  simp [hmod]

lemma kappa_one {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hbN : ¬ b ∣ N) : kappa b N 1 = 1 := by
  simp [kappa, kpos_one hb hN hbN]

lemma tIndex_le (b p N : ℕ) : tIndex b p N ≤ nzDigits b N := by
  unfold tIndex
  split_ifs with h
  · exact (Nat.find_spec h).2.1.le
  · exact le_rfl

lemma one_le_tIndex {b p N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hbN : ¬ b ∣ N) :
    1 ≤ tIndex b p N := by
  unfold tIndex
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact nzDigits_pos hb hN hbN


/-! ## Sizes of `λ`, `log_p b`, `σ` -/

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

lemma log_le_self' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx; linarith

lemma pe_bounds {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    1 ≤ padicValNat p b ∧ 2 ≤ p ^ padicValNat p b ∧ p ^ padicValNat p b ≤ b := by
  have := Fact.mk hp
  have h1 : 1 ≤ padicValNat p b :=
    (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hpb)
  refine ⟨h1, ?_, Nat.le_of_dvd (by omega) pow_padicValNat_dvd⟩
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ padicValNat p b := Nat.pow_le_pow_right hp.pos h1

lemma lam_bounds {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    1 ≤ lam b p ∧ lam b p ≤ 2 * b := by
  obtain ⟨-, h2, hle⟩ := pe_bounds hb hp hpb
  have hc2 : (2 : ℝ) ≤ ((p : ℝ) ^ padicValNat p b) := by exact_mod_cast h2
  have hcle : ((p : ℝ) ^ padicValNat p b) ≤ b := by exact_mod_cast hle
  have hl2 : Real.log 2 ≤ Real.log ((p : ℝ) ^ padicValNat p b) := Real.log_le_log (by norm_num) hc2
  have hlb : Real.log ((p : ℝ) ^ padicValNat p b) ≤ Real.log b := Real.log_le_log (by linarith) hcle
  have h12 := log_two_gt_half
  have hpos : 0 < Real.log ((p : ℝ) ^ padicValNat p b) := by linarith
  have hbpos : (0 : ℝ) < b := by positivity
  have hlogb := log_le_self' hbpos
  unfold lam
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    nlinarith

lemma logb_bounds {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    1 ≤ Real.logb p b ∧ Real.logb p b ≤ 2 * b := by
  have hc2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hcle : (p : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd (by omega) hpb
  have hl2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hc2
  have hlb : Real.log p ≤ Real.log b := Real.log_le_log (by linarith) hcle
  have h12 := log_two_gt_half
  have hpos : 0 < Real.log p := by linarith
  have hbpos : (0 : ℝ) < b := by positivity
  have hlogb := log_le_self' hbpos
  unfold Real.logb
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    nlinarith

lemma sigma_bounds (b : ℕ) : 1 ≤ sigma b ∧ sigma b ≤ b + 2 := by
  unfold sigma Splaces
  constructor
  · exact Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := b.primeFactors.attach)
      (f := fun q => Place.prime ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩)
    have h2 : b.primeFactors.card ≤ (Finset.range (b + 1)).card :=
      Finset.card_le_card (fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hq)))
    simp only [Finset.card_attach, Finset.card_range] at h1 h2
    omega

/-! ## The statements of Lemmas 4, 10, 11 (copied from `Main.lean`), as abbreviations -/

/-- The statement of `SparseValuations.lemma_4`. -/
def L4 : Prop := ∀ {b p N : ℕ}, Hyp b p N →
    (∀ j, 1 ≤ j → j < tIndex b p N →
      padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
      (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
      lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
    (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b

/-- The statement of `SparseValuations.lemma_10`. -/
def L10 : Prop := EvertseFerrettiHyp → ∀ (b p n : ℕ), 2 ≤ b → p.Prime → p ∣ b → 2 ≤ n →
    ∃ (k : ℕ) (β : Fin k → ℝ), (k : ℝ) ≤ Mconst b p n ∧
      ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
        (kappa b N j : ℝ) < K1 b p n ∨
          Real.log (kappa b N j) ∈ ⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n))

/-- The statement of `SparseValuations.lemma_11`. -/
def L11 : Prop := ∀ (J n : ℕ) (θ η c₀ ℓ M : ℝ), 1 ≤ J → 2 ≤ n → 0 ≤ θ → 0 ≤ η →
    0 ≤ c₀ → 0 ≤ ℓ → 0 ≤ M → ∀ (u : ℕ → ℝ), u 1 = 0 →
    (∀ j, 1 ≤ j → j < J → u j ≤ u (j + 1)) →
    (∀ j, 1 ≤ j → j < J → u (j + 1) - u j ≤ θ) →
    ∀ (W : Set ℝ) (k : ℕ) (I : Fin k → Set ℝ) (a len : Fin k → ℝ), (k : ℝ) ≤ M →
    W = ⋃ i, I i → (∀ i, (I i).OrdConnected) → (∀ i, I i ⊆ Set.Icc (a i) (a i + len i)) →
    (∀ i, 0 ≤ len i) → ∑ i, len i ≤ ℓ →
    (∀ j, 1 ≤ j → j ≤ J → c₀ < u j → u j ∉ W → n ≤ j ∧ u j - u (j - n + 1) ≤ η) →
    u J ≤ c₀ + ℓ + M * θ + (J - 1 : ℝ) * η / (n - 1 : ℝ)

/-! ## Elementary facts about the constants -/

lemma omega_ge_one {b p n : ℕ} (hl : 1 ≤ lam b p) (hn : 2 ≤ n) : 1 ≤ omega b p n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : (11 / 12 : ℝ) ≤ Real.log (6 * n) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 6 * (n : ℝ)) (by positivity)
    have : (6 * (n : ℝ))⁻¹ ≤ 1 / 12 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  unfold omega
  have : (16 : ℝ) ≤ 8 * lam b p * n := by nlinarith
  nlinarith

lemma Mconst_nonneg {b p n : ℕ} (hl : 1 ≤ lam b p) (hn : 2 ≤ n) : 0 ≤ Mconst b p n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (24 * lam b p * n) := Real.log_nonneg (by nlinarith)
  have hl0 : 0 ≤ lam b p := by linarith
  unfold Mconst
  apply mul_nonneg
  · apply pow_nonneg; positivity
  · apply mul_nonneg _ hlog; positivity

lemma K0_ge {b p n : ℕ} :
    K1 b p n ≤ K0 b p n ∧ 4 * lam b p * n ≤ K0 b p n ∧ (lam b p + 1) ^ (n - 1) ≤ K0 b p n := by
  unfold K0
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma K0_ge_one {b p n : ℕ} (hl : 1 ≤ lam b p) (hn : 2 ≤ n) : 1 ≤ K0 b p n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := (K0_ge (b := b) (p := p) (n := n)).2.1
  nlinarith

/-! ## Growth of `κ_j` -/

lemma kappa_pos (b N j : ℕ) : (0 : ℝ) < kappa b N j := by
  unfold kappa; positivity

lemma kappa_le_pow (h4 : L4) {b p N : ℕ} (hyp : Hyp b p N) :
    ∀ j, 1 ≤ j → j ≤ tIndex b p N → (kappa b N j : ℝ) ≤ (lam b p + 1) ^ (j - 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp [kappa_one hyp.two_le hyp.pos hyp.not_dvd]
  | succ j hj ih =>
    intro hjt
    have h := (h4 hyp).1 j hj (by omega)
    have hl := (lam_bounds hyp.two_le hyp.prime hyp.dvd).1
    calc (kappa b N (j + 1) : ℝ) ≤ (lam b p + 1) * kappa b N j := by linarith [h.2.1, h.2.2]
      _ ≤ (lam b p + 1) * (lam b p + 1) ^ (j - 1) := by
          gcongr
          exact ih (by omega)
      _ = (lam b p + 1) ^ (j + 1 - 1) := by
          rw [← pow_succ']; congr 1; omega

/-! ## Step 1 of the proof of Theorem 1: a bound for each `n` -/

lemma log_kappa_t_le (h4 : L4) (h10 : L10) (h11 : L11) (hEF : EvertseFerrettiHyp) {b p N : ℕ}
    (hyp : Hyp b p N) (n : ℕ) (hn : 2 ≤ n) :
    Real.log (kappa b N (tIndex b p N)) ≤
      Real.log (K0 b p n) + Mconst b p n * Real.log (2 * omega b p n) +
        Mconst b p n * Real.log (lam b p + 1) + Real.log (lam b p + 1) +
        nzDigits b N * Real.log (4 * lam b p) / (n - 1) := by
  have hb := hyp.two_le
  have hp := hyp.prime
  have hpb := hyp.dvd
  have hN := hyp.pos
  have hbN := hyp.not_dvd
  have hl := (lam_bounds hb hp hpb).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k, β, hk, hU⟩ := h10 hEF b p n hb hp hpb hn
  have hω := omega_ge_one (b := b) (p := p) hl hn
  have hlog2ω : 0 ≤ Real.log (2 * omega b p n) := Real.log_nonneg (by linarith)
  have hM := Mconst_nonneg (b := b) (p := p) hl hn
  have hθ : 0 ≤ Real.log (lam b p + 1) := Real.log_nonneg (by linarith)
  have hη : 0 ≤ Real.log (4 * lam b p) := Real.log_nonneg (by linarith)
  have hK0 := K0_ge_one (b := b) (p := p) hl hn
  have hc0 : 0 ≤ Real.log (K0 b p n) := Real.log_nonneg hK0
  have hrest : 0 ≤ (nzDigits b N : ℝ) * Real.log (4 * lam b p) / (n - 1) := by
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) hη); linarith
  have hMlog : 0 ≤ Mconst b p n * Real.log (2 * omega b p n) := mul_nonneg hM hlog2ω
  have hMθ : 0 ≤ Mconst b p n * Real.log (lam b p + 1) := mul_nonneg hM hθ
  have ht1 := one_le_tIndex (p := p) hb hN hbN
  have htm := tIndex_le b p N
  rcases Nat.lt_or_ge (tIndex b p N) 2 with ht2 | ht2
  · have : tIndex b p N = 1 := by omega
    rw [this, kappa_one hb hN hbN]
    simp only [Nat.cast_one, Real.log_one]
    linarith
  set t := tIndex b p N with ht
  set J := t - 1 with hJ
  have hslow : ∀ j, 1 ≤ j → j ≤ J → Real.log (K0 b p n) < Real.log (kappa b N j) →
      Real.log (kappa b N j) ∉ ⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n)) →
      n ≤ j ∧ Real.log (kappa b N j) - Real.log (kappa b N (j - n + 1)) ≤ Real.log (4 * lam b p) := by
    intro j hj1 hjJ hc hW
    have hjt : j < t := by omega
    have hκpos := kappa_pos b N j
    have hκ : K0 b p n < kappa b N j := (Real.log_lt_log_iff (by linarith) hκpos).mp hc
    have hpow := kappa_le_pow h4 hyp j hj1 hjt.le
    have hK := (K0_ge (b := b) (p := p) (n := n))
    have hlt : (lam b p + 1) ^ (n - 1) < (lam b p + 1) ^ (j - 1) := by linarith
    have hnj : n - 1 < j - 1 := (pow_lt_pow_iff_right₀ (by linarith)).mp hlt
    refine ⟨by omega, ?_⟩
    have hnotgood : ¬ IsGood b p N n j := by
      intro hg
      rcases hU N hN hbN j hg with h | h
      · linarith
      · exact hW h
    have hng : ¬ (4 * lam b p * max ((kappa b N (j - n + 1) : ℕ) : ℝ) (n : ℝ) ≤ (kappa b N j : ℝ)) :=
      fun h => hnotgood ⟨by omega, hjt, h⟩
    push Not at hng
    have hκs : (kappa b N j : ℝ) < 4 * lam b p * kappa b N (j - n + 1) := by
      rcases le_total ((kappa b N (j - n + 1) : ℕ) : ℝ) (n : ℝ) with h | h
      · rw [max_eq_right h] at hng; linarith
      · rw [max_eq_left h] at hng; exact hng
    have hspos := kappa_pos b N (j - n + 1)
    rw [sub_le_iff_le_add, ← Real.log_mul (by linarith) hspos.ne']
    exact Real.log_le_log hκpos hκs.le
  have hmono : ∀ j, 1 ≤ j → j < J → Real.log (kappa b N j) ≤ Real.log (kappa b N (j + 1)) := by
    intro j hj1 hjJ
    apply Real.log_le_log (kappa_pos b N j)
    have := kpos_lt_succ (b := b) (N := N) hj1 (by omega)
    unfold kappa; exact_mod_cast (by omega)
  have hinc : ∀ j, 1 ≤ j → j < J →
      Real.log (kappa b N (j + 1)) - Real.log (kappa b N j) ≤ Real.log (lam b p + 1) := by
    intro j hj1 hjJ
    have h := (h4 hyp).1 j hj1 (by omega)
    rw [sub_le_iff_le_add, ← Real.log_mul (by linarith) (kappa_pos b N j).ne']
    exact Real.log_le_log (kappa_pos b N _) (by linarith [h.2.1, h.2.2])
  have key := h11 J n (Real.log (lam b p + 1)) (Real.log (4 * lam b p)) (Real.log (K0 b p n))
    (k * Real.log (2 * omega b p n)) (Mconst b p n) (by omega) hn hθ hη hc0
    (mul_nonneg (Nat.cast_nonneg _) hlog2ω) hM (fun j => Real.log (kappa b N j))
    (by simp [kappa_one hb hN hbN]) hmono hinc
    (⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n))) k
    (fun i => Set.Ioo (β i) (β i + Real.log (2 * omega b p n))) β
    (fun _ => Real.log (2 * omega b p n)) hk rfl (fun _ => Set.ordConnected_Ioo)
    (fun _ => Set.Ioo_subset_Icc_self) (fun _ => hlog2ω) (by simp) hslow
  beta_reduce at key
  -- the last step `t - 1 → t`
  have hlast := (h4 hyp).1 J (by omega) (by omega)
  have hJt : J + 1 = t := by omega
  rw [hJt] at hlast
  have hstep : Real.log (kappa b N t) ≤ Real.log (lam b p + 1) + Real.log (kappa b N J) := by
    rw [← Real.log_mul (by linarith) (kappa_pos b N J).ne']
    exact Real.log_le_log (kappa_pos b N _) (by linarith [hlast.2.1, hlast.2.2])
  have hJm : (J : ℝ) - 1 ≤ nzDigits b N := by
    have : (J : ℝ) ≤ nzDigits b N := by exact_mod_cast (by omega : J ≤ nzDigits b N)
    linarith
  have hdiv : ((J : ℝ) - 1) * Real.log (4 * lam b p) / ((n : ℝ) - 1) ≤
      (nzDigits b N : ℝ) * Real.log (4 * lam b p) / (n - 1) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right hJm hη
  have hkM : (k : ℝ) * Real.log (2 * omega b p n) ≤ Mconst b p n * Real.log (2 * omega b p n) :=
    mul_le_mul_of_nonneg_right hk hlog2ω
  linarith

lemma step1 (h4 : L4) (h10 : L10) (h11 : L11) (hEF : EvertseFerrettiHyp) {b p N : ℕ}
    (hyp : Hyp b p N) (n : ℕ) (hn : 2 ≤ n) (hV : 1 ≤ padicValNat p N) :
    Real.log (2 + padicValNat p N) ≤
      (Real.log 3 + Real.log (Real.logb p b) + Real.log (K0 b p n) +
        Mconst b p n * (Real.log (2 * omega b p n) + Real.log (lam b p + 1)) +
        Real.log (lam b p + 1)) +
      nzDigits b N * Real.log (4 * lam b p) / (n - 1) := by
  have hk := log_kappa_t_le h4 h10 h11 hEF hyp n hn
  have hV' : (1 : ℝ) ≤ padicValNat p N := by exact_mod_cast hV
  have hlt := (h4 hyp).2
  have hlb := (logb_bounds hyp.two_le hyp.prime hyp.dvd).1
  have hκ := kappa_pos b N (tIndex b p N)
  have h1 : Real.log (2 + padicValNat p N) ≤ Real.log 3 + Real.log (padicValNat p N) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (padicValNat p N) ≤
      Real.log (kappa b N (tIndex b p N)) + Real.log (Real.logb p b) := by
    rw [← Real.log_mul hκ.ne' (by linarith)]
    exact Real.log_le_log (by linarith) hlt.le
  nlinarith

/-! ## Step 2: size of the `n`-dependent part of the bound -/

/-- The constant `K(b) = 256 (b+2)^2` used to bound the `n`-dependent terms. -/
def Kc (b : ℕ) : ℕ := 256 * (b + 2) ^ 2

/-- The `n`-dependent part of the bound of `step1`. -/
noncomputable def Gfun (b p n : ℕ) : ℝ :=
  Real.log 3 + Real.log (Real.logb p b) + Real.log (K0 b p n) +
    Mconst b p n * (Real.log (2 * omega b p n) + Real.log (lam b p + 1)) + Real.log (lam b p + 1)

lemma log_le_of_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ y :=
  (log_le_self' hx).trans h

set_option maxHeartbeats 4000000 in
lemma Gfun_le {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) (n : ℕ) (hn : 2 ≤ n) :
    Gfun b p n ≤ ((Kc b * n : ℕ) : ℝ) ^ (Kc b * n) := by
  obtain ⟨hl1, hl2⟩ := lam_bounds hb hp hpb
  obtain ⟨hg1, hg2⟩ := logb_bounds hb hp hpb
  obtain ⟨hs1, hs2⟩ := sigma_bounds b
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1' : (1 : ℝ) ≤ sigma b := by exact_mod_cast hs1
  have hs2' : (sigma b : ℝ) ≤ b + 2 := by exact_mod_cast hs2
  set x := lam b p with hx
  set B : ℝ := (b : ℝ) with hBdef
  set nn : ℝ := (n : ℝ) with hndef
  set Y : ℝ := ((Kc b * n : ℕ) : ℝ) with hY
  have hYdef : Y = 256 * (B + 2) ^ 2 * nn := by rw [hY]; push_cast [Kc]; ring
  have hY2 : 2 ≤ Y := by rw [hYdef]; nlinarith
  have hY1 : 1 ≤ Y := by linarith
  have hBY : 8 * B + 8 ≤ Y := by rw [hYdef]; nlinarith
  have hnY : nn ≤ Y := by
    rw [hYdef]; exact le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hxn : 4 * x * nn ≤ 8 * B * nn := by
    have := mul_le_mul_of_nonneg_right hl2 (by linarith : (0 : ℝ) ≤ nn); linarith
  have hxn1 : 2 ≤ x * nn := by nlinarith
  -- basic comparisons with `Y`
  have hBn : 1 ≤ B * nn := by nlinarith
  have cY : ∀ c : ℝ, c ≤ 256 → c * B * nn ≤ Y := by
    intro c hc; rw [hYdef]; nlinarith
  have cY2 : ∀ c : ℝ, 0 ≤ c → c ≤ 256 → c * B * (B + 2) * nn ^ 2 ≤ Y ^ 2 := by
    intro c hc0 hc; rw [hYdef]
    have h1 : c * B * (B + 2) ≤ (256 * (B + 2) ^ 2) ^ 2 := by nlinarith
    have h2 : 0 ≤ B * (B + 2) := by positivity
    calc c * B * (B + 2) * nn ^ 2 ≤ (256 * (B + 2) ^ 2) ^ 2 * nn ^ 2 := by gcongr
      _ = (256 * (B + 2) ^ 2 * nn) ^ 2 := by ring
  have hpowY : ∀ a c : ℕ, a ≤ c → Y ^ a ≤ Y ^ c := fun a c h => pow_le_pow_right₀ hY1 h
  -- (1), (2), (4)
  have t1 : Real.log 3 ≤ Y := log_le_of_le (by norm_num) (by linarith)
  have t2 : Real.log (Real.logb p b) ≤ Y :=
    log_le_of_le (by linarith) (by linarith)
  have t4 : Real.log (x + 1) ≤ Y := log_le_of_le (by linarith) (by linarith)
  -- (3)
  have hlogn : Real.log nn ≤ nn := log_le_self' (by linarith)
  have hlogb : 1 / 2 ≤ Real.log B := by
    have := Real.log_le_log (by norm_num) hB; linarith [log_two_gt_half]
  have hK1 : K1 b p n ≤ Y ^ 2 := by
    unfold K1
    have hlb : Real.logb b n ≤ 2 * nn := by
      unfold Real.logb; rw [div_le_iff₀ (by linarith)]; nlinarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ nn)]
    have hx0 : 0 ≤ 8 * x * nn := by positivity
    calc 8 * x * nn * Real.logb b n ≤ 8 * x * nn * (2 * nn) := by gcongr
      _ ≤ 32 * B * (B + 2) * nn ^ 2 := by nlinarith
      _ ≤ Y ^ 2 := cY2 32 (by norm_num) (by norm_num)
  have hY2n : Y ^ 2 ≤ Y ^ n := hpowY 2 n hn
  have hY1n : Y ≤ Y ^ n := by simpa using hpowY 1 n (by omega)
  have t3 : Real.log (K0 b p n) ≤ Y ^ n := by
    apply log_le_of_le (by linarith [K0_ge_one (b := b) (p := p) hl1 hn])
    unfold K0
    refine max_le (by linarith) (max_le (by linarith [cY 8 (by norm_num)]) ?_)
    calc (x + 1) ^ (n - 1) ≤ Y ^ (n - 1) := by
          gcongr; linarith
      _ ≤ Y ^ n := hpowY _ _ (by omega)
  -- (5)
  have hP : (7 * x * sigma b * nn ^ 2) ^ (n * sigma b) ≤ Y ^ (2 * (n * (b + 2))) := by
    have hbase : 7 * x * sigma b * nn ^ 2 ≤ Y ^ 2 := by
      have : 7 * x * sigma b * nn ^ 2 ≤ 14 * B * (B + 2) * nn ^ 2 := by
        have h1 : x * sigma b ≤ (2 * B) * (B + 2) := mul_le_mul hl2 hs2' (by linarith) (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg nn)
        calc 7 * x * sigma b * nn ^ 2 = 7 * (x * sigma b * nn ^ 2) := by ring
          _ ≤ 7 * ((2 * B) * (B + 2) * nn ^ 2) := by linarith
          _ = 14 * B * (B + 2) * nn ^ 2 := by ring
      linarith [cY2 14 (by norm_num) (by norm_num)]
    calc (7 * x * sigma b * nn ^ 2) ^ (n * sigma b) ≤ (Y ^ 2) ^ (n * sigma b) := by
          gcongr
      _ ≤ (Y ^ 2) ^ (n * (b + 2)) :=
          pow_le_pow_right₀ (one_le_pow₀ hY1) (Nat.mul_le_mul_left _ hs2)
      _ = Y ^ (2 * (n * (b + 2))) := by rw [← pow_mul]
  have hm' : 10 ^ 6 * 2 ^ (2 * n) * nn ^ 12 * (4 * x) ^ 2 * Real.log (24 * x * nn) ≤
      Y ^ (20 + 2 * n + 12 + 1 + 1) := by
    have a1 : (10 : ℝ) ^ 6 ≤ Y ^ 20 := by
      calc (10 : ℝ) ^ 6 ≤ 2 ^ 20 := by norm_num
        _ ≤ Y ^ 20 := by gcongr
    have a2 : (2 : ℝ) ^ (2 * n) ≤ Y ^ (2 * n) := by gcongr
    have a3 : nn ^ 12 ≤ Y ^ 12 := pow_le_pow_left₀ (by positivity) hnY 12
    have a4 : (4 * x) ^ 2 ≤ Y ^ 1 := by
      have h1 : (4 * x) ^ 2 ≤ (8 * B) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : 64 * B ^ 2 ≤ 256 * (B + 2) ^ 2 := by nlinarith
      have h2 : (8 * B) ^ 2 ≤ Y := by
        rw [hYdef]
        calc (8 * B) ^ 2 = 64 * B ^ 2 := by ring
          _ ≤ 256 * (B + 2) ^ 2 := h3
          _ ≤ 256 * (B + 2) ^ 2 * nn := le_mul_of_one_le_right (by positivity) (by linarith)
      rw [pow_one]; linarith
    have a5 : Real.log (24 * x * nn) ≤ Y ^ 1 := by
      rw [pow_one]
      have h1 := cY 48 (by norm_num)
      have h2 : 24 * x * nn ≤ 48 * B * nn := by
        linarith
      exact log_le_of_le (by positivity) (by linarith)
    have a5' : 0 ≤ Real.log (24 * x * nn) := Real.log_nonneg (by linarith)
    calc 10 ^ 6 * 2 ^ (2 * n) * nn ^ 12 * (4 * x) ^ 2 * Real.log (24 * x * nn)
        ≤ Y ^ 20 * Y ^ (2 * n) * Y ^ 12 * Y ^ 1 * Y ^ 1 := by
          gcongr
      _ = Y ^ (20 + 2 * n + 12 + 1 + 1) := by simp only [pow_add]
  have hlogs : Real.log (2 * omega b p n) + Real.log (x + 1) ≤ Y ^ 2 := by
    have hω := omega_ge_one (b := b) (p := p) hl1 hn
    have h1 : Real.log (2 * omega b p n) ≤ 2 * omega b p n := log_le_self' (by linarith)
    have h2 : Real.log (x + 1) ≤ x + 1 := log_le_self' (by linarith)
    have h3 : omega b p n ≤ 48 * x * nn ^ 2 := by
      unfold omega
      have : Real.log (6 * nn) ≤ 6 * nn := log_le_self' (by linarith)
      have : 0 ≤ 8 * x * nn := by positivity
      nlinarith
    have h4 : 2 * (48 * x * nn ^ 2) + x + 1 ≤ 200 * B * (B + 2) * nn ^ 2 := by nlinarith
    linarith [cY2 200 (by norm_num) (by norm_num)]
  have hM : Mconst b p n * (Real.log (2 * omega b p n) + Real.log (x + 1)) ≤
      Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) := by
    rw [pow_add, pow_add]
    unfold Mconst
    rw [← hx]
    have hm'0 : 0 ≤ 10 ^ 6 * 2 ^ (2 * n) * nn ^ 12 * (4 * x) ^ 2 * Real.log (24 * x * nn) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hl0 : 0 ≤ Real.log (2 * omega b p n) + Real.log (x + 1) :=
      add_nonneg (Real.log_nonneg (by linarith [omega_ge_one (b := b) (p := p) hl1 hn]))
        (Real.log_nonneg (by linarith))
    exact mul_le_mul (mul_le_mul hP hm' hm'0 (by positivity)) hlogs hl0 (by positivity)
  -- combine
  have hYE : Y ≤ Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) := by
    simpa using hpowY 1 _ (by omega)
  have hYnE : Y ^ n ≤ Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) :=
    hpowY n _ (by omega)
  have hsum : Gfun b p n ≤ 5 * Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) := by
    unfold Gfun; rw [← hx]; linarith
  have h5 : (5 : ℝ) ≤ Y ^ 3 := by nlinarith
  calc Gfun b p n ≤ 5 * Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) := hsum
    _ ≤ Y ^ 3 * Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2) := by gcongr
    _ = Y ^ (2 * (n * (b + 2)) + (20 + 2 * n + 12 + 1 + 1) + 2 + 3) := by ring
    _ ≤ Y ^ (Kc b * n) := by
        apply hpowY
        have : 2 * b + 26 ≤ Kc b := by
          have : b + 2 ≤ (b + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
          unfold Kc; omega
        have : (2 * b + 26) * n ≤ Kc b * n := Nat.mul_le_mul_right _ this
        nlinarith

/-! ## Step 2: choosing `n` -/

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

lemma log_le_two_sqrt {L : ℝ} (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have h1 : Real.log (Real.sqrt L) = Real.log L / 2 := Real.log_sqrt hL.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL)
  linarith

lemma choose_n (K : ℕ) (hK : 1 ≤ K) (m : ℝ) (hm : (3 : ℝ) ^ ((32 * K) ^ 2) ≤ m) :
    ∃ n : ℕ, 2 ≤ n ∧ ((K * n : ℕ) : ℝ) ^ (K * n) ≤ Real.exp (Real.log m / 2) ∧
      Real.log m / (8 * K * Real.log (Real.log m)) ≤ (n : ℝ) - 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  set L := Real.log m with hLdef
  have hL : ((32 * K : ℕ) : ℝ) ^ 2 ≤ L := by
    have h1 : Real.log ((3 : ℝ) ^ ((32 * K) ^ 2)) ≤ L := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at h1
    have h3 := one_lt_log_three
    have h4 : (((32 * K) ^ 2 : ℕ) : ℝ) ≤ ((32 * K) ^ 2 : ℕ) * Real.log 3 :=
      le_mul_of_one_le_right (by positivity) h3.le
    push_cast at h1 h4 ⊢; linarith
  push_cast at hL
  have hL3 : 3 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hlogLpos : 0 < Real.log L := by linarith
  have hsq : 32 * (K : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hlogsq := log_le_two_sqrt hLpos
  have h16 : 16 * K * Real.log L ≤ L := by
    have : 16 * K * Real.log L ≤ 16 * K * (2 * Real.sqrt L) := by gcongr
    nlinarith [Real.sqrt_nonneg L]
  set z := L / (4 * K * Real.log L) with hz
  have hden : 0 < 4 * (K : ℝ) * Real.log L := by positivity
  have hz4 : 4 ≤ z := by rw [hz, le_div_iff₀ hden]; linarith
  set n := ⌊z⌋₊ with hn
  have hnz : (n : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzn : z < n + 1 := Nat.lt_floor_add_one z
  have hn3 : 3 < n := by
    have : (3 : ℝ) < n := by linarith
    exact_mod_cast this
  refine ⟨n, by omega, ?_, ?_⟩
  · -- `(Kn)^(Kn) ≤ exp(L/2)`
    have hKn1 : (1 : ℝ) ≤ ((K * n : ℕ) : ℝ) := by
      have : 1 ≤ K * n := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hy : (0 : ℝ) < ((K * n : ℕ) : ℝ) := by linarith
    have hyz : ((K * n : ℕ) : ℝ) ≤ L / (4 * Real.log L) := by
      push_cast
      calc (K : ℝ) * n ≤ K * z := by gcongr
        _ = L / (4 * Real.log L) := by rw [hz]; field_simp
    have hyL : ((K * n : ℕ) : ℝ) ≤ L := by
      refine hyz.trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hlogy : Real.log ((K * n : ℕ) : ℝ) ≤ Real.log L := Real.log_le_log hy hyL
    rw [← Real.exp_log hy, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : ((K * n : ℕ) : ℝ) * Real.log ((K * n : ℕ) : ℝ) ≤ L / (4 * Real.log L) * Real.log L :=
      mul_le_mul hyz hlogy (Real.log_nonneg hKn1) (by positivity)
    have h2 : L / (4 * Real.log L) * Real.log L = L / 4 := by field_simp
    linarith
  · -- `n - 1 ≥ z / 2`
    have : L / (8 * K * Real.log L) = z / 2 := by rw [hz]; field_simp; ring
    rw [this]; linarith

/-! ## The function `f(m) = m log log (m+3) / log (m+2)` -/

lemma f_ge_eighth {m : ℝ} (hm : 1 ≤ m) :
    1 / 8 ≤ m * Real.log (Real.log (m + 3)) / Real.log (m + 2) := by
  have hl2 := Real.log_two_gt_d9
  have h4 : 1.386 ≤ Real.log (m + 3) := by
    have : Real.log 4 ≤ Real.log (m + 3) := Real.log_le_log (by norm_num) (by linarith)
    have h44 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    norm_num at hl2; linarith
  have h5 : 1 / 4 ≤ Real.log (Real.log (m + 3)) := by
    have := Real.one_sub_inv_le_log_of_pos (x := Real.log (m + 3)) (by linarith)
    have : (Real.log (m + 3))⁻¹ ≤ 1 / 1.386 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
    norm_num at *; linarith
  have h6 : 0 < Real.log (m + 2) := Real.log_pos (by linarith)
  have h7 : Real.log (m + 2) ≤ 2 * m := by
    have := Real.log_le_sub_one_of_pos (x := m + 2) (by linarith); linarith
  rw [le_div_iff₀ h6]
  nlinarith

lemma f_large {m : ℝ} (hm0 : 0 < m) (hL : 3 ≤ Real.log m) :
    Real.exp (Real.log m / 2) ≤ 4 * (m * Real.log (Real.log (m + 3)) / Real.log (m + 2)) ∧
    m * Real.log (Real.log m) / Real.log m ≤
      2 * (m * Real.log (Real.log (m + 3)) / Real.log (m + 2)) := by
  set L := Real.log m with hLdef
  have hm : Real.exp L = m := Real.exp_log hm0
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hm2 : 2 ≤ m := by
    rw [← hm]; have := Real.add_one_le_exp L; linarith
  have hLpos : 0 < L := by linarith
  have hlog3 : L ≤ Real.log (m + 3) := Real.log_le_log hm0 (by linarith)
  have hll1 : 1 ≤ Real.log (Real.log (m + 3)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hlm2 : Real.log (m + 2) ≤ 2 * L := by
    have : Real.log (m + 2) ≤ Real.log (m ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlm2pos : 0 < Real.log (m + 2) := Real.log_pos (by linarith)
  have hllL : Real.log L ≤ Real.log (Real.log (m + 3)) := Real.log_le_log hLpos hlog3
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- `f(m) ≥ m / (2L)`
  have hf : m / (2 * L) ≤ m * Real.log (Real.log (m + 3)) / Real.log (m + 2) := by
    rw [div_le_div_iff₀ (by positivity) hlm2pos]
    have : m * Real.log (m + 2) ≤ m * (2 * L) := by gcongr
    have h2 : m * (2 * L) * 1 ≤ m * (2 * L) * Real.log (Real.log (m + 3)) :=
      mul_le_mul_of_nonneg_left hll1 (by positivity)
    nlinarith
  constructor
  · have hexp : Real.exp (L / 2) * Real.exp (L / 2) = m := by
      rw [← Real.exp_add, ← hm]; ring_nf
    have hL2 : L ≤ 2 * Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
    have hpos := Real.exp_pos (L / 2)
    have : Real.exp (L / 2) ≤ 4 * (m / (2 * L)) := by
      rw [← hexp, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 : m * Real.log L / L ≤ m * Real.log (Real.log (m + 3)) / L := by gcongr
    have h2 : m * Real.log (Real.log (m + 3)) / L ≤
        2 * (m * Real.log (Real.log (m + 3)) / Real.log (m + 2)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hLpos hlm2pos]
      have : 0 ≤ m * Real.log (Real.log (m + 3)) := by positivity
      nlinarith
    linarith

/-! ## The elementary bound (4) in the form `log(2 + V) ≤ 4bm` -/

lemma elem_bound (h4 : L4) {b p N : ℕ} (hyp : Hyp b p N) :
    Real.log (2 + padicValNat p N) ≤ 4 * b * nzDigits b N := by
  have hb := hyp.two_le
  obtain ⟨hl1, hl2⟩ := lam_bounds hb hyp.prime hyp.dvd
  obtain ⟨hg1, hg2⟩ := logb_bounds hb hyp.prime hyp.dvd
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have ht1 := one_le_tIndex (p := p) hb hyp.pos hyp.not_dvd
  have htm := tIndex_le b p N
  have hm1 := nzDigits_pos hb hyp.pos hyp.not_dvd
  have hκ := kappa_le_pow h4 hyp (tIndex b p N) ht1 le_rfl
  have hV := (h4 hyp).2
  set m := nzDigits b N
  set t := tIndex b p N
  have hpow : (lam b p + 1) ^ (t - 1) ≤ (2 * (b : ℝ) + 1) ^ (m - 1) :=
    calc (lam b p + 1) ^ (t - 1) ≤ (2 * (b : ℝ) + 1) ^ (t - 1) := by gcongr
      _ ≤ (2 * (b : ℝ) + 1) ^ (m - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hP1 : 1 ≤ (2 * (b : ℝ) + 1) ^ (m - 1) := one_le_pow₀ (by linarith)
  have hκ0 := kappa_pos b N t
  have hV2 : (padicValNat p N : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (m - 1) * (2 * b) := by
    have : (kappa b N t : ℝ) * Real.logb p b ≤ (2 * (b : ℝ) + 1) ^ (m - 1) * (2 * b) :=
      mul_le_mul (hκ.trans hpow) hg2 (by linarith) (by positivity)
    linarith
  have h2V : 2 + (padicValNat p N : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (m + 1) := by
    have : (2 * (b : ℝ) + 1) ^ (m + 1) = (2 * (b : ℝ) + 1) ^ (m - 1) * (2 * b + 1) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [this]; nlinarith
  have hlog : Real.log (2 * (b : ℝ) + 1) ≤ 2 * b := by
    have := Real.log_le_sub_one_of_pos (x := 2 * (b : ℝ) + 1) (by linarith); linarith
  have hlog0 : 0 ≤ Real.log (2 * (b : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  calc Real.log (2 + padicValNat p N) ≤ Real.log ((2 * (b : ℝ) + 1) ^ (m + 1)) :=
        Real.log_le_log (by positivity) h2V
    _ = ((m : ℝ) + 1) * Real.log (2 * (b : ℝ) + 1) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (2 * m) * (2 * b) := mul_le_mul (by linarith) hlog hlog0 (by linarith)
    _ = 4 * b * m := by ring

/-! ## The bound for large `m` -/

lemma large_bound (h4 : L4) (h10 : L10) (h11 : L11) (hEF : EvertseFerrettiHyp) {b p N : ℕ}
    (hyp : Hyp b p N) (hm : (3 : ℝ) ^ ((32 * Kc b) ^ 2) ≤ nzDigits b N)
    (hV : 1 ≤ padicValNat p N) :
    Real.log (2 + padicValNat p N) ≤ (4 + 128 * Kc b * b) *
      ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
        Real.log (nzDigits b N + 2)) := by
  have hb := hyp.two_le
  obtain ⟨hl1, hl2⟩ := lam_bounds hb hyp.prime hyp.dvd
  have hK : 1 ≤ Kc b := by
    unfold Kc; have := Nat.one_le_pow 2 (b + 2) (by omega); omega
  obtain ⟨n, hn, hpow, hn1⟩ := choose_n (Kc b) hK _ hm
  have hs := step1 h4 h10 h11 hEF hyp n hn hV
  have hG := Gfun_le hb hyp.prime hyp.dvd n hn
  set m : ℝ := (nzDigits b N : ℝ) with hmdef
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hLbig : 3 ≤ Real.log m := by
    have h1 : Real.log ((3 : ℝ) ^ ((32 * Kc b) ^ 2)) ≤ Real.log m :=
      Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at h1
    have h2 : (3 : ℝ) ≤ (((32 * Kc b) ^ 2 : ℕ) : ℝ) := by
      have : 3 ≤ (32 * Kc b) ^ 2 :=
        le_trans (by omega) (Nat.le_self_pow (by norm_num) (32 * Kc b))
      exact_mod_cast this
    have h3 := mul_le_mul h2 one_lt_log_three.le (by norm_num) (by positivity)
    linarith
  obtain ⟨hf1, hf2⟩ := f_large hm0 hLbig
  have hf0 : 0 ≤ m * Real.log (Real.log (m + 3)) / Real.log (m + 2) := by
    have := f_ge_eighth (m := m) (by
      have : (1 : ℝ) ≤ 3 ^ ((32 * Kc b) ^ 2) := one_le_pow₀ (by norm_num)
      linarith)
    linarith
  set f := m * Real.log (Real.log (m + 3)) / Real.log (m + 2) with hf
  set L := Real.log m with hL
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hK' : (1 : ℝ) ≤ Kc b := by exact_mod_cast hK
  have hw : 0 < L / (8 * Kc b * Real.log L) := by
    apply div_pos (by linarith); positivity
  have hη0 : 0 ≤ Real.log (4 * lam b p) := Real.log_nonneg (by linarith)
  have hη : Real.log (4 * lam b p) ≤ 8 * b := by
    have := log_le_self' (x := 4 * lam b p) (by linarith); linarith
  -- the second term
  have h2 : m * Real.log (4 * lam b p) / ((n : ℝ) - 1) ≤
      16 * Kc b * Real.log (4 * lam b p) * f := by
    calc m * Real.log (4 * lam b p) / ((n : ℝ) - 1)
        ≤ m * Real.log (4 * lam b p) / (L / (8 * Kc b * Real.log L)) :=
          div_le_div_of_nonneg_left (by positivity) hw hn1
      _ = 8 * Kc b * Real.log (4 * lam b p) * (m * Real.log L / L) := by
          field_simp
      _ ≤ 8 * Kc b * Real.log (4 * lam b p) * (2 * f) := by gcongr
      _ = 16 * Kc b * Real.log (4 * lam b p) * f := by ring
  have h3 : 16 * Kc b * Real.log (4 * lam b p) * f ≤ 16 * Kc b * (8 * b) * f := by gcongr
  have hGf : Gfun b p n ≤ 4 * f := hG.trans (hpow.trans hf1)
  unfold Gfun at hGf
  nlinarith

/-! ## Theorem 1 -/

/-- `(· ^ ·)` on `ℕ` is primitive recursive. -/
lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_Kc : Primrec Kc := by
  have : Primrec (fun b : ℕ => 256 * (b + 2) ^ 2) :=
    Primrec.nat_mul.comp (Primrec.const 256)
      (primrec_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2))
  exact this.of_eq fun b => rfl

/-- The constant of Theorem 1: `C(b) = 32 b 3^{(32K)^2} + 128 K b + 8` with `K = 256 (b+2)^2`. -/
def Cth (b : ℕ) : ℕ := 32 * b * 3 ^ ((32 * Kc b) ^ 2) + 128 * Kc b * b + 8

lemma primrec_Cth : Primrec Cth := by
  have hm0 : Primrec (fun b : ℕ => 3 ^ ((32 * Kc b) ^ 2)) :=
    primrec_pow.comp (Primrec.const 3)
      (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.const 32) primrec_Kc) (Primrec.const 2))
  have h1 : Primrec (fun b : ℕ => 32 * b * 3 ^ ((32 * Kc b) ^ 2)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 32) Primrec.id) hm0
  have h2 : Primrec (fun b : ℕ => 128 * Kc b * b) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) primrec_Kc) Primrec.id
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) (Primrec.const 8)).of_eq fun b => rfl

theorem theorem_1_core (h4 : L4) (h10 : L10) (h11 : L11) (hEF : EvertseFerrettiHyp) :
    ∃ C : ℕ → ℕ, Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ p N : ℕ, p.Prime → p ∣ b → 0 < N → ¬ b ∣ N →
        Real.log (2 + padicValNat p N) ≤
          (C b : ℝ) * ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
            Real.log (nzDigits b N + 2)) := by
  refine ⟨Cth, primrec_Cth.to_comp, fun b hb => ⟨by unfold Cth; omega, ?_⟩⟩
  intro p N hp hpb hN hbN
  have hyp : Hyp b p N := ⟨hb, hp, hpb, hN, hbN⟩
  have hm1 := nzDigits_pos hb hN hbN
  have hm1' : (1 : ℝ) ≤ nzDigits b N := by exact_mod_cast hm1
  have hf8 := f_ge_eighth hm1'
  have he := elem_bound h4 hyp
  set f := (nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
    Real.log (nzDigits b N + 2) with hf
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hC : (Cth b : ℝ) = 32 * b * (3 : ℝ) ^ ((32 * Kc b) ^ 2) + 128 * Kc b * b + 8 := by
    unfold Cth; push_cast; ring
  have hm0pos : (1 : ℝ) ≤ (3 : ℝ) ^ ((32 * Kc b) ^ 2) := one_le_pow₀ (by norm_num)
  have hKb : 0 ≤ 128 * (Kc b : ℝ) * b := by positivity
  have hbm0 : 0 ≤ 32 * (b : ℝ) * (3 : ℝ) ^ ((32 * Kc b) ^ 2) := by positivity
  rcases Nat.eq_zero_or_pos (padicValNat p N) with hV | hV
  · rw [hV]
    have h1 : Real.log (2 + ((0 : ℕ) : ℝ)) ≤ 1 := by
      simp only [Nat.cast_zero, add_zero]
      have h2 := Real.log_two_lt_d9; norm_num at h2; linarith
    have h2 : (8 : ℝ) * f ≤ Cth b * f := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [hC]; linarith
    linarith
  by_cases hm : (3 : ℝ) ^ ((32 * Kc b) ^ 2) ≤ nzDigits b N
  · have h1 := large_bound h4 h10 h11 hEF hyp hm hV
    have h2 : (4 + 128 * Kc b * b : ℝ) * f ≤ Cth b * f := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [hC]; linarith
    linarith
  · push Not at hm
    have h3 : 4 * (b : ℝ) * nzDigits b N ≤ Cth b * f := by
      rw [hC]
      have h1 : 4 * (b : ℝ) * nzDigits b N ≤ 4 * b * (3 : ℝ) ^ ((32 * Kc b) ^ 2) := by
        gcongr
      have h2 : 4 * (b : ℝ) * (3 : ℝ) ^ ((32 * Kc b) ^ 2) ≤
          32 * b * (3 : ℝ) ^ ((32 * Kc b) ^ 2) * f := by
        nlinarith
      nlinarith
    linarith

/-- **Theorem 1**, with Lemma 4 (`h4`), Lemma 10 (`h10`) and Lemma 11 (`h11`) taken as hypotheses
(their statements copied from `Main.lean`). The type after the hypotheses is that of
`SparseValuations.theorem_1`. -/
theorem theorem_1_aux
    (h4 : ∀ {b p N : ℕ}, Hyp b p N →
      (∀ j, 1 ≤ j → j < tIndex b p N →
        padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
        (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
        lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
      (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b)
    (h10 : EvertseFerrettiHyp → ∀ (b p n : ℕ), 2 ≤ b → p.Prime → p ∣ b → 2 ≤ n →
      ∃ (k : ℕ) (β : Fin k → ℝ), (k : ℝ) ≤ Mconst b p n ∧
        ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
          (kappa b N j : ℝ) < K1 b p n ∨
            Real.log (kappa b N j) ∈ ⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n)))
    (h11 : ∀ (J n : ℕ) (θ η c₀ ℓ M : ℝ), 1 ≤ J → 2 ≤ n → 0 ≤ θ → 0 ≤ η →
      0 ≤ c₀ → 0 ≤ ℓ → 0 ≤ M → ∀ (u : ℕ → ℝ), u 1 = 0 →
      (∀ j, 1 ≤ j → j < J → u j ≤ u (j + 1)) →
      (∀ j, 1 ≤ j → j < J → u (j + 1) - u j ≤ θ) →
      ∀ (W : Set ℝ) (k : ℕ) (I : Fin k → Set ℝ) (a len : Fin k → ℝ), (k : ℝ) ≤ M →
      W = ⋃ i, I i → (∀ i, (I i).OrdConnected) → (∀ i, I i ⊆ Set.Icc (a i) (a i + len i)) →
      (∀ i, 0 ≤ len i) → ∑ i, len i ≤ ℓ →
      (∀ j, 1 ≤ j → j ≤ J → c₀ < u j → u j ∉ W → n ≤ j ∧ u j - u (j - n + 1) ≤ η) →
      u J ≤ c₀ + ℓ + M * θ + (J - 1 : ℝ) * η / (n - 1 : ℝ))
    (hEF : EvertseFerrettiHyp) :
    ∃ C : ℕ → ℕ, Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ p N : ℕ, p.Prime → p ∣ b → 0 < N → ¬ b ∣ N →
        Real.log (2 + padicValNat p N) ≤
          (C b : ℝ) * ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
            Real.log (nzDigits b N + 2)) :=
  theorem_1_core h4 h10 h11 hEF

/-! ## Lemma 13 -/

/-- The statement of `SparseValuations.theorem_1`. -/
def T1 : Prop := EvertseFerrettiHyp →
    ∃ C : ℕ → ℕ, Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ p N : ℕ, p.Prime → p ∣ b → 0 < N → ¬ b ∣ N →
        Real.log (2 + padicValNat p N) ≤
          (C b : ℝ) * ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
            Real.log (nzDigits b N + 2))

lemma exp_three_lt : Real.exp 3 < 27 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < 27 := by norm_num

/-- For `L ≥ 27`: `log L ≥ 3` and `log log L ≥ 1`. -/
lemma log_facts {L : ℝ} (hL : 27 ≤ L) : 3 ≤ Real.log L ∧ 1 ≤ Real.log (Real.log L) := by
  have h3 : 3 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_three_lt]
  refine ⟨h3, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; norm_num at this; linarith

/-- The core inequality of Lemma 13 for one `b`: from `L ≤ C f(m)` with `L ≥ C² + 27` get
`m ≥ L log L / (4 C log log L)`. -/
lemma inverse_core {C m L : ℝ} (hC : 1 ≤ C) (hm : 0 ≤ m) (hL : C ^ 2 + 27 ≤ L)
    (h : L ≤ C * (m * Real.log (Real.log (m + 3)) / Real.log (m + 2))) :
    1 / (4 * C) * (L * Real.log L / Real.log (Real.log L)) ≤ m := by
  have hL27 : 27 ≤ L := by nlinarith
  obtain ⟨hl3, hll1⟩ := log_facts hL27
  have hLpos : 0 < L := by linarith
  have hlogL : Real.log L ≤ L := log_le_self' hLpos
  have hX0 : 0 ≤ L * Real.log L / Real.log (Real.log L) := by positivity
  have hX : L * Real.log L / Real.log (Real.log L) ≤ L * L := by
    rw [div_le_iff₀ (by linarith)]
    have : L * Real.log L ≤ L * L := by gcongr
    nlinarith
  rcases le_or_gt (L ^ 2) m with hmL | hmL
  · have h1 : 1 / (4 * C) * (L * Real.log L / Real.log (Real.log L)) ≤
        L * Real.log L / Real.log (Real.log L) := by
      have : 1 / (4 * C) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    nlinarith
  · -- `f(m) ≤ m`
    have hm2 : 0 < Real.log (m + 2) := Real.log_pos (by linarith)
    have hm3 : 0 < Real.log (m + 3) := Real.log_pos (by linarith)
    have hll : Real.log (Real.log (m + 3)) ≤ Real.log (m + 2) := by
      have h1 := Real.log_le_sub_one_of_pos hm3
      have h2 : Real.log (m + 3) ≤ Real.log (2 * (m + 2)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h2
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have hfm : m * Real.log (Real.log (m + 3)) / Real.log (m + 2) ≤ m := by
      rw [div_le_iff₀ hm2]; exact mul_le_mul_of_nonneg_left hll hm
    have hLm : L ≤ C * m := h.trans (by gcongr)
    have hmpos : 0 < m := by
      by_contra hh; push Not at hh
      have : C * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hh
      linarith
    -- `m^2 ≥ L`, so `log m ≥ log L / 2`
    have hm2L : L ≤ m ^ 2 := by
      have h1 : L ^ 2 ≤ (C * m) ^ 2 := pow_le_pow_left₀ hLpos.le hLm 2
      have h2 : C ^ 2 * L ≤ L ^ 2 := by nlinarith
      have : C ^ 2 * L ≤ C ^ 2 * m ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hm1 : 1 ≤ m := by nlinarith
    have hlogm : Real.log L / 2 ≤ Real.log (m + 2) := by
      have : Real.log L ≤ Real.log (m ^ 2) := Real.log_le_log hLpos hm2L
      rw [Real.log_pow] at this
      have : Real.log m ≤ Real.log (m + 2) := Real.log_le_log hmpos (by linarith)
      push_cast at *; linarith
    -- `log log (m+3) ≤ 2 log log L`
    have hm3L : m + 3 ≤ L ^ 3 := by nlinarith
    have hlog3 : Real.log (m + 3) ≤ 3 * Real.log L := by
      have := Real.log_le_log (by linarith) hm3L
      rw [Real.log_pow] at this; push_cast at this; exact this
    have hll2 : Real.log (Real.log (m + 3)) ≤ 2 * Real.log (Real.log L) := by
      have h1 : Real.log (Real.log (m + 3)) ≤ Real.log (3 * Real.log L) := Real.log_le_log hm3 hlog3
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h3 : Real.log 3 ≤ Real.log (Real.log L) := Real.log_le_log (by norm_num) hl3
      linarith
    have hll0 : 0 ≤ Real.log (Real.log (m + 3)) := Real.log_nonneg (by
      have : Real.log 4 ≤ Real.log (m + 3) := Real.log_le_log (by norm_num) (by linarith)
      have : 1 ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9; norm_num at this; linarith
      linarith)
    have hf : m * Real.log (Real.log (m + 3)) / Real.log (m + 2) ≤
        4 * m * Real.log (Real.log L) / Real.log L := by
      rw [div_le_div_iff₀ hm2 (by linarith)]
      have h1 : m * Real.log (Real.log (m + 3)) * Real.log L ≤
          m * (2 * Real.log (Real.log L)) * Real.log L := by gcongr
      have h2 : m * (2 * Real.log (Real.log L)) * Real.log L ≤
          m * (2 * Real.log (Real.log L)) * (2 * Real.log (m + 2)) := by
        apply mul_le_mul_of_nonneg_left (by linarith); positivity
      nlinarith
    have hL4 : L ≤ C * (4 * m * Real.log (Real.log L) / Real.log L) := h.trans (by gcongr)
    rw [mul_div_assoc', le_div_iff₀ (by linarith)] at hL4
    have key : L * Real.log L ≤ 4 * C * m * Real.log (Real.log L) := by linarith
    have hpos : 0 < 4 * C * Real.log (Real.log L) := by positivity
    calc 1 / (4 * C) * (L * Real.log L / Real.log (Real.log L))
        = (L * Real.log L) / (4 * C * Real.log (Real.log L)) := by field_simp
      _ ≤ m := by rw [div_le_iff₀ hpos]; linarith

lemma computable_add_const {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) : Computable fun b => f b + c :=
  Primrec.nat_add.to_comp.comp hf (Computable.const c)

lemma computable_mul_const {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) : Computable fun b => c * f b :=
  Primrec.nat_mul.to_comp.comp (Computable.const c) hf

lemma lemma_13_core (h1 : T1) (hEF : EvertseFerrettiHyp) :
    ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
        (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
          (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N := by
  obtain ⟨C, hCc, hC⟩ := h1 hEF
  refine ⟨fun b => C b ^ 2 + 27, fun b => 4 * C b,
    computable_add_const (primrec_pow.to_comp.comp hCc (Computable.const 2)) 27,
    computable_mul_const hCc 4, fun b hb => ⟨by have := (hC b hb).1; show 0 < 4 * C b; omega, ?_⟩⟩
  intro N p L hN hbN hp hpb hL hLV
  have hCb := (hC b hb).1
  have hT := (hC b hb).2 p N hp hpb (by omega) hbN
  have hC1 : (1 : ℝ) ≤ C b := by exact_mod_cast hCb
  have := inverse_core (m := (nzDigits b N : ℝ)) hC1 (Nat.cast_nonneg _)
    (by push_cast at hL; exact hL) (hLV.trans hT)
  push_cast
  exact this

/-- **Lemma 13**, with Theorem 1 (`h1`, its statement copied from `Main.lean`) taken as a
hypothesis. The type after the hypotheses is that of `SparseValuations.lemma_13`. -/
theorem lemma_13_aux
    (h1 : EvertseFerrettiHyp →
      ∃ C : ℕ → ℕ, Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
        ∀ p N : ℕ, p.Prime → p ∣ b → 0 < N → ¬ b ∣ N →
          Real.log (2 + padicValNat p N) ≤
            (C b : ℝ) * ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
              Real.log (nzDigits b N + 2)))
    (hEF : EvertseFerrettiHyp) :
    ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
        (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
          (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N :=
  lemma_13_core h1 hEF

/-! ## Removing trailing zeros, and applying Lemma 13 -/

/-- The statement of `SparseValuations.lemma_13`. -/
def T13 : Prop := EvertseFerrettiHyp →
    ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
        (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
          (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N

lemma strip_facts {b A : ℕ} (hb : 2 ≤ b) (hA : 0 < A) :
    A = b ^ multiplicity b A * stripB b A ∧ 0 < stripB b A ∧ ¬ b ∣ stripB b A ∧
      nzDigits b A = nzDigits b (stripB b A) := by
  have hd := pow_multiplicity_dvd b A
  have he : A = b ^ multiplicity b A * stripB b A := (Nat.mul_div_cancel' hd).symm
  have hpos : 0 < stripB b A := by
    rcases Nat.eq_zero_or_pos (stripB b A) with h | h
    · rw [h, mul_zero] at he; omega
    · exact h
  refine ⟨he, hpos, ?_, ?_⟩
  · intro hbN
    have hfin : FiniteMultiplicity b A := Nat.finiteMultiplicity_iff.2 ⟨by omega, hA⟩
    apply hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    conv_rhs => rw [he]
    rw [pow_succ]
    exact mul_dvd_mul_left _ hbN
  · conv_lhs => rw [he]
    unfold nzDigits
    rw [Nat.digits_base_pow_mul (by omega) hpos, List.countP_append]
    simp

lemma val_strip {b A q : ℕ} (hb : 2 ≤ b) (hA : 0 < A) (hq : q.Prime) :
    padicValNat q A = multiplicity b A * padicValNat q b + padicValNat q (stripB b A) := by
  have := Fact.mk hq
  obtain ⟨he, hpos, -, -⟩ := strip_facts hb hA
  conv_lhs => rw [he]
  rw [padicValNat.mul (pow_ne_zero _ (by omega)) hpos.ne', padicValNat.pow _ _]

lemma le_log_of_three_pow {n k : ℕ} (h : 3 ^ k ≤ n) : (k : ℝ) ≤ Real.log n := by
  have h1 : Real.log ((3 : ℝ) ^ k) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow] at h1
  have := one_lt_log_three
  have : (k : ℝ) ≤ k * Real.log 3 := le_mul_of_one_le_right (by positivity) this.le
  linarith

lemma use13 {L₀ C : ℕ → ℕ} {b : ℕ} (hC : 0 < C b)
    (h : ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
      (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
        (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N)
    {N p : ℕ} (hN : 1 ≤ N) (hbN : ¬ b ∣ N) (hp : p.Prime) (hpb : p ∣ b) {x : ℝ}
    (hx : 2 * ((L₀ b : ℝ) + 27) ≤ x) (hxV : x / 2 ≤ Real.log (2 + padicValNat p N)) :
    (1 / ((4 * C b : ℕ) : ℝ)) * (x * Real.log x / Real.log (Real.log x)) ≤ nzDigits b N := by
  have hL0 : (0 : ℝ) ≤ L₀ b := Nat.cast_nonneg _
  have hmain := h N p (x / 2) hN hbN hp hpb (by linarith) hxV
  set L := x / 2 with hLdef
  have hxL : x = 2 * L := by rw [hLdef]; ring
  obtain ⟨hl3, hll1⟩ := log_facts (L := L) (by linarith)
  have hLpos : 0 < L := by linarith
  have hlogx : Real.log x ≤ 2 * Real.log L := by
    rw [hxL, Real.log_mul (by norm_num) hLpos.ne']
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlogxL : Real.log L ≤ Real.log x := Real.log_le_log hLpos (by linarith)
  have hllx : Real.log (Real.log L) ≤ Real.log (Real.log x) := Real.log_le_log (by linarith) hlogxL
  have hA : x * Real.log x / Real.log (Real.log x) ≤ 4 * (L * Real.log L / Real.log (Real.log L)) := by
    rw [mul_div_assoc']
    apply div_le_div₀ (by positivity) _ (by linarith) hllx
    calc x * Real.log x ≤ x * (2 * Real.log L) := mul_le_mul_of_nonneg_left hlogx (by linarith)
      _ = 4 * (L * Real.log L) := by rw [hxL]; ring
  have hC' : (0 : ℝ) < C b := by exact_mod_cast hC
  push_cast
  calc 1 / (4 * (C b : ℝ)) * (x * Real.log x / Real.log (Real.log x))
      ≤ 1 / (4 * (C b : ℝ)) * (4 * (L * Real.log L / Real.log (Real.log L))) := by gcongr
    _ = 1 / (C b : ℝ) * (L * Real.log L / Real.log (Real.log L)) := by field_simp
    _ ≤ nzDigits b N := hmain

lemma computable_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun b => f b + g b :=
  Primrec.nat_add.to_comp.comp hf hg

lemma computable_three_pow {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => 3 ^ f b :=
  primrec_pow.to_comp.comp (Computable.const 3) hf

lemma computable_pow_const (k : ℕ) : Computable fun b : ℕ => b ^ k :=
  primrec_pow.to_comp.comp Computable.id (Computable.const k)

/-! ## Corollary 2 -/

lemma cor2_core (h13 : T13) (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ a : ℕ, 2 ≤ a →
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
          (padicValNat q₁ a : ℚ) / padicValNat q₁ b ≠ (padicValNat q₂ a : ℚ) / padicValNat q₂ b) →
        ∀ n : ℕ, n₀ b ≤ n →
          (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
            ≤ nzDigits b (a ^ n) := by
  obtain ⟨L₀, C, hL₀c, hCc, hLC⟩ := h13 hEF
  refine ⟨fun b => 4 * C b, fun b => 3 ^ (2 * (L₀ b + 27)) + b ^ 2,
    computable_mul_const hCc 4,
    computable_add (computable_three_pow (computable_mul_const (computable_add_const hL₀c 27) 2))
      (computable_pow_const 2), fun b hb => ⟨by have := (hLC b hb).1; show 0 < 4 * C b; omega, ?_⟩⟩
  intro a ha ⟨q₁, q₂, hq₁, hq₂, hq₁b, hq₂b, hne⟩ n hn
  simp only at hn ⊢
  have hb0 : b ≠ 0 := by omega
  -- extreme primes
  set r : ℕ → ℚ := fun q => (padicValNat q a : ℚ) / padicValNat q b with hr
  have hne' : b.primeFactors.Nonempty := ⟨q₁, Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image _ r hne'
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image _ r hne'
  have hm1 := Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩
  have hm2 := Nat.mem_primeFactors.2 ⟨hq₂, hq₂b, hb0⟩
  have hrlt : r q < r p := by
    by_contra hh; push Not at hh
    have a1 := hpmax _ hm1; have a2 := hpmax _ hm2
    have b1 := hqmin _ hm1; have b2 := hqmin _ hm2
    exact hne (by simp only [hr] at a1 a2 b1 b2 hh ⊢; linarith)
  obtain ⟨hp, hpb, -⟩ := Nat.mem_primeFactors.1 hpS
  obtain ⟨hq, hqb, -⟩ := Nat.mem_primeFactors.1 hqS
  obtain ⟨hep, -, -⟩ := pe_bounds hb hp hpb
  obtain ⟨heq, hq2, hqle⟩ := pe_bounds hb hq hqb
  set ep := padicValNat p b
  set eq := padicValNat q b
  have hcross : padicValNat q a * ep + 1 ≤ padicValNat p a * eq := by
    have h' : (padicValNat q a : ℚ) / eq < (padicValNat p a : ℚ) / ep := hrlt
    rw [div_lt_div_iff₀ (by exact_mod_cast heq) (by exact_mod_cast hep)] at h'
    have : padicValNat q a * ep < padicValNat p a * eq := by exact_mod_cast h'
    omega
  -- the residual part
  have hA : 0 < a ^ n := by positivity
  obtain ⟨-, hNpos, hbN, hdig⟩ := strip_facts hb hA
  set N := stripB b (a ^ n)
  set R := multiplicity b (a ^ n)
  have h1 := val_strip (q := p) hb hA hp
  have h2 := val_strip (q := q) hb hA hq
  have := Fact.mk hp; have := Fact.mk hq
  rw [padicValNat.pow _ _] at h1 h2
  set V := padicValNat p N
  have hVe : n ≤ V * eq := by
    have k1 : n * padicValNat p a * eq = R * ep * eq + V * eq := by rw [h1]; ring
    have k2 : R * eq * ep ≤ n * padicValNat q a * ep := Nat.mul_le_mul_right _ (by rw [h2]; exact Nat.le_add_right _ _)
    have k3 : n * (padicValNat q a * ep + 1) ≤ n * (padicValNat p a * eq) :=
      Nat.mul_le_mul_left _ hcross
    nlinarith
  have heqb : eq ≤ b := by
    have : eq < 2 ^ eq := Nat.lt_two_pow_self
    have : 2 ^ eq ≤ q ^ eq := Nat.pow_le_pow_left hq.two_le _
    omega
  have hVb : n ≤ V * b := hVe.trans (Nat.mul_le_mul_left _ heqb)
  have hnb : b ^ 2 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hn3 : 3 ^ (2 * (L₀ b + 27)) ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hV2 : n ≤ V ^ 2 := by
    have : b ≤ V := by
      by_contra hh; push Not at hh
      have : V * b < b * b := Nat.mul_lt_mul_of_pos_right hh (by omega)
      nlinarith
    nlinarith
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn3
  have hx := le_log_of_three_pow hn3
  rw [hdig]
  apply use13 (hLC b hb).1 (hLC b hb).2 hNpos hbN hp hpb
  · push_cast at hx; linarith
  · have hV2' : (n : ℝ) ≤ (2 + (V : ℝ)) ^ 2 := by
      have : (n : ℝ) ≤ (V : ℝ) ^ 2 := by exact_mod_cast hV2
      nlinarith [(Nat.cast_nonneg V : (0 : ℝ) ≤ V)]
    have := Real.log_le_log (by exact_mod_cast hnpos) hV2'
    rw [Real.log_pow] at this; push_cast at this; linarith

/-- **Corollary 2**, with Lemma 13 (`h13`, its statement copied from `Main.lean`) taken as a
hypothesis. The type after the hypotheses is that of `SparseValuations.corollary_2`. -/
theorem corollary_2_aux
    (h13 : EvertseFerrettiHyp →
      ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
        ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
          (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
            (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N)
    (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ a : ℕ, 2 ≤ a →
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
          (padicValNat q₁ a : ℚ) / padicValNat q₁ b ≠ (padicValNat q₂ a : ℚ) / padicValNat q₂ b) →
        ∀ n : ℕ, n₀ b ≤ n →
          (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
            ≤ nzDigits b (a ^ n) :=
  cor2_core h13 hEF

/-! ## Corollary 3 -/

lemma bernoulli_lt {q e b : ℕ} (hq : 2 ≤ q) (hle : q ^ e ≤ b) : e * (q - 1) < b := by
  have hB := one_add_mul_le_pow (show (-2 : ℤ) ≤ (q : ℤ) - 1 by omega) e
  rw [add_sub_cancel] at hB
  have h1 : ((q : ℤ)) ^ e ≤ b := by exact_mod_cast hle
  have : ((e * (q - 1) : ℕ) : ℤ) < b := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; linarith
  exact_mod_cast this

set_option maxHeartbeats 2000000 in
/-- Lower bound for `ν_p(N)` in Corollary 3, in the form `n ≤ b²V + b²(k+1)`, `k = ⌊log₂ n⌋`. -/
lemma cor3_val {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hex : ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
      padicValNat q₁ b * (q₁ - 1) ≠ padicValNat q₂ b * (q₂ - 1)) :
    ∃ p, p.Prime ∧ p ∣ b ∧
      n ≤ b * b * padicValNat p (stripB b n.factorial) + b * b * (Nat.log 2 n + 1) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁b, hq₂b, hne⟩ := hex
  have hb0 : b ≠ 0 := by omega
  set g : ℕ → ℕ := fun q => padicValNat q b * (q - 1) with hg
  have hne' : b.primeFactors.Nonempty := ⟨q₁, Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩⟩
  obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image _ g hne'
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image _ g hne'
  have hm1 := Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩
  have hm2 := Nat.mem_primeFactors.2 ⟨hq₂, hq₂b, hb0⟩
  have hglt : g p < g q := by
    by_contra hh; push Not at hh
    have a1 := hqmax _ hm1; have a2 := hqmax _ hm2
    have b1 := hpmin _ hm1; have b2 := hpmin _ hm2
    exact hne (by simp only [hg] at a1 a2 b1 b2 hh ⊢; omega)
  obtain ⟨hp, hpb, -⟩ := Nat.mem_primeFactors.1 hpS
  obtain ⟨hq, hqb, -⟩ := Nat.mem_primeFactors.1 hqS
  refine ⟨p, hp, hpb, ?_⟩
  obtain ⟨-, -, -⟩ := pe_bounds hb hp hpb
  obtain ⟨-, -, hqle⟩ := pe_bounds hb hq hqb
  have hA : 0 < n.factorial := Nat.factorial_pos n
  have h1 := val_strip (q := p) hb hA hp
  have h2 := val_strip (q := q) hb hA hq
  have := Fact.mk hp
  have hq' := Fact.mk hq
  have hLp := sub_one_mul_padicValNat_factorial (p := p) n
  have hLq := sub_one_mul_padicValNat_factorial (p := q) n
  have hsp := Nat.digit_sum_le p n
  have hsq := Nat.digit_sum_le q n
  -- digit sum bound
  have hs : (p.digits n).sum ≤ (p - 1) * (Nat.log p n + 1) := by
    have := List.sum_le_length_nsmul (p.digits n) (p - 1)
      (fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hx))
    rw [Nat.length_digits p n hp.one_lt (by omega), smul_eq_mul] at this
    linarith
  have hlog : Nat.log p n ≤ Nat.log 2 n := Nat.log_anti_left (by norm_num) hp.two_le
  have hG : g q < b := bernoulli_lt hq.two_le hqle
  have hp1 : p - 1 < b := by have := Nat.le_of_dvd (by omega) hpb; omega
  set ep := padicValNat p b
  set eq := padicValNat q b
  set R := multiplicity b n.factorial
  set V := padicValNat p (stripB b n.factorial)
  set W := padicValNat q (stripB b n.factorial)
  set sp := (p.digits n).sum
  set P1 := p - 1 with hP1
  set Q1 := q - 1 with hQ1
  set k := Nat.log 2 n
  have hgq : g q = eq * Q1 := rfl
  have hgp : g p = ep * P1 := rfl
  have e1 : P1 * (R * ep + V) + sp = n := by rw [← h1, hLp]; omega
  have e2 : Q1 * (R * eq + W) ≤ n := by rw [← h2, hLq]; omega
  have k2 : R * eq * Q1 ≤ n := by nlinarith
  have k3 : P1 * ep * (R * eq * Q1) ≤ P1 * ep * n := Nat.mul_le_mul_left _ k2
  have k4 : (ep * P1 + 1) * n ≤ (eq * Q1) * n := Nat.mul_le_mul_right _ (by omega)
  have k1 : (eq * Q1) * (P1 * (R * ep + V) + sp) = (eq * Q1) * n := by rw [e1]
  have key : n ≤ (eq * Q1) * P1 * V + (eq * Q1) * sp := by nlinarith
  have b1 : (eq * Q1) * P1 * V ≤ b * b * V :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have b2 : (eq * Q1) * sp ≤ b * (b * (k + 1)) :=
    Nat.mul_le_mul (by omega) (hs.trans (Nat.mul_le_mul (by omega) (by omega)))
  nlinarith

lemma cor3_core (h13 : T13) (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b →
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
        padicValNat q₁ b * (q₁ - 1) ≠ padicValNat q₂ b * (q₂ - 1)) →
      0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
        (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
          ≤ nzDigits b n.factorial := by
  obtain ⟨L₀, C, hL₀c, hCc, hLC⟩ := h13 hEF
  refine ⟨fun b => 4 * C b, fun b => 3 ^ (2 * (L₀ b + 27)) + 100 * b ^ 4,
    computable_mul_const hCc 4,
    computable_add (computable_three_pow (computable_mul_const (computable_add_const hL₀c 27) 2))
      (computable_mul_const (computable_pow_const 4) 100),
    fun b hb hex => ⟨by have := (hLC b hb).1; show 0 < 4 * C b; omega, ?_⟩⟩
  intro n hn
  simp only at hn ⊢
  have hn4 : 100 * b ^ 4 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hn3 : 3 ^ (2 * (L₀ b + 27)) ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn3
  obtain ⟨p, hp, hpb, hkey⟩ := cor3_val hb hnpos hex
  have hA : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨-, hNpos, hbN, hdig⟩ := strip_facts hb hA
  set V := padicValNat p (stripB b n.factorial)
  set k := Nat.log 2 n
  -- real estimates
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hkey' : (n : ℝ) ≤ b * b * V + b * b * (k + 1) := by exact_mod_cast hkey
  have hk : (k : ℝ) ≤ 2 * Real.log n := by
    have h2k : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have := Real.log_le_log (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ n by exact_mod_cast h2k)
    push_cast at this; rw [Real.log_pow] at this
    have h12 := log_two_gt_half
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hsq := log_le_two_sqrt (L := (n : ℝ)) (by linarith)
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn'
  have hs10 : 10 * (b : ℝ) ^ 2 ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have : ((100 * b ^ 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn4
    push_cast at this; nlinarith
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hk1 : (k : ℝ) + 1 ≤ 5 * Real.sqrt n := by linarith
  have hb2 : (0 : ℝ) < b * b := by positivity
  have hhalf : (b : ℝ) * b * (k + 1) ≤ n / 2 := by
    have : (b : ℝ) * b * (k + 1) ≤ b * b * (5 * Real.sqrt n) := by gcongr
    nlinarith
  have hV : (n : ℝ) / 2 ≤ b * b * V := by linarith
  have hV2 : (n : ℝ) ≤ (V : ℝ) ^ 2 := by
    have h1 : ((n : ℝ) / 2) ^ 2 ≤ (b * b * V) ^ 2 := pow_le_pow_left₀ (by positivity) hV 2
    have h4 : 100 * (b : ℝ) ^ 4 ≤ n := by
      have : ((100 * b ^ 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn4
      push_cast at this; exact this
    have h5 : (b : ℝ) ^ 4 * n ≤ (b : ℝ) ^ 4 * (V : ℝ) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hx := le_log_of_three_pow hn3
  rw [hdig]
  apply use13 (hLC b hb).1 (hLC b hb).2 hNpos hbN hp hpb
  · push_cast at hx; linarith
  · have hV2' : (n : ℝ) ≤ (2 + (V : ℝ)) ^ 2 := by
      nlinarith [(Nat.cast_nonneg V : (0 : ℝ) ≤ V)]
    have := Real.log_le_log (by exact_mod_cast hnpos) hV2'
    rw [Real.log_pow] at this; push_cast at this; linarith

/-- **Corollary 3**, with Lemma 13 (`h13`, its statement copied from `Main.lean`) taken as a
hypothesis. The type after the hypotheses is that of `SparseValuations.corollary_3`. -/
theorem corollary_3_aux
    (h13 : EvertseFerrettiHyp →
      ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
        ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
          (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
            (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N)
    (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b →
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
        padicValNat q₁ b * (q₁ - 1) ≠ padicValNat q₂ b * (q₂ - 1)) →
      0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
        (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
          ≤ nzDigits b n.factorial :=
  cor3_core h13 hEF

/-! ## Remark 14, second claim -/

lemma lcmUpTo_ne_zero (n : ℕ) : lcmUpTo n ≠ 0 := by
  unfold lcmUpTo
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, hx, h⟩
  simp only [Finset.mem_Icc, id] at hx h
  omega

lemma val_lcm_le {q : ℕ} (hq : q.Prime) : ∀ n, padicValNat q (lcmUpTo n) ≤ Nat.log q n := by
  intro n
  induction n with
  | zero => simp [lcmUpTo]
  | succ n ih =>
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hL : lcmUpTo (n + 1) = Nat.lcm (n + 1) (lcmUpTo n) := by
      unfold lcmUpTo; rw [hI, Finset.lcm_insert, lcm_eq_nat_lcm]; rfl
    rw [hL, ← Nat.factorization_def _ hq,
      Nat.factorization_lcm (by omega) (lcmUpTo_ne_zero n), Finsupp.sup_apply,
      Nat.factorization_def _ hq, Nat.factorization_def _ hq]
    apply max_le
    · have := Fact.mk hq
      exact Nat.le_log_of_pow_le hq.one_lt (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
    · exact ih.trans (Nat.log_mono_right (by omega))

lemma log_le_val_lcm {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.log p n ≤ padicValNat p (lcmUpTo n) := by
  have := Fact.mk hp
  apply (padicValNat_dvd_iff_le (lcmUpTo_ne_zero n)).mp
  apply Finset.dvd_lcm (f := id) (s := Finset.Icc 1 n)
  simp only [Finset.mem_Icc]
  exact ⟨Nat.one_le_pow _ _ hp.pos, Nat.pow_log_le_self p (by omega)⟩

lemma le_log_of_three_pow' {k : ℕ} {y : ℝ} (h : (3 : ℝ) ^ k ≤ y) : (k : ℝ) ≤ Real.log y := by
  have h1 : Real.log ((3 : ℝ) ^ k) ≤ Real.log y := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  have := one_lt_log_three
  have : (k : ℝ) ≤ k * Real.log 3 := le_mul_of_one_le_right (by positivity) this.le
  linarith

/-- Two distinct primes divide a base `b ≥ 2` that is not a prime power. -/
lemma two_primes {b : ℕ} (hb : 2 ≤ b) (hnp : ¬ IsPrimePow b) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧ q₁ ≠ q₂ := by
  obtain ⟨q₁, hq₁, hd₁⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  by_contra h
  push Not at h
  exact hnp (isPrimePow_iff_unique_prime_dvd.2
    ⟨q₁, ⟨hq₁, hd₁⟩, fun y hy => by
      by_contra hne; exact hne (h q₁ y hq₁ hy.1 hd₁ hy.2).symm⟩)

/-- The residual valuation of `Λ_n`: `log n ≤ (b+1) b² (ν_p(N) + 1)` for a suitable `p ∣ b`. -/
lemma rem14_val {b n : ℕ} (hb : 2 ≤ b) (hnp : ¬ IsPrimePow b) (hn : 1 ≤ n) :
    ∃ p, p.Prime ∧ p ∣ b ∧
      Real.log n ≤ ((b : ℝ) + 1) * b ^ 2 * (padicValNat p (stripB b (lcmUpTo n)) + 1) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁b, hq₂b, hne⟩ := two_primes hb hnp
  have hb0 : b ≠ 0 := by omega
  set g : ℕ → ℕ := fun q => q ^ padicValNat q b with hg
  have hne' : b.primeFactors.Nonempty := ⟨q₁, Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩⟩
  obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image _ g hne'
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image _ g hne'
  have hm1 := Nat.mem_primeFactors.2 ⟨hq₁, hq₁b, hb0⟩
  have hm2 := Nat.mem_primeFactors.2 ⟨hq₂, hq₂b, hb0⟩
  have hglt : g p < g q := by
    by_contra hh; push Not at hh
    have heq : g q₁ = g q₂ := by
      have := hqmax _ hm1; have := hqmax _ hm2; have := hpmin _ hm1; have := hpmin _ hm2; omega
    simp only [hg] at heq
    obtain ⟨he1, -, -⟩ := pe_bounds hb hq₁ hq₁b
    have : q₁ ∣ q₂ ^ padicValNat q₂ b := by
      rw [← heq]; exact dvd_pow_self _ (by omega)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).1 (hq₁.dvd_of_dvd_pow this))
  obtain ⟨hp, hpb, -⟩ := Nat.mem_primeFactors.1 hpS
  obtain ⟨hq, hqb, -⟩ := Nat.mem_primeFactors.1 hqS
  refine ⟨p, hp, hpb, ?_⟩
  obtain ⟨-, hA2, hAb⟩ := pe_bounds hb hp hpb
  obtain ⟨-, -, hBb⟩ := pe_bounds hb hq hqb
  have hΛ : 0 < lcmUpTo n := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)
  have h1 := val_strip (q := p) hb hΛ hp
  have h2 := val_strip (q := q) hb hΛ hq
  have hlo := log_le_val_lcm hp hn
  have hhi := val_lcm_le hq n
  set ep := padicValNat p b
  set eq := padicValNat q b
  set R := multiplicity b (lcmUpTo n)
  set V := padicValNat p (stripB b (lcmUpTo n))
  set kp := Nat.log p n
  set kq := Nat.log q n
  have hReq : R * eq ≤ kq := by omega
  have hkp : kp ≤ R * ep + V := by omega
  -- real estimates
  set A : ℕ := p ^ ep with hA
  set B : ℕ := q ^ eq with hB'
  have hAB : A + 1 ≤ B := hglt
  have hy0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hA2' : (2 : ℝ) ≤ A := by exact_mod_cast hA2
  have hlogA : Real.log A = ep * Real.log p := by rw [hA]; push_cast; rw [Real.log_pow]
  have hlogB : Real.log B = eq * Real.log q := by rw [hB']; push_cast; rw [Real.log_pow]
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hBpos : (0 : ℝ) < B := by have : (A : ℝ) + 1 ≤ B := by exact_mod_cast hAB
                                 linarith
  -- (a) `R log B ≤ log n`
  have ha : (R : ℝ) * Real.log B ≤ Real.log n := by
    have hqk : q ^ kq ≤ n := Nat.pow_log_le_self q (by omega)
    have := Real.log_le_log (by exact_mod_cast pow_pos hq.pos kq)
      (show ((q ^ kq : ℕ) : ℝ) ≤ n by exact_mod_cast hqk)
    push_cast at this; rw [Real.log_pow] at this
    have hc : ((R * eq : ℕ) : ℝ) ≤ kq := by exact_mod_cast hReq
    push_cast at hc
    rw [hlogB]
    calc (R : ℝ) * (eq * Real.log q) = (R * eq) * Real.log q := by ring
      _ ≤ kq * Real.log q := by gcongr
      _ ≤ Real.log n := this
  -- (b) `log n < (kp + 1) log p`
  have hb' : Real.log n < ((kp : ℝ) + 1) * Real.log p := by
    have := Nat.lt_pow_succ_log_self hp.one_lt n
    have := Real.log_lt_log hy0 (show (n : ℝ) < ((p ^ (kp + 1) : ℕ) : ℝ) by exact_mod_cast this)
    push_cast at this; rw [Real.log_pow] at this; push_cast at this; linarith
  have hc : (kp : ℝ) ≤ R * ep + V := by exact_mod_cast hkp
  -- combine: `(V+1) log p > log n - R log A`
  have hd : Real.log n - R * Real.log A ≤ ((V : ℝ) + 1) * Real.log p := by
    have : ((kp : ℝ) + 1) * Real.log p ≤ ((R : ℝ) * ep + V + 1) * Real.log p := by gcongr
    rw [hlogA]; nlinarith
  -- `δ = log B - log A ≥ 1/(b+1)`
  have hδ : 1 / ((b : ℝ) + 1) ≤ Real.log B - Real.log A := by
    have hAB' : (A : ℝ) + 1 ≤ B := by exact_mod_cast hAB
    have h1 : Real.log ((A : ℝ) + 1) ≤ Real.log B := Real.log_le_log (by linarith) hAB'
    have h2 := Real.one_sub_inv_le_log_of_pos (x := ((A : ℝ) + 1) / A) (by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have h3 : 1 - (((A : ℝ) + 1) / A)⁻¹ = 1 / ((A : ℝ) + 1) := by field_simp; ring
    have hAb' : (A : ℝ) ≤ b := by exact_mod_cast hAb
    have h4 : 1 / ((b : ℝ) + 1) ≤ 1 / ((A : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  -- `log n · δ ≤ (V+1) log p log B`
  have hlogB0 : 0 < Real.log B := by
    have := hlogA0; linarith [hδ, (by positivity : (0 : ℝ) < 1 / ((b : ℝ) + 1))]
  have he : Real.log n * (Real.log B - Real.log A) ≤ ((V : ℝ) + 1) * Real.log p * Real.log B := by
    have h1 := mul_le_mul_of_nonneg_right hd hlogB0.le
    have h2 := mul_le_mul_of_nonneg_right ha hlogA0
    nlinarith
  have hB'' : (B : ℝ) ≤ b := by exact_mod_cast hBb
  have hlb : Real.log B ≤ b := log_le_of_le hBpos hB''
  have hlp : Real.log p ≤ b :=
    log_le_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.le_of_dvd (by omega) hpb)
  have hV0 : (0 : ℝ) ≤ (V : ℝ) + 1 := by positivity
  have hf : ((V : ℝ) + 1) * Real.log p * Real.log B ≤ ((V : ℝ) + 1) * b * b := by
    have := mul_le_mul hlp hlb hlogB0.le (by positivity)
    calc ((V : ℝ) + 1) * Real.log p * Real.log B = ((V : ℝ) + 1) * (Real.log p * Real.log B) := by ring
      _ ≤ ((V : ℝ) + 1) * (b * b) := by gcongr
      _ = ((V : ℝ) + 1) * b * b := by ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hg1 : Real.log n * (1 / ((b : ℝ) + 1)) ≤ ((V : ℝ) + 1) * b * b := by
    have := mul_le_mul_of_nonneg_left hδ hlogn0; linarith
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  rw [mul_one_div, div_le_iff₀ hb1] at hg1
  nlinarith

lemma rem14_core (h13 : T13) (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → ¬ IsPrimePow b →
      0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
        (1 / (C b : ℝ)) * (Real.log (Real.log n) * Real.log (Real.log (Real.log n)) /
          Real.log (Real.log (Real.log (Real.log n)))) ≤ nzDigits b (lcmUpTo n) := by
  obtain ⟨L₀, C, hL₀c, hCc, hLC⟩ := h13 hEF
  have hcb : Computable fun b : ℕ => ((b + 1) * b ^ 2) ^ 2 :=
    primrec_pow.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (computable_add_const Computable.id 1) (computable_pow_const 2))
      (Computable.const 2)
  refine ⟨fun b => 4 * C b, fun b => 3 ^ (3 ^ (2 * (L₀ b + 27)) + ((b + 1) * b ^ 2) ^ 2),
    computable_mul_const hCc 4,
    computable_three_pow (computable_add
      (computable_three_pow (computable_mul_const (computable_add_const hL₀c 27) 2)) hcb),
    fun b hb hnp => ⟨by have := (hLC b hb).1; show 0 < 4 * C b; omega, ?_⟩⟩
  intro n hn
  simp only at hn ⊢
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨p, hp, hpb, hval⟩ := rem14_val hb hnp hnpos
  have hΛ : 0 < lcmUpTo n := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)
  obtain ⟨-, hNpos, hbN, hdig⟩ := strip_facts hb hΛ
  set V := padicValNat p (stripB b (lcmUpTo n))
  set y := Real.log n with hy
  set c : ℝ := ((b : ℝ) + 1) * b ^ 2 with hc
  have hylog := le_log_of_three_pow hn
  push_cast at hylog
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (L₀ b + 27)) := one_le_pow₀ (by norm_num)
  have hyc : c ^ 2 ≤ y := by rw [hc]; nlinarith
  have hy3 : (3 : ℝ) ^ (2 * (L₀ b + 27)) ≤ y := by nlinarith [sq_nonneg c]
  have hcpos : 0 < c := by rw [hc]; have : (2 : ℝ) ≤ b := by exact_mod_cast hb
                           positivity
  have hypos : 0 < y := by nlinarith
  have hV1 : c ≤ (V : ℝ) + 1 := by
    by_contra hh; push Not at hh
    have : c * ((V : ℝ) + 1) < c * c := mul_lt_mul_of_pos_left hh hcpos
    nlinarith
  have hyV : y ≤ (2 + (V : ℝ)) ^ 2 := by
    have : c * ((V : ℝ) + 1) ≤ ((V : ℝ) + 1) * ((V : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hV1 (by positivity)
    nlinarith [(Nat.cast_nonneg V : (0 : ℝ) ≤ V)]
  have hx := le_log_of_three_pow' hy3
  rw [hdig]
  apply use13 (hLC b hb).1 (hLC b hb).2 hNpos hbN hp hpb
  · push_cast at hx; linarith
  · have := Real.log_le_log hypos hyV
    rw [Real.log_pow] at this; push_cast at this; linarith

/-- **Remark 14 (ii)** (the second claim of Remark 14), with Lemma 13 (`h13`, its statement copied
from `Main.lean`) taken as a hypothesis. The type after `h13` is the second conjunct of
`SparseValuations.remark_14`. -/
theorem remark_14_ii_aux
    (h13 : EvertseFerrettiHyp →
      ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
        ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
          (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
            (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N) :
    EvertseFerrettiHyp →
      ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → ¬ IsPrimePow b →
        0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
          (1 / (C b : ℝ)) * (Real.log (Real.log n) * Real.log (Real.log (Real.log n)) /
            Real.log (Real.log (Real.log (Real.log n)))) ≤ nzDigits b (lcmUpTo n) :=
  fun hEF => rem14_core h13 hEF

/-! ## Remark 12 -/

lemma le_exp_self' (y : ℝ) : y ≤ Real.exp y := by
  have := Real.add_one_le_exp y; linarith

/-- The size claims of Remark 12, with `C(b) = 200 (b+2)^3`. -/
lemma rem12_sizes {b p n : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) (hn : 2 ≤ n) :
    (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ≤
        Real.exp (((200 * (b + 2) ^ 3 : ℕ) : ℝ) * n * Real.log n) ∧
      (⌊mprime b p n⌋₊ : ℝ) ≤ Real.exp (((200 * (b + 2) ^ 3 : ℕ) : ℝ) * n) := by
  obtain ⟨hl1, hl2⟩ := lam_bounds hb hp hpb
  obtain ⟨hs1, hs2⟩ := sigma_bounds b
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2' : (sigma b : ℝ) ≤ b + 2 := by exact_mod_cast hs2
  have hs1' : (1 : ℝ) ≤ sigma b := by exact_mod_cast hs1
  have hC : (((200 * (b + 2) ^ 3 : ℕ) : ℝ)) = 200 * ((b : ℝ) + 2) ^ 3 := by push_cast; ring
  rw [hC]
  have hlogn : 1 / 2 ≤ Real.log n := by
    have := Real.log_le_log (by norm_num) hN; linarith [log_two_gt_half]
  set x := lam b p
  set B : ℝ := (b : ℝ)
  set nn : ℝ := (n : ℝ) with hnn
  constructor
  · set Q : ℝ := 14 * B * (B + 2) * nn ^ 2 with hQ
    have hbase : 7 * x * sigma b * nn ^ 2 ≤ Q := by
      have h1 : x * sigma b ≤ (2 * B) * (B + 2) := mul_le_mul hl2 hs2' (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg nn)
      calc 7 * x * sigma b * nn ^ 2 = 7 * (x * sigma b * nn ^ 2) := by ring
        _ ≤ 7 * ((2 * B) * (B + 2) * nn ^ 2) := by linarith
        _ = Q := by rw [hQ]; ring
    have hb1 : 1 ≤ 7 * x * sigma b * nn ^ 2 := by
      have : (1 : ℝ) ≤ x * sigma b := by nlinarith
      nlinarith
    have hQ1 : 1 ≤ Q := le_trans hb1 hbase
    have hlogQ : Real.log Q ≤ (28 * B * (B + 2) + 2) * Real.log nn := by
      rw [hQ, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have := log_le_self' (x := 14 * B * (B + 2)) (by positivity)
      push_cast
      have h0 : 0 ≤ 28 * B * (B + 2) := by positivity
      have := mul_le_mul_of_nonneg_left hlogn h0
      nlinarith
    calc (7 * x * sigma b * nn ^ 2) ^ (n * sigma b) ≤ Q ^ (n * sigma b) := by gcongr
      _ ≤ Q ^ (n * (b + 2)) := pow_le_pow_right₀ hQ1 (Nat.mul_le_mul_left _ hs2)
      _ = Real.exp (((n * (b + 2) : ℕ) : ℝ) * Real.log Q) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp (200 * (B + 2) ^ 3 * nn * Real.log nn) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hl0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
          have h1 : nn * (B + 2) * Real.log Q ≤ nn * (B + 2) * ((28 * B * (B + 2) + 2) * Real.log nn) := by
            gcongr
          have h2 : (28 * B * (B + 2) + 2) ≤ 200 * (B + 2) ^ 2 := by nlinarith
          have h3 : 0 ≤ nn * (B + 2) * Real.log nn := by
            have : 0 ≤ Real.log nn := by linarith
            positivity
          nlinarith
  · have hm0 : 0 ≤ mprime b p n := by
      unfold mprime
      exact mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
    refine (Nat.floor_le hm0).trans ?_
    have e10 : (10 : ℝ) ^ 6 ≤ Real.exp (18 * nn) := by
      have h3 : (10 : ℝ) ≤ Real.exp 3 := by
        have h := Real.exp_one_gt_d9
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (10 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := by gcongr
      calc (10 : ℝ) ^ 6 ≤ Real.exp 3 ^ 6 := by gcongr
        _ = Real.exp (18 * 1) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (18 * nn) := by gcongr; linarith
    have e2 : (2 : ℝ) ^ (2 * n) ≤ Real.exp (2 * nn) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      calc (2 : ℝ) ^ (2 * n) ≤ Real.exp 1 ^ (2 * n) := by gcongr
        _ = Real.exp (2 * nn) := by rw [← Real.exp_nat_mul, hnn]; push_cast; ring_nf
    have en : nn ^ 12 ≤ Real.exp (12 * nn) := by
      calc nn ^ 12 ≤ Real.exp nn ^ 12 := by gcongr; exact le_exp_self' nn
        _ = Real.exp (12 * nn) := by rw [← Real.exp_nat_mul, hnn]; push_cast; ring_nf
    have ex : (4 * x) ^ 2 ≤ Real.exp (64 * B ^ 2 * nn) := by
      calc (4 * x) ^ 2 ≤ (8 * B) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ ≤ Real.exp ((8 * B) ^ 2) := le_exp_self' _
        _ ≤ Real.exp (64 * B ^ 2 * nn) := by
            apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg B]
    have el : Real.log (24 * x * nn) ≤ Real.exp (48 * B * nn) := by
      have h1 : 24 * x * nn ≤ 48 * B * nn := by
        have := mul_le_mul_of_nonneg_right hl2 (by linarith : (0 : ℝ) ≤ nn); linarith
      exact (log_le_of_le (by positivity) h1).trans (le_exp_self' _)
    have el0 : 0 ≤ Real.log (24 * x * nn) := Real.log_nonneg (by nlinarith)
    unfold mprime
    calc 10 ^ 6 * 2 ^ (2 * n) * nn ^ 12 * (4 * x) ^ 2 * Real.log (24 * x * nn)
        ≤ Real.exp (18 * nn) * Real.exp (2 * nn) * Real.exp (12 * nn) *
            Real.exp (64 * B ^ 2 * nn) * Real.exp (48 * B * nn) := by
          gcongr
      _ = Real.exp ((32 + 64 * B ^ 2 + 48 * B) * nn) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (200 * (B + 2) ^ 3 * nn) := by
          apply Real.exp_le_exp.mpr
          have : 32 + 64 * B ^ 2 + 48 * B ≤ 200 * (B + 2) ^ 3 := by nlinarith
          nlinarith

lemma padicValNat_two_ten : padicValNat 2 10 = 1 := by
  have := Fact.mk Nat.prime_two
  have h1 : 1 ≤ padicValNat 2 10 := (padicValNat_dvd_iff_le (by norm_num)).1 (by norm_num)
  have h2 : ¬ 2 ≤ padicValNat 2 10 := fun h => by
    have := (padicValNat_dvd_iff_le (p := 2) (a := 10) (by norm_num)).2 h; norm_num at this
  omega

lemma lam_ten : (3.32 : ℝ) < lam 10 2 := by
  unfold lam
  rw [padicValNat_two_ten, pow_one]
  have h2 : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h2]
  have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 83 < 10 ^ 25 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h ⊢
  linarith

lemma sigma_ten : 3 ≤ sigma 10 := by
  have h2 : (2 : ℕ) ∈ Nat.primeFactors 10 :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, by norm_num, by norm_num⟩
  have h5 : (5 : ℕ) ∈ Nat.primeFactors 10 :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_five, by norm_num, by norm_num⟩
  have hsub : ({2, 5} : Finset ℕ) ⊆ Nat.primeFactors 10 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc : 2 ≤ (Nat.primeFactors 10).card := by
    have := Finset.card_le_card hsub; simpa using this
  unfold sigma Splaces
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (by
    intro a b h
    injection h with h1
    injection h1 with h2
    exact Subtype.ext h2), Finset.card_attach]
  omega

lemma log_ge_two {y : ℝ} (hy : 7.4 ≤ y) : 2 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
  nlinarith

/-- A lower bound for `M` at `b = 10`, `p = 2`. -/
lemma Mconst_ten_ge (n : ℕ) (hn : 2 ≤ n) :
    (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ (3 * n) *
        (10 ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * (13.28 : ℝ) ^ 2 * 2) ≤ Mconst 10 2 n := by
  have hl := lam_ten
  have hs : (3 : ℝ) ≤ sigma 10 := by exact_mod_cast sigma_ten
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Mconst
  have hb1 : 1 ≤ 7 * 3.32 * 3 * (n : ℝ) ^ 2 := by nlinarith
  have hbase : 7 * 3.32 * 3 * (n : ℝ) ^ 2 ≤ 7 * lam 10 2 * sigma 10 * (n : ℝ) ^ 2 := by
    have : 3.32 * 3 ≤ lam 10 2 * sigma 10 := by nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  have hlog : 2 ≤ Real.log (24 * lam 10 2 * n) := log_ge_two (by nlinarith)
  have hexp : 3 * n ≤ n * sigma 10 := by
    have := sigma_ten; nlinarith
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · calc (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ (3 * n)
        ≤ (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ (n * sigma 10) := pow_le_pow_right₀ hb1 hexp
      _ ≤ _ := by gcongr
  · have h4 : (13.28 : ℝ) ^ 2 ≤ (4 * lam 10 2) ^ 2 := by gcongr; linarith
    gcongr

lemma Mconst_ten_two : (10 : ℝ) ^ 28 < Mconst 10 2 2 := by
  have := Mconst_ten_ge 2 le_rfl
  norm_num at this ⊢
  linarith

lemma Mconst_ten_ge3 (n : ℕ) (hn : 3 ≤ n) : (10 : ℝ) ^ 41 < Mconst 10 2 n := by
  have h := Mconst_ten_ge n (by omega)
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (7 * 3.32 * 3 * (3 : ℝ) ^ 2) ^ 9 ≤ (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ (3 * n) := by
    calc (7 * 3.32 * 3 * (3 : ℝ) ^ 2) ^ 9 ≤ (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ 9 := by gcongr
      _ ≤ (7 * 3.32 * 3 * (n : ℝ) ^ 2) ^ (3 * n) :=
          pow_le_pow_right₀ (by nlinarith) (by omega)
  have h2 : (2 : ℝ) ^ 6 ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3 : ℝ) ^ 12 ≤ (n : ℝ) ^ 12 := by gcongr
  have h4 : (10 : ℝ) ^ 6 * 2 ^ 6 * 3 ^ 12 * (13.28 : ℝ) ^ 2 * 2 ≤
      10 ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * (13.28 : ℝ) ^ 2 * 2 := by gcongr
  have h5 : (10 : ℝ) ^ 41 < (7 * 3.32 * 3 * (3 : ℝ) ^ 2) ^ 9 *
      ((10 : ℝ) ^ 6 * 2 ^ 6 * 3 ^ 12 * (13.28 : ℝ) ^ 2 * 2) := by norm_num
  have h6 := mul_le_mul h1 h4 (by positivity) (by positivity)
  linarith

/-- For `b = 10`, `p = 2` and `m ≥ 1`: the expansions of `log` of the right side of (4) and of
the right side of (14). -/
lemma rem12_compare (n m : ℕ) (_hn : 2 ≤ n) (hm : 1 ≤ m) :
    Real.log (elemBound 10 2 m) = ((m : ℝ) - 1) * Real.log (lam 10 2 + 1) +
        Real.log (Real.logb 2 10) ∧
      finalBound 10 2 n m = Real.log (Real.logb 2 10) + Real.log (K0 10 2 n) +
        Mconst 10 2 n * Real.log (2 * omega 10 2 n * (lam 10 2 + 1)) + Real.log (lam 10 2 + 1) +
        (m : ℝ) * Real.log (4 * lam 10 2) / ((n : ℝ) - 1) := by
  have hl := (lam_bounds (b := 10) (p := 2) (by norm_num) Nat.prime_two (by norm_num)).1
  have hg := (logb_bounds (b := 10) (p := 2) (by norm_num) Nat.prime_two (by norm_num)).1
  push_cast at hg
  constructor
  · unfold elemBound
    push_cast
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    rw [Nat.cast_sub hm]; push_cast; ring
  · unfold finalBound; push_cast; ring

lemma remark_12_core :
    (∃ C : ℕ → ℕ, Computable C ∧ ∀ b p n : ℕ, 2 ≤ b → p.Prime → p ∣ b → 2 ≤ n →
      (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ≤
          Real.exp ((C b : ℝ) * n * Real.log n) ∧
        (⌊mprime b p n⌋₊ : ℝ) ≤ Real.exp ((C b : ℝ) * n)) ∧
    (10 : ℝ) ^ 28 < Mconst 10 2 2 ∧ (∀ n : ℕ, 3 ≤ n → (10 : ℝ) ^ 41 < Mconst 10 2 n) ∧
    Real.log (lam 10 2 + 1) < Real.log (4 * lam 10 2) ∧
    (∀ m : ℕ, 1 ≤ m → Real.log (elemBound 10 2 m) < finalBound 10 2 2 m) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → finalBound 10 2 n m < Real.log (elemBound 10 2 m) →
      (10 : ℝ) ^ 41 < m) := by
  have hl := (lam_bounds (b := 10) (p := 2) (by norm_num) Nat.prime_two (by norm_num)).1
  have hθ : 0 < Real.log (lam 10 2 + 1) := Real.log_pos (by linarith)
  have hθη : Real.log (lam 10 2 + 1) < Real.log (4 * lam 10 2) :=
    Real.log_lt_log (by linarith) (by linarith)
  -- common lower bound for the extra terms of (14)
  have hextra : ∀ n : ℕ, 2 ≤ n →
      0 ≤ Real.log (K0 10 2 n) ∧ 0 ≤ Mconst 10 2 n ∧
        Real.log (lam 10 2 + 1) ≤ Real.log (2 * omega 10 2 n * (lam 10 2 + 1)) := by
    intro n hn
    have hω := omega_ge_one (b := 10) (p := 2) hl hn
    refine ⟨Real.log_nonneg (K0_ge_one hl hn), Mconst_nonneg hl hn,
      Real.log_le_log (by linarith) (by nlinarith)⟩
  have he : ∀ m : ℕ, 1 ≤ m → Real.log (elemBound 10 2 m) < finalBound 10 2 2 m := by
    intro m hm
    obtain ⟨h1, h2⟩ := rem12_compare 2 m le_rfl hm
    obtain ⟨k0, M0, hlog⟩ := hextra 2 le_rfl
    rw [h1, h2]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 ≤ Mconst 10 2 2 * Real.log (2 * omega 10 2 2 * (lam 10 2 + 1)) :=
      mul_nonneg M0 (hθ.le.trans hlog)
    have : ((m : ℝ) - 1) * Real.log (lam 10 2 + 1) ≤ (m : ℝ) * Real.log (4 * lam 10 2) := by
      nlinarith
    norm_num
    linarith
  refine ⟨⟨fun b => 200 * (b + 2) ^ 3, ?_, fun b p n hb hp hpb hn' => rem12_sizes hb hp hpb hn'⟩,
    Mconst_ten_two, Mconst_ten_ge3, hθη, he, ?_⟩
  · exact computable_mul_const (primrec_pow.to_comp.comp (computable_add_const Computable.id 2)
      (Computable.const 3)) 200
  · intro n m hn hm hlt
    rcases Nat.lt_or_ge n 3 with h2 | h3
    · have : n = 2 := by omega
      subst this
      exact absurd hlt (not_lt.mpr (he m hm).le)
    · obtain ⟨h1, h2⟩ := rem12_compare n m hn hm
      obtain ⟨k0, M0, hlog⟩ := hextra n hn
      rw [h1, h2] at hlt
      have hN : (3 : ℝ) ≤ n := by exact_mod_cast h3
      have hη0 : 0 ≤ (m : ℝ) * Real.log (4 * lam 10 2) / ((n : ℝ) - 1) := by
        apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
      have hMl : Mconst 10 2 n * Real.log (lam 10 2 + 1) ≤
          Mconst 10 2 n * Real.log (2 * omega 10 2 n * (lam 10 2 + 1)) :=
        mul_le_mul_of_nonneg_left hlog M0
      have hlt' : Mconst 10 2 n * Real.log (lam 10 2 + 1) < (m : ℝ) * Real.log (lam 10 2 + 1) := by
        nlinarith
      have hMm : Mconst 10 2 n < m := lt_of_mul_lt_mul_right hlt' hθ.le
      linarith [Mconst_ten_ge3 n h3]

/-- **Remark 12** (no hypothesis). The type is that of `SparseValuations.remark_12`. -/
theorem remark_12_aux :
    (∃ C : ℕ → ℕ, Computable C ∧ ∀ b p n : ℕ, 2 ≤ b → p.Prime → p ∣ b → 2 ≤ n →
      (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ≤
          Real.exp ((C b : ℝ) * n * Real.log n) ∧
        (⌊mprime b p n⌋₊ : ℝ) ≤ Real.exp ((C b : ℝ) * n)) ∧
    (10 : ℝ) ^ 28 < Mconst 10 2 2 ∧ (∀ n : ℕ, 3 ≤ n → (10 : ℝ) ^ 41 < Mconst 10 2 n) ∧
    Real.log (lam 10 2 + 1) < Real.log (4 * lam 10 2) ∧
    (∀ m : ℕ, 1 ≤ m → Real.log (elemBound 10 2 m) < finalBound 10 2 2 m) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → finalBound 10 2 n m < Real.log (elemBound 10 2 m) →
      (10 : ℝ) ^ 41 < m) :=
  remark_12_core

end SparseValuations.AssemblyAux
