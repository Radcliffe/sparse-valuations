import SparseValuations.Common

/-!
# Lemma 10 (the set `U`), proof helper (Part C)

`lemma_10_aux` has the type of `SparseValuations.lemma_10`, preceded by Lemma 9 (`h9`) and
Lemma 8 (`h8`) as explicit hypotheses, their statements copied from Main.lean.
-/

open Finset

namespace SparseValuations.IntervalsAux

/-! ## `λ ≥ 1` -/

lemma lam_ge_one {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) : 1 ≤ lam b p := by
  haveI := Fact.mk hp
  unfold lam
  have he : 1 ≤ padicValNat p b := one_le_padicValNat_of_dvd (by omega) hpb
  have hdvd : p ^ padicValNat p b ∣ b := pow_padicValNat_dvd
  have hle : p ^ padicValNat p b ≤ b := Nat.le_of_dvd (by omega) hdvd
  have h2 : 2 ≤ p ^ padicValNat p b := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h2' : (2 : ℝ) ≤ (p : ℝ) ^ padicValNat p b := by exact_mod_cast h2
  have hle' : (p : ℝ) ^ padicValNat p b ≤ (b : ℝ) := by exact_mod_cast hle
  have hpos : 0 < Real.log ((p : ℝ) ^ padicValNat p b) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hpos, one_mul]
  exact Real.log_le_log (by linarith) hle'

/-! ## Linear independence of the forms of Section 4 -/

lemma li_of_forms {n : ℕ} (f : Fin n → Option (Fin n))
    (hf : ∀ i : Fin n, i.val ≠ 0 → f i = some i)
    (h0 : ∀ i : Fin n, i.val = 0 → formVec (f i) i = 1) :
    LinearIndependent ℚ (fun i => formVec (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hk : ∀ k, ∑ i, g i * formVec (f i) k = 0 := by
    intro k
    have := congrFun hg k
    simpa [Finset.sum_apply] using this
  have hzero : ∀ k : Fin n, k.val = 0 → g k = 0 := by
    intro k hk0
    have := hk k
    rw [Finset.sum_eq_single k] at this
    · simpa [h0 k hk0] using this
    · intro i _ hik
      have hi : i.val ≠ 0 := fun h => hik (Fin.ext (by omega))
      rw [hf i hi]
      simp [formVec, Pi.single_apply, Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  intro k
  by_cases hk0 : k.val = 0
  · exact hzero k hk0
  · have := hk k
    rw [Finset.sum_eq_single k] at this
    · rw [hf k hk0] at this
      simpa [formVec] using this
    · intro i _ hik
      by_cases hi : i.val = 0
      · simp [hzero i hi]
      · rw [hf i hi]
        simp [formVec, Pi.single_apply, Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h

lemma ourForms_li (p n : ℕ) (v : Place) :
    LinearIndependent ℚ (fun i => formVec (ourForms p n v i)) := by
  apply li_of_forms
  · intro i hi
    cases v with
    | infty => rfl
    | prime q => simp [ourForms, hi]
  · intro i _
    cases v with
    | infty => simp [ourForms, formVec]
    | prime q =>
      simp only [ourForms]
      split_ifs <;> simp [formVec]

/-! ## Digits: the coordinates of `x^{(j)}` are positive -/

lemma length_digitPositions (b N : ℕ) : (digitPositions b N).length = nzDigits b N := by
  unfold digitPositions nzDigits
  rw [← List.countP_eq_length_filter]
  set l := Nat.digits b N
  have hl : (List.range l.length).map (fun i => l.getD i 0) = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  conv_rhs => rw [← hl]
  rw [List.countP_map]
  rfl

lemma dig_ne_zero {b N i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ nzDigits b N) : dig b N i ≠ 0 := by
  have hlt : i - 1 < (digitPositions b N).length := by rw [length_digitPositions]; omega
  unfold dig kpos
  rw [List.getD_eq_getElem _ _ hlt]
  have hmem := List.getElem_mem hlt
  generalize (digitPositions b N)[i - 1] = e at hmem ⊢
  unfold digitPositions at hmem
  rw [List.mem_filter] at hmem
  simpa using hmem.2

lemma trunc_pos {b N s : ℕ} (hb : 0 < b) (h1 : 1 ≤ s) (h2 : s ≤ nzDigits b N) :
    0 < trunc b N s := by
  unfold trunc
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => dig b N i * b ^ kpos b N i)
    (fun i _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_refl 1, h1⟩))
  exact Nat.mul_pos (Nat.pos_of_ne_zero (dig_ne_zero le_rfl (by omega))) (pow_pos hb _)

lemma tIndex_le (b p N : ℕ) : tIndex b p N ≤ nzDigits b N := by
  unfold tIndex
  split_ifs with h
  · exact (Nat.find_spec h).2.1.le
  · exact le_rfl

lemma xvec_pos {b p N n j : ℕ} (hb : 0 < b) (hj : IsGood b p N n j) (i : Fin n) :
    0 < xvec b N n j i := by
  have ht := tIndex_le b p N
  obtain ⟨hnj, hjt, _⟩ := hj
  have := i.isLt
  unfold xvec
  split_ifs with hi
  · exact_mod_cast trunc_pos hb (by omega) (by omega)
  · exact_mod_cast
      Nat.mul_pos (Nat.pos_of_ne_zero (dig_ne_zero (by omega) (by omega))) (pow_pos hb _)

/-! ## From heights to `κ_j` -/

/-- First case of the paper's proof: `H(x) < n^{n/(ε/2)}` gives `κ_j < K_1`. -/
lemma kappa_lt_K1 {b p n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) (hlam : 0 < lam b p) {κ H : ℝ}
    (hlo : (b : ℝ) ^ (κ / 2) < H) (hhi : H < (n : ℝ) ^ ((n : ℝ) / (eps b p / 2))) :
    κ < K1 b p n := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := Real.log_lt_log (Real.rpow_pos_of_pos hb0 _) (hlo.trans hhi)
  rw [Real.log_rpow hb0, Real.log_rpow hn0] at h
  have he : (n : ℝ) / (eps b p / 2) = 4 * lam b p * n := by
    unfold eps; field_simp; ring
  rw [he] at h
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  unfold K1 Real.logb
  rw [mul_div_assoc', lt_div_iff₀ hlogb]
  nlinarith

/-- Second case of the paper's proof: `H_h ≤ H(x) < H_h^ω` and `b^{κ/2} < H(x) < b^κ` give
`log κ ∈ (β_h, β_h + log 2ω)` with `β_h = log log_b H_h`. -/
lemma log_kappa_mem {b : ℕ} (hb : 2 ≤ b) {κ H Hh ω : ℝ} (hκ : 0 < κ)
    (hlo : (b : ℝ) ^ (κ / 2) < H) (hhi : H < (b : ℝ) ^ κ) (hHh : 1 < Hh) (h1 : Hh ≤ H)
    (h2 : H < Hh ^ ω) (hω : 0 < ω) :
    Real.log κ ∈
      Set.Ioo (Real.log (Real.logb b Hh)) (Real.log (Real.logb b Hh) + Real.log (2 * ω)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hHh0 : 0 < Hh := by linarith
  have hH0 : 0 < H := by linarith
  have hL1 : κ / 2 < Real.logb b H := (Real.lt_logb_iff_rpow_lt hb1 hH0).2 hlo
  have hL2 : Real.logb b H < κ := (Real.logb_lt_iff_lt_rpow hb1 hH0).2 hhi
  have hB0 : 0 < Real.logb b Hh := Real.logb_pos hb1 hHh
  have hB1 : Real.logb b Hh ≤ Real.logb b H := Real.logb_le_logb_of_le hb1 hHh0 h1
  have hB2 : Real.logb b H < ω * Real.logb b Hh := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos hHh0]
    exact Real.logb_lt_logb hb1 hH0 h2
  constructor
  · exact Real.log_lt_log hB0 (by linarith)
  · have : κ < 2 * ω * Real.logb b Hh := by linarith
    calc Real.log κ < Real.log (2 * ω * Real.logb b Hh) := Real.log_lt_log hκ this
      _ = _ := by rw [Real.log_mul (mul_pos two_pos hω).ne' hB0.ne', add_comm]

lemma mono_aux (Hs : ℕ → ℝ) (F : ℕ) (hmono : ∀ h, 1 ≤ h → h < F → Hs h < Hs (h + 1)) :
    ∀ h, 1 ≤ h → h ≤ F → Hs 1 ≤ Hs h := by
  intro h h1 hF
  induction h, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (hmono k hk (by omega)).le

/-! ## Lemma 10 -/

/-- **Lemma 10**, with Lemma 9 (`h9`) and Lemma 8 (`h8`) taken as hypotheses (their statements
copied from Main.lean). Theorem 6 is applied with `ε/2` in place of `ε` to each system of
Lemma 9; the `#𝒟 · ⌊m'⌋` intervals `[H_h, H_h^ω)` give the points `β = log log_b H_h`. -/
theorem lemma_10_aux
    (h9 : ∀ (b p n : ℕ) (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) (hn : 2 ≤ n),
      ∃ D : Finset (Place → Fin n → ℝ),
        (D.card : ℝ) ≤ (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ∧
        (∀ d ∈ D, (∀ v ∈ Splaces b, ∀ i, d v i ≤ 0) ∧
          ∑ v ∈ Splaces b, ∑ i, d v i = -(n : ℝ) - eps b p / 2) ∧
        ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
          ∃ d ∈ D, SolvesSystem (Splaces b) (ourForms p n) d (xvec b N n j))
    (h8 : ∀ {b p N n j : ℕ} (h : Hyp b p N) (hn : 2 ≤ n) (hj : IsGood b p N n j),
      (b : ℝ) ^ ((kappa b N j : ℝ) / 2) < height (xvec b N n j) ∧
      height (xvec b N n j) < (b : ℝ) ^ (kappa b N j : ℝ) ∧
      ∑ v ∈ Splaces b, ∑ i : Fin n,
          Real.log (absv v (evalForm (ourForms p n v i) (xvec b N n j)) / vnorm v (xvec b N n j))
        ≤ -((n : ℝ) + eps b p) * Real.log (height (xvec b N n j)))
    (hEF : EvertseFerrettiHyp) (b p n : ℕ) (hb : 2 ≤ b) (hp : p.Prime)
    (hpb : p ∣ b) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (β : Fin k → ℝ), (k : ℝ) ≤ Mconst b p n ∧
      ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
        (kappa b N j : ℝ) < K1 b p n ∨
          Real.log (kappa b N j) ∈ ⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n)) := by
  obtain ⟨D, hDcard, hDprop, hDsol⟩ := h9 b p n hb hp hpb hn
  have hlam := lam_ge_one hb hp hpb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : eps b p / 2 = 1 / (4 * lam b p) := by unfold eps; field_simp; ring
  have hε0 : 0 < eps b p / 2 := by rw [hε]; positivity
  have hε1 : eps b p / 2 ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; linarith
  have hm' : (10 : ℝ) ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * (eps b p / 2) ^ (-2 : ℤ) *
      Real.log (6 * n / (eps b p / 2)) = mprime b p n := by
    unfold mprime
    rw [hε]
    have h1 : (1 / (4 * lam b p)) ^ (-2 : ℤ) = (4 * lam b p) ^ 2 := by
      rw [zpow_neg, one_div, inv_zpow, inv_inv]; norm_cast
    have h2 : 6 * (n : ℝ) / (1 / (4 * lam b p)) = 24 * lam b p * n := by
      field_simp; ring
    rw [h1, h2]
  have hω' : 2 * (n : ℝ) / (eps b p / 2) * Real.log (6 * n) = omega b p n := by
    unfold omega
    rw [hε]; field_simp; ring
  have hω0 : 0 < omega b p n := by
    unfold omega
    have : 0 < Real.log (6 * (n : ℝ)) := Real.log_pos (by linarith)
    positivity
  have hmp0 : 0 ≤ mprime b p n := by
    unfold mprime
    have : 0 < Real.log (24 * lam b p * n) := Real.log_pos (by nlinarith)
    positivity
  set F := ⌊mprime b p n⌋₊ with hF
  have hEFd : ∀ d ∈ D, ∃ (Hs : ℕ → ℝ) (ρ : ℕ) (I : ℕ → Finset (Fin n)),
      (n : ℝ) ^ ((n : ℝ) / (eps b p / 2)) ≤ Hs 1 ∧
      (∀ h, 1 ≤ h → h < F → Hs h < Hs (h + 1)) ∧
      1 ≤ ρ ∧
      (∀ r ∈ Icc 1 ρ, (I r).Nonempty) ∧
      ∀ x : Fin n → ℚ, x ≠ 0 → SolvesSystem (Splaces b) (ourForms p n) d x →
        (∀ r ∈ Icc 1 ρ, ∑ i ∈ I r, x i = 0) ∨
        height x ∈ Set.Ico 1 ((n : ℝ) ^ ((n : ℝ) / (eps b p / 2))) ∪
          ⋃ h ∈ Icc 1 F, Set.Ico (Hs h) (Hs h ^ omega b p n) := by
    intro d hd
    have := hEF (Splaces b) n hn (ourForms p n) (fun v _ => ourForms_li p n v) d (eps b p / 2)
      (hDprop d hd).1 (by rw [(hDprop d hd).2]) hε0 hε1
    simp only [hm', hω'] at this
    obtain ⟨Hs, ρ, I, h1, h2, h3, h4, _, h6⟩ := this
    exact ⟨Hs, ρ, I, h1, h2, h3, h4, h6⟩
  choose! Hs ρ I hHs1 hHsmono hρ hI hsol using hEFd
  let β : Fin (D.card * F) → ℝ := fun i =>
    Real.log (Real.logb b (Hs (D.equivFin.symm (finProdFinEquiv.symm i).1)
      ((finProdFinEquiv.symm i).2.val + 1)))
  refine ⟨D.card * F, β, ?_, ?_⟩
  · have hA : (0 : ℝ) ≤ (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) :=
      le_trans (Nat.cast_nonneg _) hDcard
    unfold Mconst
    push_cast
    exact mul_le_mul hDcard (Nat.floor_le hmp0) (Nat.cast_nonneg _) hA
  intro N hN hbN j hj
  have hHyp : Hyp b p N := ⟨hb, hp, hpb, hN, hbN⟩
  obtain ⟨hlo, hhi, _⟩ := h8 hHyp hn hj
  obtain ⟨d, hd, hsolve⟩ := hDsol N hN hbN j hj
  have hb0 : 0 < b := by omega
  have hx0 : xvec b N n j ≠ 0 := by
    intro h
    have := xvec_pos (p := p) hb0 hj ⟨0, by omega⟩
    rw [h] at this
    exact lt_irrefl _ this
  rcases hsol d hd (xvec b N n j) hx0 hsolve with hT | hH
  · exfalso
    have h1 : 1 ∈ Icc 1 (ρ d) := Finset.mem_Icc.2 ⟨le_rfl, hρ d hd⟩
    exact (Finset.sum_pos (fun i _ => xvec_pos hb0 hj i) (hI d hd 1 h1)).ne' (hT 1 h1)
  rcases hH with hH | hH
  · exact Or.inl (kappa_lt_K1 hb hn (by linarith) hlo hH.2)
  · right
    simp only [Set.mem_iUnion] at hH
    obtain ⟨h, hhmem, hHs⟩ := hH
    obtain ⟨hh1, hhF⟩ := Finset.mem_Icc.1 hhmem
    rw [Set.mem_iUnion]
    refine ⟨finProdFinEquiv (D.equivFin ⟨d, hd⟩, ⟨h - 1, by omega⟩), ?_⟩
    have hβ : β (finProdFinEquiv (D.equivFin ⟨d, hd⟩, ⟨h - 1, by omega⟩)) =
        Real.log (Real.logb b (Hs d h)) := by
      simp only [β, Equiv.symm_apply_apply]
      congr 3
      omega
    rw [hβ]
    have hHh : 1 < Hs d h := by
      have hpow : 1 < (n : ℝ) ^ ((n : ℝ) / (eps b p / 2)) :=
        Real.one_lt_rpow (by linarith) (by positivity)
      exact lt_of_lt_of_le hpow ((hHs1 d hd).trans (mono_aux (Hs d) F (hHsmono d hd) h hh1 hhF))
    have hκ : (0 : ℝ) < kappa b N j := by unfold kappa; positivity
    exact log_kappa_mem hb hκ hlo hhi hHh hHs.1 hHs.2 hω0

end SparseValuations.IntervalsAux
