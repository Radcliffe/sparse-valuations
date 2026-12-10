import SparseValuations.Main

/-!
# Examples

Named witnesses and definition tests for the formalization of
D. G. Radcliffe, "The p-adic valuation of integers with few nonzero digits".
-/

namespace SparseValuations

/-! ## Tests of the definitions against the paper's examples and degenerate cases -/

/-- Example 5's number: digit positions `0, 3, 6`. -/
example : digitPositions 10 9003008 = [0, 3, 6] := by decide

example : nzDigits 10 9003008 = 3 := by decide

example : (dig 10 9003008 1, dig 10 9003008 2, dig 10 9003008 3) = (8, 3, 9) := by decide

example : (trunc 10 9003008 1, trunc 10 9003008 2, trunc 10 9003008 3) = (8, 3008, 9003008) := by
  decide

example : (kappa 10 9003008 1, kappa 10 9003008 2, kappa 10 9003008 3) = (1, 4, 7) := by decide

/-- `N_m = N` for Example 5 (tex l.208). -/
example : trunc 10 9003008 (nzDigits 10 9003008) = 9003008 := by decide

/-- Degenerate case: `N = 1` has one nonzero digit, `k_1 = 0`, `N_1 = 1`. -/
example : nzDigits 10 1 = 1 ∧ kpos 10 1 1 = 0 ∧ trunc 10 1 1 = 1 := by decide

/-- Degenerate case: `N = 0` has no nonzero digits. -/
example : nzDigits 10 0 = 0 := by decide

/-- Zeros between digits are not counted: `1001` in base 10. -/
example : nzDigits 10 1001 = 2 ∧ digitPositions 10 1001 = [0, 3] := by decide

/-- Base 2: `c_2(2^5 - 1) = 5`. -/
example : nzDigits 2 31 = 5 := by decide

/-- `|9003008|_2 = 2^{-13}` (tex l.336). -/
example : absv (.prime ⟨2, Nat.prime_two⟩) 9003008 = (2 : ℝ) ^ (-13 : ℤ) := by
  have h : padicValRat 2 (9003008 : ℚ) = 13 := by
    rw [show (9003008 : ℚ) = ((9003008 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    have : padicValNat 2 9003008 = 13 := by
      rw [show (9003008 : ℕ) = 2 ^ 13 * 1099 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
      simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 1099 by norm_num)]
    exact_mod_cast this
  simp [absv, h]

/-- `|0|_q = 0`. -/
example : absv (.prime ⟨3, Nat.prime_three⟩) 0 = 0 := by simp [absv]

/-- Example 5 (`b = 10`, `p = 2`): the index `t` is `3 = m`. -/
example : tIndex 10 2 9003008 = 3 := by
  have hV : padicValNat 2 9003008 = 13 := by
    rw [show (9003008 : ℕ) = 2 ^ 13 * 1099 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 1099 by norm_num)]
  have he : padicValNat 2 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num)]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 5 by norm_num)]
  have hm : nzDigits 10 9003008 = 3 := by decide
  have hk2 : kpos 10 9003008 2 = 3 := by decide
  have hk3 : kpos 10 9003008 3 = 6 := by decide
  unfold tIndex
  rw [dif_neg]
  · exact hm
  · rintro ⟨j, hj1, hjm, hj⟩
    rw [hm] at hjm
    interval_cases j <;> simp_all

/-- The vector `x^{(j)}` for Example 5 with `n = 2`, `j = 3` (so `s = 2`):
`(N_2, d_3 b^{k_3}) = (3008, 9000000)`. -/
example : xvec 10 9003008 2 3 = ![3008, 9000000] := by
  have h2 : trunc 10 9003008 2 = 3008 := by decide
  have hd : dig 10 9003008 3 = 9 := by decide
  have hk : kpos 10 9003008 3 = 6 := by decide
  ext i; fin_cases i <;> simp [xvec, h2, hd, hk]

/-- The forms at `p`: the sum form in place of `X_1`. -/
example : evalForm (ourForms 2 2 (.prime ⟨2, Nat.prime_two⟩) 0) ![3008, 9000000] = 9003008 := by
  simp [ourForms, evalForm, formVec, Fin.sum_univ_two]; norm_num

/-- `S = {∞, 2, 5}` for `b = 10`, so `σ = 3`. -/
example : sigma 10 = 3 := by
  have h : Nat.primeFactors 10 = {2, 5} := by
    rw [show (10:ℕ) = 2 * 5 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, (by norm_num : Nat.Prime 5).primeFactors]; rfl
  unfold sigma Splaces
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_of_injective _ (by
    intro a b h; injection h with h; exact Subtype.ext (congrArg Subtype.val h :))]
  simp [h]

end SparseValuations
