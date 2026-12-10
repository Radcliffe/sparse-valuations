import SparseValuations.Common
import SparseValuations.Proofs.Elementary
import SparseValuations.Proofs.Heights
import SparseValuations.Proofs.Intervals
import SparseValuations.Proofs.Assembly

/-!
# The p-adic valuation of integers with few nonzero digits

Formalization of D. G. Radcliffe, "The p-adic valuation of integers with few nonzero
digits" (version 1).

The asymptotic notation `X ≪_b Y` ("`X ≤ C Y` for a constant `C > 0` depending only on `b`") and
the thresholds `n ≥ n_0(b)` are unfolded into explicit constants. The paper's constants are
effective (tex l.50–51), and this is formalized: each constant is the value `C(b)` of a function
`C : ℕ → ℕ` that is `Computable`, quantified before `b`, so it depends on `b` only; a positive real
constant `c(b)` is written `1 / C(b)` with `C(b) > 0`.

## Index

| Paper | Lean |
|---|---|
| Definition (c_b(A), number of nonzero base-b digits, tex l.44) | `SparseValuations.nzDigits` |
| Definition (standing hypotheses of Sections 2–6, tex l.186) | `SparseValuations.Hyp` |
| Definition (k_j, d_j, N_j, κ_j, λ, tex l.188–204) | `SparseValuations.digitPositions` `SparseValuations.kpos` `SparseValuations.dig` `SparseValuations.trunc` `SparseValuations.kappa` `SparseValuations.lam` |
| Definition (the index t, tex l.218) | `SparseValuations.tIndex` |
| Definition (places, absolute values, norms and height, tex l.328–362) | `SparseValuations.Place` `SparseValuations.absv` `SparseValuations.vnorm` `SparseValuations.height` |
| Definition (S and σ, tex l.352) | `SparseValuations.Splaces` `SparseValuations.sigma` |
| Definition (linear forms and the system (9), tex l.374–424) | `SparseValuations.formVec` `SparseValuations.evalForm` `SparseValuations.SolvesSystem` |
| Theorem 1 | `SparseValuations.theorem_1` |
| Corollary 2 | `SparseValuations.corollary_2` |
| Corollary 3 | `SparseValuations.corollary_3` |
| Lemma 4 | `SparseValuations.lemma_4` |
| Example 5 | `SparseValuations.example_5` |
| Theorem 6 | `SparseValuations.EvertseFerrettiHyp` (literature result [EF, Cor. 1.3], taken as a hypothesis) |
| Definition 7 | `SparseValuations.IsGood` `SparseValuations.xvec` |
| Definition (ε and the linear forms of Section 4, tex l.455 and tex l.481–487) | `SparseValuations.eps` `SparseValuations.ourForms` |
| Lemma 8 | `SparseValuations.lemma_8` |
| Lemma 9 | `SparseValuations.lemma_9` |
| Definition (ω, K₁, M of Lemma 10, tex l.637–640; m′, tex l.654) | `SparseValuations.omega` `SparseValuations.K1` `SparseValuations.Mconst` `SparseValuations.mprime` |
| Lemma 10 | `SparseValuations.lemma_10` |
| Lemma 11 | `SparseValuations.lemma_11` |
| Definition (K₀, tex l.754; the right sides of (4), tex l.257–259, and (14), tex l.770–772) | `SparseValuations.K0` `SparseValuations.elemBound` `SparseValuations.finalBound` |
| Remark 12 | `SparseValuations.remark_12` |
| Lemma 13 | `SparseValuations.lemma_13` |
| Definition (removing trailing zeros, A = b^r N, tex l.828; Λ_n, tex l.150) | `SparseValuations.stripB` `SparseValuations.lcmUpTo` |
| Remark 14 | `SparseValuations.remark_14` |
-/

open Finset

namespace SparseValuations

/-- **Theorem 1.** Let `b ≥ 2`, `p` a prime dividing `b`, and `N` a positive integer not divisible
by `b`. If `m = c_b(N)`, then `log(2 + ν_p(N)) ≪_b m log log(m+3) / log(m+2)`, with an effective
constant: there is a computable function `C : ℕ → ℕ` with `C(b) > 0` and
`log(2 + ν_p(N)) ≤ C(b) · m log log(m+3) / log(m+2)` (reading (b) of effectivity, the author's
answer). Assumes Theorem 6 (`EvertseFerrettiHyp`). -/
theorem theorem_1 (hEF : EvertseFerrettiHyp) :
    ∃ C : ℕ → ℕ, Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ p N : ℕ, p.Prime → p ∣ b → 0 < N → ¬ b ∣ N →
        Real.log (2 + padicValNat p N) ≤
          (C b : ℝ) * ((nzDigits b N : ℝ) * Real.log (Real.log (nzDigits b N + 3)) /
            Real.log (nzDigits b N + 2)) := by
  exact AssemblyAux.theorem_1_aux ElementaryAux.lemma_4_aux
    (fun hEF b p n hb hp hpb hn => IntervalsAux.lemma_10_aux (HeightsAux.lemma_9_aux ElementaryAux.lemma_4_aux)
      (fun h hn hj => HeightsAux.lemma_8_aux ElementaryAux.lemma_4_aux h hn hj) hEF b p n hb hp hpb hn)
    (fun J n θ η c₀ ℓ M hJ hn hθ hη hc₀ _ _ =>
      ElementaryAux.lemma_11_aux J n θ η c₀ ℓ M hJ hn hθ hη hc₀) hEF

/-- **Corollary 2** (powers). Let `a, b ≥ 2`, and suppose that the ratios `ν_q(a)/ν_q(b)`, for
primes `q ∣ b`, are not all equal. Then `c_b(a^n) ≫_b log n log log n / log log log n` for
`n ≥ n_0(b)`; the implied constant and `n_0(b)` are effective and do not depend on `a`: there are
computable functions `C, n_0 : ℕ → ℕ` with `C(b) > 0` and
`c_b(a^n) ≥ (1/C(b)) log n log log n / log log log n` for `n ≥ n_0(b)` (reading (b) of
effectivity, the author's answer). Assumes Theorem 6 (`EvertseFerrettiHyp`). -/
theorem corollary_2 (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ a : ℕ, 2 ≤ a →
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
          (padicValNat q₁ a : ℚ) / padicValNat q₁ b ≠ (padicValNat q₂ a : ℚ) / padicValNat q₂ b) →
        ∀ n : ℕ, n₀ b ≤ n →
          (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
            ≤ nzDigits b (a ^ n) := by
  exact AssemblyAux.corollary_2_aux (AssemblyAux.lemma_13_aux theorem_1) hEF

/-- **Corollary 3** (factorials). Let `b ≥ 2` be such that the numbers `ν_q(b)(q-1)`, for primes
`q ∣ b`, are not all equal. Then `c_b(n!) ≫_b log n log log n / log log log n` for `n ≥ n_0(b)`,
with an effective implied constant and `n_0(b)`: there are computable functions
`C, n_0 : ℕ → ℕ` with `C(b) > 0` and `c_b(n!) ≥ (1/C(b)) log n log log n / log log log n` for
`n ≥ n_0(b)` (reading (b) of effectivity, the author's answer).
Assumes Theorem 6 (`EvertseFerrettiHyp`). -/
theorem corollary_3 (hEF : EvertseFerrettiHyp) :
    ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b →
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ b ∧ q₂ ∣ b ∧
        padicValNat q₁ b * (q₁ - 1) ≠ padicValNat q₂ b * (q₂ - 1)) →
      0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
        (1 / (C b : ℝ)) * (Real.log n * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))
          ≤ nzDigits b n.factorial := by
  exact AssemblyAux.corollary_3_aux (AssemblyAux.lemma_13_aux theorem_1) hEF

/-- **Lemma 4.** With `t` the least `j < m` with `e k_{j+1} > V` (or `t = m`):
(i) for `1 ≤ j < t`, `ν_p(N_j) ≥ e k_{j+1}` and `κ_{j+1} < λκ_j + 1 ≤ (λ+1)κ_j`;
(ii) `V < κ_t log_p b`. Here `V = ν_p(N)`, `e = ν_p(b)`. -/
theorem lemma_4 {b p N : ℕ} (h : Hyp b p N) :
    (∀ j, 1 ≤ j → j < tIndex b p N →
      padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
      (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
      lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
    (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b := by
  exact ElementaryAux.lemma_4_aux h

/-- **Example 5.** `b = 10`, `p = 2` (so `e = 1`, `λ ≈ 3.32`), `N = 9003008 = 9·10^6 + 3·10^3 + 8
= 2^13 · 1099`: `m = 3`, `(k_1, k_2, k_3) = (0, 3, 6)`, `V = 13`, `t = 3`; `N_1 = 8 = 2^3` and
`N_2 = 3008 = 2^6 · 47` are divisible by `2^{k_2}` and `2^{k_3}`; and `2^k ∣ M < 10` forces
`k ≤ 3`, `2^k ∣ M < 10^4` forces `k ≤ 13` (for `M > 0`). -/
theorem example_5 :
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
  exact ElementaryAux.example_5_aux

/-- **Lemma 8.** Let `j` be good (window length `n ≥ 2`) and `x = x^{(j)}`. Then
(i) `b^{κ_j/2} < H(x) < b^{κ_j}`;
(ii) `∑_{v ∈ S} ∑_{i=1}^n log(|L^{(v)}_i(x)|_v / ‖x‖_v) ≤ -(n + ε) log H(x)`,
for the linear forms of Section 4 and `ε = 1/(2λ)`. For `n = 2` the statement is true only vacuously:
no index is good when `n = 2`, since Lemma 4(i) gives `κ_j < λκ_{j-1} + 1 < 4λ max(κ_{j-1}, 2)`
(VACUOUS.md row 1). -/
theorem lemma_8 {b p N n j : ℕ} (h : Hyp b p N) (hn : 2 ≤ n) (hj : IsGood b p N n j) :
    (b : ℝ) ^ ((kappa b N j : ℝ) / 2) < height (xvec b N n j) ∧
    height (xvec b N n j) < (b : ℝ) ^ (kappa b N j : ℝ) ∧
    ∑ v ∈ Splaces b, ∑ i : Fin n,
        Real.log (absv v (evalForm (ourForms p n v i) (xvec b N n j)) / vnorm v (xvec b N n j))
      ≤ -((n : ℝ) + eps b p) * Real.log (height (xvec b N n j)) := by
  exact HeightsAux.lemma_8_aux lemma_4 h hn hj

/-- **Lemma 9** (finitely many systems). There is a set `𝒟`, depending only on `b`, `p` and `n`,
of at most `(7λσn²)^{nσ}` exponent tuples `(d_{iv})`, each with `d_{iv} ≤ 0` and
`∑_{v ∈ S} ∑_i d_{iv} = -n - ε/2`, such that for every good `j` the vector `x^{(j)}` solves the
system (9) for some `(d_{iv}) ∈ 𝒟`. -/
theorem lemma_9 (b p n : ℕ) (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) (hn : 2 ≤ n) :
    ∃ D : Finset (Place → Fin n → ℝ),
      (D.card : ℝ) ≤ (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ∧
      (∀ d ∈ D, (∀ v ∈ Splaces b, ∀ i, d v i ≤ 0) ∧
        ∑ v ∈ Splaces b, ∑ i, d v i = -(n : ℝ) - eps b p / 2) ∧
      ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
        ∃ d ∈ D, SolvesSystem (Splaces b) (ourForms p n) d (xvec b N n j) := by
  exact HeightsAux.lemma_9_aux lemma_4 b p n hb hp hpb hn

/-- **Lemma 10.** With `ω = 8λn log 6n`, `K_1 = 8λn log_b n` and `M` as defined, there is a set
`U ⊆ ℝ`, depending only on `b`, `p` and `n`, a union of at most `M` intervals of length
`log(2ω)`, such that every good `j` satisfies `κ_j < K_1` or `log κ_j ∈ U`.
Assumes Theorem 6 (`EvertseFerrettiHyp`). -/
theorem lemma_10 (hEF : EvertseFerrettiHyp) (b p n : ℕ) (hb : 2 ≤ b) (hp : p.Prime)
    (hpb : p ∣ b) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (β : Fin k → ℝ), (k : ℝ) ≤ Mconst b p n ∧
      ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
        (kappa b N j : ℝ) < K1 b p n ∨
          Real.log (kappa b N j) ∈ ⋃ i, Set.Ioo (β i) (β i + Real.log (2 * omega b p n)) := by
  exact IntervalsAux.lemma_10_aux (fun b p n hb hp hpb hn => lemma_9 b p n hb hp hpb hn)
    (fun h hn hj => lemma_8 h hn hj) hEF b p n hb hp hpb hn

/-- **Lemma 11.** Let `J ≥ 1`, `n ≥ 2`, and `θ, η, c_0, ℓ, M ≥ 0`. Suppose
`0 = u_1 ≤ u_2 ≤ ⋯ ≤ u_J` with `u_{j+1} - u_j ≤ θ`, and `W ⊆ ℝ` is a union of at most `M`
intervals of total length at most `ℓ`. Assume every `j` with `u_j > c_0` and `u_j ∉ W` has
`j ≥ n` and `u_j - u_{j-n+1} ≤ η`. Then `u_J ≤ c_0 + ℓ + Mθ + (J-1)η/(n-1)`.
(The intervals are `I_1, …, I_k`, `k ≤ M`, each an interval of `ℝ` contained in
`[a_i, a_i + len_i]` with `∑ len_i ≤ ℓ`; `u` is indexed from 1.)
The hypotheses `0 ≤ ℓ` and `0 ≤ M` are the paper's; the proof does not use them (they follow
from the others). -/
theorem lemma_11 (J n : ℕ) (θ η c₀ ℓ M : ℝ) (hJ : 1 ≤ J) (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hc₀ : 0 ≤ c₀) (hℓ : 0 ≤ ℓ) (hM : 0 ≤ M) (u : ℕ → ℝ) (hu1 : u 1 = 0)
    (hmono : ∀ j, 1 ≤ j → j < J → u j ≤ u (j + 1))
    (hinc : ∀ j, 1 ≤ j → j < J → u (j + 1) - u j ≤ θ)
    (W : Set ℝ) (k : ℕ) (I : Fin k → Set ℝ) (a len : Fin k → ℝ) (hk : (k : ℝ) ≤ M)
    (hW : W = ⋃ i, I i) (hI : ∀ i, (I i).OrdConnected) (hIa : ∀ i, I i ⊆ Set.Icc (a i) (a i + len i))
    (hlen0 : ∀ i, 0 ≤ len i) (hlen : ∑ i, len i ≤ ℓ)
    (hslow : ∀ j, 1 ≤ j → j ≤ J → c₀ < u j → u j ∉ W → n ≤ j ∧ u j - u (j - n + 1) ≤ η) :
    u J ≤ c₀ + ℓ + M * θ + (J - 1 : ℝ) * η / (n - 1 : ℝ) := by
  exact ElementaryAux.lemma_11_aux J n θ η c₀ ℓ M hJ hn hθ hη hc₀ u hu1 hmono hinc W k I a len hk
    hW hI hIa hlen0 hlen hslow

/-- Bridge for Lemma 11 (open item K3-1 of the adjudicators' conditions). The paper's hypothesis
"`W` is a union of at most `M` intervals of total length at most `ℓ`" (tex l.692–693), with an
interval a bounded order-connected subset of `ℝ` and its length its diameter, is equivalent to the
form `lemma_11` assumes: `W = ⋃ I_i` with `k ≤ M` order-connected `I_i ⊆ [a_i, a_i + len_i]`,
`len_i ≥ 0` and `∑ len_i ≤ ℓ`. -/
theorem lemma_11_bridge (W : Set ℝ) (M ℓ : ℝ) :
    (∃ (k : ℕ) (I : Fin k → Set ℝ), (k : ℝ) ≤ M ∧ W = ⋃ i, I i ∧
      (∀ i, (I i).OrdConnected ∧ Bornology.IsBounded (I i)) ∧ ∑ i, Metric.diam (I i) ≤ ℓ) ↔
    (∃ (k : ℕ) (I : Fin k → Set ℝ) (a len : Fin k → ℝ), (k : ℝ) ≤ M ∧ W = ⋃ i, I i ∧
      (∀ i, (I i).OrdConnected) ∧ (∀ i, I i ⊆ Set.Icc (a i) (a i + len i)) ∧
      (∀ i, 0 ≤ len i) ∧ ∑ i, len i ≤ ℓ) := by
  constructor
  · rintro ⟨k, I, hk, hW, hI, hlen⟩
    classical
    refine ⟨k, I, fun i => if (I i).Nonempty then sInf (I i) else 0,
      fun i => Metric.diam (I i), hk, hW, fun i => (hI i).1, fun i => ?_,
      fun i => Metric.diam_nonneg, hlen⟩
    by_cases hne : (I i).Nonempty
    · simp only [hne, ite_true]
      have hb := (hI i).2
      rw [Real.diam_eq hb]
      intro x hx
      exact ⟨csInf_le hb.bddBelow hx, by
        have := le_csSup hb.bddAbove hx; linarith⟩
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  · rintro ⟨k, I, a, len, hk, hW, hI, hIa, hlen0, hlen⟩
    refine ⟨k, I, hk, hW, fun i => ⟨hI i, Metric.isBounded_Icc _ _ |>.subset (hIa i)⟩, ?_⟩
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hlen
    calc Metric.diam (I i) ≤ Metric.diam (Set.Icc (a i) (a i + len i)) :=
          Metric.diam_mono (hIa i) (Metric.isBounded_Icc _ _)
      _ = len i := by rw [Real.diam_Icc (by linarith [hlen0 i])]; ring

/-- **Remark 12** (its size claims, numerical claims and comparisons). The number of systems
`(7λσn²)^{nσ}` (Lemma 9) is `exp(O_b(n log n))`, and the number `⌊m'⌋` of intervals each system
contributes (Lemma 10) is `exp(O_b(n))`, for `n ≥ 2`, with effective constants (a computable
`C : ℕ → ℕ` of `b`; reading (b), the author's answers). For `b = 10` and `p = 2`: `M > 10^28` when
`n = 2`, `M > 10^41` when `n ≥ 3`, and `log(4λ) > log(λ+1)`; with `n = 2` the bound (14) is weaker
than the elementary bound (4) (for every `m ≥ 1`, `log` of the right side of (4) is below the right
side of (14)); and (14), for any `n ≥ 2`, can improve on (4) only when `m > 10^41`. -/
theorem remark_12 :
    (∃ C : ℕ → ℕ, Computable C ∧ ∀ b p n : ℕ, 2 ≤ b → p.Prime → p ∣ b → 2 ≤ n →
      (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ≤
          Real.exp ((C b : ℝ) * n * Real.log n) ∧
        (⌊mprime b p n⌋₊ : ℝ) ≤ Real.exp ((C b : ℝ) * n)) ∧
    (10 : ℝ) ^ 28 < Mconst 10 2 2 ∧ (∀ n : ℕ, 3 ≤ n → (10 : ℝ) ^ 41 < Mconst 10 2 n) ∧
    Real.log (lam 10 2 + 1) < Real.log (4 * lam 10 2) ∧
    (∀ m : ℕ, 1 ≤ m → Real.log (elemBound 10 2 m) < finalBound 10 2 2 m) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → finalBound 10 2 n m < Real.log (elemBound 10 2 m) →
      (10 : ℝ) ^ 41 < m) := by
  exact AssemblyAux.remark_12_aux

/-- **Lemma 13.** There are constants `L_0(b)` and `c(b) > 0` such that: if `N ≥ 1`, `b ∤ N`,
`p ∣ b` is prime and `log(2 + ν_p(N)) ≥ L` for some `L ≥ L_0(b)`, then
`c_b(N) ≥ c(b) L log L / log log L`. The constants are effective: there are computable functions
`L_0, C : ℕ → ℕ` with `C(b) > 0`, and `c(b) = 1/C(b)` (reading (b) of effectivity, the author's
answer). Assumes Theorem 6 (`EvertseFerrettiHyp`). -/
theorem lemma_13 (hEF : EvertseFerrettiHyp) :
    ∃ L₀ C : ℕ → ℕ, Computable L₀ ∧ Computable C ∧ ∀ b : ℕ, 2 ≤ b → 0 < C b ∧
      ∀ (N p : ℕ) (L : ℝ), 1 ≤ N → ¬ b ∣ N → p.Prime → p ∣ b →
        (L₀ b : ℝ) ≤ L → L ≤ Real.log (2 + padicValNat p N) →
          (1 / (C b : ℝ)) * (L * Real.log L / Real.log (Real.log L)) ≤ nzDigits b N := by
  exact AssemblyAux.lemma_13_aux theorem_1 hEF

/-- **Remark 14** (least common multiples). Write `Λ_n = b^r N` with `b ∤ N`. Then
`ν_q(Λ_n) = ⌊log_q n⌋` for each prime `q`; for `b` not a prime power,
`c_b(Λ_n) ≫_b log log n log log log n / log log log log n` for large `n`; and for every prime `q`
the residual valuation satisfies `ν_q(N) ≤ ν_q(Λ_n) ≤ log_2 n`.
The constant and threshold of the second claim are effective by the paper's convention
(tex l.50–51): computable functions `C, n_0 : ℕ → ℕ` of `b` (reading (b) of effectivity, the
author's answer). Only the second claim assumes Theorem 6 (`EvertseFerrettiHyp`).
In the first and third claims the hypotheses `1 ≤ n` and (in the third) `2 ≤ b` are the paper's
conventions; the proofs do not use them. -/
theorem remark_14 :
    (∀ n q : ℕ, 1 ≤ n → q.Prime → padicValNat q (lcmUpTo n) = Nat.log q n) ∧
    (EvertseFerrettiHyp →
      ∃ C n₀ : ℕ → ℕ, Computable C ∧ Computable n₀ ∧ ∀ b : ℕ, 2 ≤ b → ¬ IsPrimePow b →
        0 < C b ∧ ∀ n : ℕ, n₀ b ≤ n →
          (1 / (C b : ℝ)) * (Real.log (Real.log n) * Real.log (Real.log (Real.log n)) /
            Real.log (Real.log (Real.log (Real.log n)))) ≤ nzDigits b (lcmUpTo n)) ∧
    (∀ b n q : ℕ, 2 ≤ b → 1 ≤ n → q.Prime →
      padicValNat q (stripB b (lcmUpTo n)) ≤ padicValNat q (lcmUpTo n) ∧
      (padicValNat q (lcmUpTo n) : ℝ) ≤ Real.logb 2 n) := by
  exact ⟨ElementaryAux.remark_14_i_aux, AssemblyAux.remark_14_ii_aux lemma_13, ElementaryAux.remark_14_iii_aux⟩

end SparseValuations
