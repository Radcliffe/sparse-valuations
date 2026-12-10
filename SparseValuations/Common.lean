import Mathlib

/-!
# Common definitions

Definitions shared by the formalization of D. G. Radcliffe, "The p-adic valuation of integers
with few nonzero digits" (version 1).

Indexing convention: the paper's objects indexed `1 ≤ j ≤ m` (digit positions `k_j`, digits
`d_j`, truncations `N_j`, `κ_j`) are Lean functions of `j : ℕ`; their values outside `1 ≤ j ≤ m`
are junk and never used by a statement.
-/

open Finset

namespace SparseValuations

/-! ## Digits (Section 1) -/

/-- `c_b(A)`: the number of nonzero digits of `A` in base `b` (tex l.44). -/
def nzDigits (b A : ℕ) : ℕ :=
  (Nat.digits b A).countP (fun d => d ≠ 0)

/-! ## Truncations (Section 2) -/

/-- Standing hypotheses of Sections 2–6 (tex l.186): `b ≥ 2`, `p` a prime dividing `b`, and `N` a
positive integer not divisible by `b`. -/
structure Hyp (b p N : ℕ) : Prop where
  two_le : 2 ≤ b
  prime : p.Prime
  dvd : p ∣ b
  pos : 0 < N
  not_dvd : ¬ b ∣ N

/-- The positions `k_1 < k_2 < ⋯ < k_m` of the nonzero base-`b` digits of `N`, as a list in
increasing order. -/
def digitPositions (b N : ℕ) : List ℕ :=
  (List.range (Nat.digits b N).length).filter (fun i => (Nat.digits b N).getD i 0 ≠ 0)

/-- `k_j` (tex l.188–192), for `1 ≤ j ≤ m`: the position of the `j`-th lowest nonzero digit of `N`. -/
def kpos (b N j : ℕ) : ℕ :=
  (digitPositions b N).getD (j - 1) 0

/-- `d_j` (tex l.188–192), for `1 ≤ j ≤ m`: the digit of `N` at position `k_j`. -/
def dig (b N j : ℕ) : ℕ :=
  (Nat.digits b N).getD (kpos b N j) 0

/-- `N_j = ∑_{i=1}^{j} d_i b^{k_i}` (tex l.204): the truncation of `N` formed by its lowest `j`
nonzero digits. -/
def trunc (b N j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 j, dig b N i * b ^ kpos b N i

/-- `κ_j = k_j + 1` (tex l.204). -/
def kappa (b N j : ℕ) : ℕ :=
  kpos b N j + 1

/-- `λ = log b / log p^e` with `e = ν_p(b)` (tex l.193–195). -/
noncomputable def lam (b p : ℕ) : ℝ :=
  Real.log b / Real.log ((p : ℝ) ^ padicValNat p b)

open Classical in
/-- The index `t` of Lemma 4 (tex l.218): the least `j < m` with `e k_{j+1} > V`, where
`m = c_b(N)`, `V = ν_p(N)` and `e = ν_p(b)`, or `t = m` if there is no such `j`. -/
noncomputable def tIndex (b p N : ℕ) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ j < nzDigits b N ∧ padicValNat p N < padicValNat p b * kpos b N (j + 1)
  then Nat.find h else nzDigits b N

/-! ## Places, absolute values, heights (Section 3) -/

/-- The places of `ℚ` (tex l.328): the symbol `∞` and the primes. -/
inductive Place
  | infty
  | prime (q : Nat.Primes)

/-- Equality of places is decidable. -/
instance instDecidableEqPlace : DecidableEq Place
  | .infty, .infty => isTrue rfl
  | .infty, .prime _ => isFalse (by intro h; cases h)
  | .prime _, .infty => isFalse (by intro h; cases h)
  | .prime q, .prime r =>
    if h : q = r then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)

/-- `|x|_v` (tex l.328–334): the usual absolute value at `∞`, and `|x|_q = q^{-ν_q(x)}` for
`x ≠ 0`, `|0|_q = 0` at a prime `q`, where `ν_q(y/z) = ν_q(|y|) - ν_q(|z|)`. -/
noncomputable def absv : Place → ℚ → ℝ
  | .infty, x => |(x : ℝ)|
  | .prime q, x => if x = 0 then 0 else ((q : ℕ) : ℝ) ^ (-(padicValRat q x))

/-- `‖x‖_v = max_i |x_i|_v` (tex l.362). -/
noncomputable def vnorm {n : ℕ} (v : Place) (x : Fin n → ℚ) : ℝ :=
  ⨆ i, absv v (x i)

/-- The height `H(x) = ∏_v ‖x‖_v` over all places `v` of `ℚ` (tex l.362). -/
noncomputable def height {n : ℕ} (x : Fin n → ℚ) : ℝ :=
  ∏ᶠ v : Place, vnorm v x

/-- `S = {∞} ∪ {q prime : q ∣ b}` (tex l.352). -/
def Splaces (b : ℕ) : Finset Place :=
  insert Place.infty
    ((b.primeFactors.attach).image
      (fun q => Place.prime ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩))

/-- `σ = #S` (tex l.352). -/
def sigma (b : ℕ) : ℕ := (Splaces b).card

/-! ## Linear forms and the system of inequalities (Section 3) -/

/-- A linear form from the set `{X_1, …, X_n, X_1 + ⋯ + X_n}` of Theorem 6: `some i` is the
coordinate `X_{i+1}` and `none` is the sum form. This gives its coefficient vector. -/
def formVec {n : ℕ} : Option (Fin n) → Fin n → ℚ
  | none => fun _ => 1
  | some i => Pi.single i 1

/-- The value at `x` of a linear form from `{X_1, …, X_n, X_1 + ⋯ + X_n}`. -/
def evalForm {n : ℕ} (f : Option (Fin n)) (x : Fin n → ℚ) : ℚ :=
  ∑ i, formVec f i * x i

/-- `x` solves the system (9) (tex l.422):
`|L^{(v)}_i(x)|_v / ‖x‖_v ≤ H(x)^{d_{iv}}` for `v ∈ S`, `1 ≤ i ≤ n`. -/
def SolvesSystem {n : ℕ} (S : Finset Place) (L : Place → Fin n → Option (Fin n))
    (d : Place → Fin n → ℝ) (x : Fin n → ℚ) : Prop :=
  ∀ v ∈ S, ∀ i, absv v (evalForm (L v i) x) / vnorm v x ≤ height x ^ d v i

/-- Theorem 6 (Evertse–Ferretti, the case of `ℚ` of [EF, Cor. 1.3], with `ρ ≥ 1` and nonempty
`I_r` from [EF, Thm 1.2, Lemma 15.3]; tex l.401–431), as stated in the paper. A literature result,
taken as a hypothesis. The subspace `T` is given by `ρ ≥ 1` nonempty pairwise disjoint sets
`I_1, …, I_ρ ⊆ {1, …, n}`, and the reals `H_1 < ⋯ < H_{⌊m'⌋}` by a function `Hs` on `1, …, ⌊m'⌋`. -/
def EvertseFerrettiHyp : Prop :=
  ∀ (S : Finset Place) (n : ℕ), 2 ≤ n →
  ∀ (L : Place → Fin n → Option (Fin n)),
    (∀ v ∈ S, LinearIndependent ℚ (fun i => formVec (L v i))) →
  ∀ (d : Place → Fin n → ℝ) (ε : ℝ),
    (∀ v ∈ S, ∀ i, d v i ≤ 0) →
    ∑ v ∈ S, ∑ i, d v i = -(n : ℝ) - ε → 0 < ε → ε ≤ 1 →
    let m' : ℝ := 10 ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * ε ^ (-2 : ℤ) * Real.log (6 * n / ε)
    let ω' : ℝ := 2 * n / ε * Real.log (6 * n)
    ∃ (Hs : ℕ → ℝ) (ρ : ℕ) (I : ℕ → Finset (Fin n)),
      (n : ℝ) ^ ((n : ℝ) / ε) ≤ Hs 1 ∧
      (∀ h, 1 ≤ h → h < ⌊m'⌋₊ → Hs h < Hs (h + 1)) ∧
      1 ≤ ρ ∧
      (∀ r ∈ Icc 1 ρ, (I r).Nonempty) ∧
      (∀ r ∈ Icc 1 ρ, ∀ r' ∈ Icc 1 ρ, r ≠ r' → Disjoint (I r) (I r')) ∧
      ∀ x : Fin n → ℚ, x ≠ 0 → SolvesSystem S L d x →
        (∀ r ∈ Icc 1 ρ, ∑ i ∈ I r, x i = 0) ∨
        height x ∈ Set.Ico 1 ((n : ℝ) ^ ((n : ℝ) / ε)) ∪
          ⋃ h ∈ Icc 1 ⌊m'⌋₊, Set.Ico (Hs h) (Hs h ^ ω')

/-! ## Vectors for the Subspace Theorem (Section 4) -/

/-- `ε = 1/(2λ)` (tex l.455). -/
noncomputable def eps (b p : ℕ) : ℝ := 1 / (2 * lam b p)

/-- Definition 7 (tex l.459–464): `j` is good (for window length `n`) if `n ≤ j < t` and, with
`s = j - n + 1`, `κ_j ≥ 4λ max(κ_s, n)`. -/
def IsGood (b p N n j : ℕ) : Prop :=
  n ≤ j ∧ j < tIndex b p N ∧
    4 * lam b p * max ((kappa b N (j - n + 1) : ℕ) : ℝ) (n : ℝ) ≤ (kappa b N j : ℝ)

/-- Definition 7 (tex l.465–468): the vector
`x^{(j)} = (N_s, d_{s+1} b^{k_{s+1}}, …, d_j b^{k_j}) ∈ ℤ^n_{>0}`, `s = j - n + 1`. -/
def xvec (b N n j : ℕ) : Fin n → ℚ := fun i =>
  if i.val = 0 then (trunc b N (j - n + 1) : ℚ)
  else (dig b N (j - n + 1 + i.val) * b ^ kpos b N (j - n + 1 + i.val) : ℕ)

/-- The linear forms of Section 4 (tex l.481–487): at every `v ∈ S` other than `p` the coordinates
`X_1, …, X_n`; at `v = p` the sum `X_1 + ⋯ + X_n` together with `X_2, …, X_n`. -/
def ourForms (p n : ℕ) : Place → Fin n → Option (Fin n)
  | .infty, i => some i
  | .prime q, i => if (q : ℕ) = p ∧ i.val = 0 then none else some i

/-! ## Constants of Lemma 10 (Section 5) -/

/-- `ω = 8λn log 6n` (tex l.637). -/
noncomputable def omega (b p n : ℕ) : ℝ := 8 * lam b p * n * Real.log (6 * n)

/-- `K_1 = 8λn log_b n` (tex l.637). -/
noncomputable def K1 (b p n : ℕ) : ℝ := 8 * lam b p * n * Real.logb b n

/-- `M = (7λσn²)^{nσ} · 10^6 2^{2n} n^{12} (4λ)² log(24λn)` (tex l.639–640). -/
noncomputable def Mconst (b p n : ℕ) : ℝ :=
  (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) *
    (10 ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * (4 * lam b p) ^ 2 * Real.log (24 * lam b p * n))

/-- `m' = 10^6 2^{2n} n^{12} (4λ)² log(24λn)` (tex l.654): the number `m'` of Theorem 6 with `ε/2 = 1/(4λ)`
in place of `ε`, which bounds the number `⌊m'⌋` of intervals one system contributes in Lemma 10. -/
noncomputable def mprime (b p n : ℕ) : ℝ :=
  10 ^ 6 * 2 ^ (2 * n) * (n : ℝ) ^ 12 * (4 * lam b p) ^ 2 * Real.log (24 * lam b p * n)

/-! ## The bounds compared in Remark 12 (Sections 2 and 6) -/

/-- `K_0 = max(K_1, 4λn, (λ+1)^{n-1})` (tex l.754). -/
noncomputable def K0 (b p n : ℕ) : ℝ :=
  max (K1 b p n) (max (4 * lam b p * n) ((lam b p + 1) ^ (n - 1)))

/-- The right side of the elementary bound (4), `V < (λ+1)^{m-1} log_p b` (tex l.257–259). -/
noncomputable def elemBound (b p m : ℕ) : ℝ :=
  (lam b p + 1) ^ (m - 1) * Real.logb p b

/-- The right side of (14), the bound for `log V` (tex l.770–772):
`log log_p b + log K_0 + M log(2ω(λ+1)) + log(λ+1) + m log(4λ)/(n-1)`. -/
noncomputable def finalBound (b p n m : ℕ) : ℝ :=
  Real.log (Real.logb p b) + Real.log (K0 b p n) +
    Mconst b p n * Real.log (2 * omega b p n * (lam b p + 1)) + Real.log (lam b p + 1) +
    (m : ℝ) * Real.log (4 * lam b p) / ((n : ℝ) - 1)

/-! ## Section 7 -/

/-- `N` in `A = b^r N` with `b ∤ N` (tex l.828): `A` with its trailing base-`b` zeros removed. -/
noncomputable def stripB (b A : ℕ) : ℕ := A / b ^ multiplicity b A

/-- `Λ_n = lcm(1, …, n)` (Section 1, tex l.150). -/
def lcmUpTo (n : ℕ) : ℕ := (Icc 1 n).lcm id

end SparseValuations
