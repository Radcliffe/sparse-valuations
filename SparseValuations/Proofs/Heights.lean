import SparseValuations.Common

/-!
# Part B: heights and systems (Lemmas 8 and 9)

Author-side proofs of `SparseValuations.lemma_8` and `SparseValuations.lemma_9`, as
`lemma_8_aux` and `lemma_9_aux`. Lemma 8 uses Lemma 4 (i), which is taken as the hypothesis `h4`
(the statement of `SparseValuations.lemma_4`, copied exactly).
-/

open Finset

namespace SparseValuations.HeightsAux

open SparseValuations

/-! ## Absolute values -/

lemma absv_prime (q : Nat.Primes) (x : ℚ) : absv (.prime q) x = (padicNorm q x : ℝ) := by
  by_cases hx : x = 0 <;> simp [absv, padicNorm, hx]

lemma absv_prime_mk (p : ℕ) (hp : p.Prime) (x : ℚ) :
    absv (.prime ⟨p, hp⟩) x = (padicNorm p x : ℝ) :=
  absv_prime ⟨p, hp⟩ x

lemma absv_nonneg (v : Place) (x : ℚ) : 0 ≤ absv v x := by
  cases v with
  | infty => exact abs_nonneg _
  | prime q => rw [absv_prime]; exact_mod_cast padicNorm.nonneg _

lemma absv_pos (v : Place) {x : ℚ} (hx : x ≠ 0) : 0 < absv v x := by
  cases v with
  | infty => simp [absv, hx]
  | prime q =>
    have := Fact.mk q.2
    rw [absv_prime]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hx).symm

lemma absv_mul (v : Place) (x y : ℚ) : absv v (x * y) = absv v x * absv v y := by
  cases v with
  | infty => simp [absv, abs_mul]
  | prime q =>
    have := Fact.mk q.2
    simp only [absv_prime, padicNorm.mul, Rat.cast_mul]

lemma absv_infty_nat (y : ℕ) : absv .infty (y : ℚ) = y := by simp [absv]

lemma absv_prime_nat_le_one (q : Nat.Primes) (y : ℕ) : absv (.prime q) (y : ℚ) ≤ 1 := by
  have := Fact.mk q.2
  rw [absv_prime]; exact_mod_cast padicNorm.of_nat y

lemma absv_prime_nat_eq_one (q : Nat.Primes) {y : ℕ} (h : ¬ (q : ℕ) ∣ y) :
    absv (.prime q) (y : ℚ) = 1 := by
  have := Fact.mk q.2
  rw [absv_prime, (padicNorm.nat_eq_one_iff y).2 h]; simp

/-- The places `q` for the primes `q ∣ y`, for `y ≠ 0` (empty for `y = 0`). -/
def primesPl (y : ℕ) : Finset Place :=
  (y.primeFactors.attach).image (fun q => Place.prime ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩)

lemma mem_primesPl {y : ℕ} (hy : y ≠ 0) (q : Nat.Primes) :
    Place.prime q ∈ primesPl y ↔ (q : ℕ) ∣ y := by
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := Finset.mem_image.1 h
    cases hr
    exact Nat.dvd_of_mem_primeFactors r.2
  · intro h
    exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, hy⟩⟩, Finset.mem_attach _ _, rfl⟩

lemma infty_not_mem_primesPl (y : ℕ) : Place.infty ∉ primesPl y := by
  intro h
  obtain ⟨r, _, hr⟩ := Finset.mem_image.1 h
  cases hr

lemma Splaces_eq (b : ℕ) : Splaces b = insert Place.infty (primesPl b) := rfl

/-- The product of `|y|_q` over the primes `q ∣ y` is `1/y`. -/
lemma prod_primesPl_absv {y : ℕ} (hy : y ≠ 0) :
    ∏ v ∈ primesPl y, absv v (y : ℚ) = (y : ℝ)⁻¹ := by
  unfold primesPl
  rw [Finset.prod_image (by
    intro a _ c _ h
    exact Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (Place.prime.inj h)))]
  have key : ∀ q : Nat.Primes,
      absv (.prime q) (y : ℚ) = ((((q : ℕ) : ℝ) ^ (y.factorization q))⁻¹) := by
    intro q
    have hq' := q.2
    have := Fact.mk hq'
    rw [absv_prime]
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hy), padicValRat.of_nat,
      Nat.factorization_def y hq']
    simp
  rw [Finset.prod_congr rfl (fun q _ => key ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩),
    Finset.prod_attach y.primeFactors (fun q => (((q : ℝ) ^ (y.factorization q))⁻¹)),
    Finset.prod_inv_distrib]
  congr 1
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hy]
  push_cast; rfl

lemma eq_prime_of_ne_infty {v : Place} (hv : v ≠ Place.infty) : ∃ q, v = Place.prime q := by
  cases v with
  | infty => exact absurd rfl hv
  | prime q => exact ⟨q, rfl⟩

/-- The product formula for a positive integer `y`, over any finite set of places containing
`∞` and the primes dividing `y`. -/
lemma prod_absv_nat_eq_one {y : ℕ} (hy : y ≠ 0) {T : Finset Place} (hinf : Place.infty ∈ T)
    (hT : primesPl y ⊆ T) : ∏ v ∈ T, absv v (y : ℚ) = 1 := by
  have hsub : insert Place.infty (primesPl y) ⊆ T := Finset.insert_subset hinf hT
  rw [← Finset.prod_sdiff hsub, Finset.prod_insert (infty_not_mem_primesPl y),
    prod_primesPl_absv hy, absv_infty_nat, mul_inv_cancel₀ (by exact_mod_cast hy), mul_one]
  apply Finset.prod_eq_one
  intro v hv
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hv
  obtain ⟨q, rfl⟩ := eq_prime_of_ne_infty hv.2.1
  exact absv_prime_nat_eq_one q (fun h => hv.2.2 ((mem_primesPl hy q).2 h))

lemma prod_absv_nat_le {y : ℕ} {T : Finset Place} (hinf : Place.infty ∈ T) :
    ∏ v ∈ T, absv v (y : ℚ) ≤ y := by
  rw [← Finset.mul_prod_erase T _ hinf, absv_infty_nat]
  calc (y : ℝ) * ∏ v ∈ T.erase Place.infty, absv v (y : ℚ) ≤ y * 1 := by
        gcongr
        apply Finset.prod_le_one₀ (fun v _ => absv_nonneg _ _)
        intro v hv
        obtain ⟨q, rfl⟩ := eq_prime_of_ne_infty (Finset.ne_of_mem_erase hv)
        exact absv_prime_nat_le_one q y
    _ = y := mul_one _

/-! ## Norms and heights of positive integer vectors -/

lemma le_vnorm {n : ℕ} (v : Place) (x : Fin n → ℚ) (i : Fin n) : absv v (x i) ≤ vnorm v x :=
  le_ciSup (f := fun i => absv v (x i)) (Set.finite_range _).bddAbove i

lemma vnorm_le {n : ℕ} [Nonempty (Fin n)] {v : Place} {x : Fin n → ℚ} {c : ℝ}
    (h : ∀ i, absv v (x i) ≤ c) : vnorm v x ≤ c := ciSup_le h

lemma vnorm_nonneg {n : ℕ} [Nonempty (Fin n)] (v : Place) (x : Fin n → ℚ) : 0 ≤ vnorm v x :=
  (absv_nonneg v _).trans (le_vnorm v x (Classical.arbitrary _))

lemma vnorm_prime_le_one {n : ℕ} [Nonempty (Fin n)] (q : Nat.Primes) (y : Fin n → ℕ) :
    vnorm (.prime q) (fun i => (y i : ℚ)) ≤ 1 :=
  vnorm_le (fun i => absv_prime_nat_le_one q (y i))

lemma vnorm_prime_eq_one {n : ℕ} [Nonempty (Fin n)] (q : Nat.Primes) (y : Fin n → ℕ) (i0 : Fin n)
    (h : ¬ (q : ℕ) ∣ y i0) : vnorm (.prime q) (fun i => (y i : ℚ)) = 1 :=
  le_antisymm (vnorm_prime_le_one q y)
    ((absv_prime_nat_eq_one q h).symm.le.trans (le_vnorm _ (fun i => (y i : ℚ)) i0))

lemma height_eq_prod {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℕ) (i0 : Fin n) (hy0 : y i0 ≠ 0)
    {T : Finset Place} (hinf : Place.infty ∈ T) (hT : primesPl (y i0) ⊆ T) :
    height (fun i => (y i : ℚ)) = ∏ v ∈ T, vnorm v (fun i => (y i : ℚ)) := by
  unfold height
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hvT
  apply hv
  obtain ⟨q, rfl⟩ := eq_prime_of_ne_infty (v := v) (by rintro rfl; exact hvT hinf)
  exact vnorm_prime_eq_one q y i0 (fun h => hvT (hT ((mem_primesPl hy0 q).2 h)))

lemma height_le_prod {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℕ) (i0 : Fin n) (hy0 : y i0 ≠ 0)
    {T : Finset Place} (hinf : Place.infty ∈ T) :
    height (fun i => (y i : ℚ)) ≤ ∏ v ∈ T, vnorm v (fun i => (y i : ℚ)) := by
  rw [height_eq_prod y i0 hy0 (T := T ∪ primesPl (y i0)) (Finset.mem_union_left _ hinf)
    Finset.subset_union_right, ← Finset.prod_sdiff (Finset.subset_union_left (s₂ := primesPl (y i0)))]
  calc (∏ v ∈ (T ∪ primesPl (y i0)) \ T, vnorm v (fun i => (y i : ℚ))) *
        ∏ v ∈ T, vnorm v (fun i => (y i : ℚ))
      ≤ 1 * ∏ v ∈ T, vnorm v (fun i => (y i : ℚ)) := by
        gcongr
        · exact Finset.prod_nonneg (fun v _ => vnorm_nonneg v _)
        · apply Finset.prod_le_one₀ (fun v _ => vnorm_nonneg v _)
          intro v hv
          obtain ⟨q, rfl⟩ := eq_prime_of_ne_infty (v := v)
            (by rintro rfl; exact (Finset.mem_sdiff.1 hv).2 hinf)
          exact vnorm_prime_le_one q y
    _ = _ := one_mul _

lemma height_ge {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℕ) (i0 i1 : Fin n) (hy0 : y i0 ≠ 0) :
    (y i1 : ℝ) / y i0 ≤ height (fun i => (y i : ℚ)) := by
  rw [height_eq_prod y i0 hy0 (T := insert Place.infty (primesPl (y i0)))
    (Finset.mem_insert_self _ _) (Finset.subset_insert _ _),
    Finset.prod_insert (infty_not_mem_primesPl _), div_eq_mul_inv, ← prod_primesPl_absv hy0]
  have h1 := (absv_infty_nat (y i1)).symm.le.trans (le_vnorm _ (fun i => (y i : ℚ)) i1)
  exact mul_le_mul h1
    (Finset.prod_le_prod₀ (fun v _ => absv_nonneg _ _)
      (fun v _ => le_vnorm v (fun i => (y i : ℚ)) i0))
    (Finset.prod_nonneg (fun v _ => absv_nonneg _ _)) ((Nat.cast_nonneg _).trans h1)

/-! ## Digits and truncations -/

lemma length_filter_range (l : List ℕ) :
    ((List.range l.length).filter (fun i => l.getD i 0 ≠ 0)).length = l.countP (fun d => d ≠ 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.countP_cons, ← ih]
    by_cases ha : a = 0
    · simp [ha, Function.comp_def]
    · simp [ha, Function.comp_def]

lemma length_digitPositions (b N : ℕ) : (digitPositions b N).length = nzDigits b N :=
  length_filter_range _

lemma digitPositions_pairwise (b N : ℕ) : (digitPositions b N).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma kpos_eq (b N i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ nzDigits b N) :
    kpos b N i = (digitPositions b N)[i - 1]'(by rw [length_digitPositions]; omega) := by
  unfold kpos
  rw [List.getD_eq_getElem]

lemma kpos_lt {b N i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) (hj : j ≤ nzDigits b N) :
    kpos b N i < kpos b N j := by
  rw [kpos_eq b N i h1 (by omega), kpos_eq b N j (by omega) hj]
  exact List.pairwise_iff_getElem.1 (digitPositions_pairwise b N) _ _ _ _ (by omega)

lemma kpos_le {b N i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ nzDigits b N) :
    kpos b N i ≤ kpos b N j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (kpos_lt h1 h hj).le
  · exact le_rfl

lemma dig_pos {b N i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ nzDigits b N) : 0 < dig b N i := by
  have hmem : kpos b N i ∈ digitPositions b N := by
    rw [kpos_eq b N i h1 hi]; exact List.getElem_mem _
  unfold digitPositions at hmem
  have := (List.mem_filter.1 hmem).2
  unfold dig
  simp only [ne_eq, decide_eq_true_eq] at this
  omega

lemma dig_lt {b : ℕ} (hb : 2 ≤ b) (N i : ℕ) : dig b N i < b := by
  unfold dig
  rw [List.getD_eq_getElem?_getD]
  rcases h : (Nat.digits b N)[kpos b N i]? with _ | d
  · simp; omega
  · simp only [Option.getD_some]
    exact Nat.digits_lt_base (by omega) (List.mem_of_getElem? h)

lemma trunc_zero (b N : ℕ) : trunc b N 0 = 0 := by simp [trunc]

lemma trunc_succ (b N i : ℕ) :
    trunc b N (i + 1) = trunc b N i + dig b N (i + 1) * b ^ kpos b N (i + 1) := by
  unfold trunc
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma trunc_lt {b N : ℕ} (hb : 2 ≤ b) :
    ∀ i, 1 ≤ i → i ≤ nzDigits b N → trunc b N i < b ^ kappa b N i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    have hprev : trunc b N i < b ^ kpos b N (i + 1) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [trunc_zero]; positivity
      · calc trunc b N i < b ^ kappa b N i := ih hi0 (by omega)
          _ ≤ b ^ kpos b N (i + 1) :=
            Nat.pow_le_pow_right (by omega) (kpos_lt hi0 (by omega) hi)
    have hd := dig_lt hb N (i + 1)
    rw [trunc_succ, kappa, pow_succ]
    calc trunc b N i + dig b N (i + 1) * b ^ kpos b N (i + 1)
        < b ^ kpos b N (i + 1) + dig b N (i + 1) * b ^ kpos b N (i + 1) := by omega
      _ = (dig b N (i + 1) + 1) * b ^ kpos b N (i + 1) := by ring
      _ ≤ b * b ^ kpos b N (i + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ kpos b N (i + 1) * b := mul_comm _ _

lemma trunc_pos {b N i : ℕ} (hb : 2 ≤ b) (h1 : 1 ≤ i) (hi : i ≤ nzDigits b N) :
    0 < trunc b N i := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [trunc_succ]
  have := dig_pos h1 hi
  have : 0 < b ^ kpos b N (i + 1) := by positivity
  positivity

lemma trunc_add (b N s : ℕ) : ∀ r : ℕ,
    trunc b N s + ∑ i : Fin r, dig b N (s + 1 + i) * b ^ kpos b N (s + 1 + i) = trunc b N (s + r)
  | 0 => by simp
  | r + 1 => by
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [trunc_add b N s r, show s + (r + 1) = (s + r) + 1 by ring, trunc_succ, show s + 1 + r = s + r + 1 by ring]

lemma tIndex_le (b p N : ℕ) : tIndex b p N ≤ nzDigits b N := by
  unfold tIndex
  split_ifs with h
  · exact (Nat.find_spec h).2.1.le
  · exact le_rfl

/-! ## The linear forms -/

lemma evalForm_some {n : ℕ} (i : Fin n) (x : Fin n → ℚ) : evalForm (some i) x = x i := by
  simp [evalForm, formVec, Pi.single_apply]

lemma evalForm_none {n : ℕ} (x : Fin n → ℚ) : evalForm none x = ∑ i, x i := by
  simp [evalForm, formVec]

lemma ourForms_succ (p r : ℕ) (v : Place) (i : Fin r) :
    ourForms p (r + 1) v i.succ = some i.succ := by
  cases v with
  | infty => rfl
  | prime q => simp [ourForms]

/-- The product `Π` of Lemma 8 (ii): bounded by `c · y₀ · b^r` when `|∑ y|_p ≤ c` and the
coordinates after the first are digits times powers of `b`. -/
lemma prod_forms_le {b p r : ℕ} (hb : b ≠ 0) (hp : p.Prime) {S : Finset Place}
    (hinf : Place.infty ∈ S) (hpS : Place.prime ⟨p, hp⟩ ∈ S) (hbS : primesPl b ⊆ S)
    (y : Fin (r + 1) → ℕ)
    (hdig : ∀ i : Fin r, ∃ d k : ℕ, d ≤ b ∧ y i.succ = d * b ^ k) {c : ℝ}
    (hc : absv (Place.prime ⟨p, hp⟩) (∑ i, (y i : ℚ)) ≤ c) :
    ∏ v ∈ S, ∏ i, absv v (evalForm (ourForms p (r + 1) v i) (fun i => (y i : ℚ)))
      ≤ c * y 0 * (b : ℝ) ^ r := by
  set x : Fin (r + 1) → ℚ := fun i => (y i : ℚ) with hx
  simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib, ourForms_succ, evalForm_some]
  rw [Finset.prod_comm]
  have hc0 : 0 ≤ c := (absv_nonneg _ _).trans hc
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun i _ => Finset.prod_nonneg
    (fun v _ => absv_nonneg _ _))) (mul_nonneg hc0 (Nat.cast_nonneg _))
  · -- the first form at each place
    rw [← Finset.mul_prod_erase S _ hpS]
    have h1 : ourForms p (r + 1) (Place.prime ⟨p, hp⟩) 0 = none := by simp [ourForms]
    rw [h1, evalForm_none]
    apply mul_le_mul hc _ (Finset.prod_nonneg (fun v _ => absv_nonneg _ _)) hc0
    calc ∏ v ∈ S.erase (Place.prime ⟨p, hp⟩), absv v (evalForm (ourForms p (r + 1) v 0) x)
        = ∏ v ∈ S.erase (Place.prime ⟨p, hp⟩), absv v (y 0 : ℚ) := by
          apply Finset.prod_congr rfl
          intro v hv
          have hv' := Finset.ne_of_mem_erase hv
          have : ourForms p (r + 1) v 0 = some 0 := by
            cases v with
            | infty => rfl
            | prime q =>
              have : (q : ℕ) ≠ p := fun h => hv' (by congr 1; exact Subtype.ext h)
              simp [ourForms, this]
          rw [this, evalForm_some]
      _ ≤ y 0 := prod_absv_nat_le (Finset.mem_erase.2 ⟨by simp, hinf⟩)
  · -- the coordinates `x_i`, `i ≥ 2`
    have : (b : ℝ) ^ r = ∏ _i : Fin r, (b : ℝ) := by simp
    rw [this]
    apply Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun v _ => absv_nonneg _ _))
    intro i _
    obtain ⟨d, k, hd, hyi⟩ := hdig i
    have hcast : x i.succ = (d : ℚ) * ((b ^ k : ℕ) : ℚ) := by
      simp only [hx, hyi]; push_cast; ring
    rw [hcast]
    simp_rw [absv_mul]
    rw [Finset.prod_mul_distrib, prod_absv_nat_eq_one (pow_ne_zero _ hb) hinf, mul_one]
    · exact (prod_absv_nat_le hinf).trans (by exact_mod_cast hd)
    · intro v hv
      obtain ⟨q, rfl⟩ := eq_prime_of_ne_infty (v := v)
        (by rintro rfl; exact infty_not_mem_primesPl _ hv)
      rw [mem_primesPl (pow_ne_zero _ hb)] at hv
      exact hbS ((mem_primesPl hb q).2 (q.2.dvd_of_dvd_pow hv))

/-! ## The constant `λ` -/

lemma pe_facts {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    2 ≤ p ^ padicValNat p b ∧ p ^ padicValNat p b ≤ b := by
  have := Fact.mk hp
  have he : 1 ≤ padicValNat p b := one_le_padicValNat_of_dvd (by omega) hpb
  refine ⟨?_, Nat.le_of_dvd (by omega) pow_padicValNat_dvd⟩
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ padicValNat p b := Nat.pow_le_pow_right hp.pos he

lemma log_pe_pos {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    0 < Real.log ((p : ℝ) ^ padicValNat p b) := by
  have h := (pe_facts hb hp hpb).1
  apply Real.log_pos
  exact_mod_cast (show 1 < p ^ padicValNat p b by omega)

lemma log_b_pos {b : ℕ} (hb : 2 ≤ b) : 0 < Real.log b :=
  Real.log_pos (by exact_mod_cast (show 1 < b by omega))

lemma one_le_lam {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) : 1 ≤ lam b p := by
  unfold lam
  rw [one_le_div (log_pe_pos hb hp hpb)]
  apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
  exact_mod_cast (pe_facts hb hp hpb).2

lemma log_pe_eq {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) :
    Real.log ((p : ℝ) ^ padicValNat p b) = Real.log b / lam b p := by
  unfold lam
  have := log_pe_pos hb hp hpb
  have := log_b_pos hb
  field_simp

/-! ## The vector `x^{(j)}` -/

/-- `x^{(j)}` as a vector of natural numbers. -/
def yvec (b N n j : ℕ) : Fin n → ℕ := fun i =>
  if i.val = 0 then trunc b N (j - n + 1)
  else dig b N (j - n + 1 + i.val) * b ^ kpos b N (j - n + 1 + i.val)

lemma xvec_eq (b N n j : ℕ) : xvec b N n j = fun i => (yvec b N n j i : ℚ) := by
  funext i
  simp only [xvec, yvec]
  split_ifs <;> simp

lemma sum_yvec (b N r j : ℕ) (hj : r + 1 ≤ j) :
    ∑ i, yvec b N (r + 1) j i = trunc b N j := by
  rw [Fin.sum_univ_succ]
  simp only [yvec, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
  have := trunc_add b N (j - (r + 1) + 1) r
  rw [show j - (r + 1) + 1 + r = j by omega] at this
  rw [← this]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show j - (r + 1) + 1 + (i.val + 1) = j - (r + 1) + 1 + 1 + i.val by ring]

/-! ## Lemma 8 -/

/-- The computation of Lemma 8 (ii), from the facts established in `lemma_8_aux`. -/
lemma lemma_8_ii_core
    (h4 : ∀ {b p N : ℕ}, Hyp b p N →
      (∀ j, 1 ≤ j → j < tIndex b p N →
        padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
        (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
        lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
      (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b)
    {b p N r j : ℕ} (h : Hyp b p N) (hn : 2 ≤ r + 1) (hjt : j < tIndex b p N) (hnj : r + 1 ≤ j)
    (hlam : 1 ≤ lam b p)
    (hksn : 2 * lam b p * ((kappa b N (j - (r + 1) + 1) : ℝ) + ((r + 1 : ℕ) : ℝ)) ≤ kappa b N j)
    {y : Fin (r + 1) → ℕ} (hy : y = yvec b N (r + 1) j) (hy0 : y 0 = trunc b N (j - (r + 1) + 1))
    (hypos : ∀ i, 0 < y i)
    (htrs : trunc b N (j - (r + 1) + 1) < b ^ kappa b N (j - (r + 1) + 1))
    (hlower : (b : ℝ) ^ ((kappa b N j : ℝ) / 2) < height (fun i => (y i : ℚ)))
    (hupper : height (fun i => (y i : ℚ)) < (b : ℝ) ^ (kappa b N j : ℝ)) :
    ∑ v ∈ Splaces b, ∑ i : Fin (r + 1),
        Real.log (absv v (evalForm (ourForms p (r + 1) v i) (fun i => (y i : ℚ))) /
          vnorm v (fun i => (y i : ℚ)))
      ≤ -(((r + 1 : ℕ) : ℝ) + eps b p) * Real.log (height (fun i => (y i : ℚ))) := by
  have hb := h.two_le
  have hp := h.prime
  have hpb := h.dvd
  have htm := tIndex_le b p N
  have hjm : j + 1 ≤ nzDigits b N := by omega
  set s := j - (r + 1) + 1 with hs
  set x : Fin (r + 1) → ℚ := fun i => (y i : ℚ) with hx
  set H := height x with hH
  set L := Real.log b with hL
  set lm := lam b p with hlm
  have : Nonempty (Fin (r + 1)) := ⟨0⟩
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbR0 : (0 : ℝ) < b := by linarith
  have hL0 : 0 < L := log_b_pos hb
  have hH1 : 1 < H := lt_of_le_of_lt (Real.one_le_rpow hbR.le (by positivity)) hlower
  have hHpos : 0 < H := by linarith
  have hxne : ∀ i, x i ≠ 0 := fun i => by simp only [hx]; exact_mod_cast (hypos i).ne'
  have hsum : (∑ i, x i) = (trunc b N j : ℚ) := by
    simp only [hx]; rw [← Nat.cast_sum, hy, sum_yvec b N r j hnj]
  have htrj := trunc_pos (N := N) hb (show 1 ≤ j by omega) (by omega)
  have hA : ∀ v i, 0 < absv v (evalForm (ourForms p (r + 1) v i) x) := by
    intro v i
    apply absv_pos
    rcases ourForms p (r + 1) v i with _ | k
    · rw [evalForm_none, hsum]; exact_mod_cast htrj.ne'
    · rw [evalForm_some]; exact hxne k
  have hV : ∀ v, 0 < vnorm v x := fun v => (absv_pos v (hxne 0)).trans_le (le_vnorm v x 0)
  -- split the logarithms
  have hlogdiv : ∀ v i, Real.log (absv v (evalForm (ourForms p (r + 1) v i) x) / vnorm v x) =
      Real.log (absv v (evalForm (ourForms p (r + 1) v i) x)) - Real.log (vnorm v x) :=
    fun v i => Real.log_div (hA v i).ne' (hV v).ne'
  simp only [hlogdiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  -- the numerators
  set Pi := ∏ v ∈ Splaces b, ∏ i, absv v (evalForm (ourForms p (r + 1) v i) x) with hPi
  have hPipos : 0 < Pi := Finset.prod_pos (fun v _ => Finset.prod_pos (fun i _ => hA v i))
  have hlogPi : ∑ v ∈ Splaces b, ∑ i, Real.log (absv v (evalForm (ourForms p (r + 1) v i) x)) =
      Real.log Pi := by
    rw [hPi, Real.log_prod (fun v _ => (Finset.prod_pos (fun i _ => hA v i)).ne')]
    apply Finset.sum_congr rfl
    intro v _
    rw [Real.log_prod (fun i _ => (hA v i).ne')]
  rw [hlogPi]
  -- the `p`-adic size of `N_j`
  set e := padicValNat p b with he
  set pe : ℝ := (p : ℝ) ^ e with hpe
  have hpe0 : 0 < pe := pow_pos (by exact_mod_cast hp.pos) _
  have hval := ((h4 h).1 j (by omega) hjt).1
  have hkk := kpos_lt (b := b) (N := N) (i := j) (j := j + 1) (by omega) (by omega) hjm
  have hdvd : p ^ (e * kappa b N j) ∣ trunc b N j := by
    have := Fact.mk hp
    exact (pow_dvd_pow p (Nat.mul_le_mul_left e hkk)).trans
      ((pow_dvd_pow p hval).trans pow_padicValNat_dvd)
  have hc : absv (Place.prime ⟨p, hp⟩) (∑ i, x i) ≤ (pe ^ kappa b N j)⁻¹ := by
    have := Fact.mk hp
    rw [hsum, absv_prime_mk]
    have h1 := (padicNorm.dvd_iff_norm_le (p := p) (n := e * kappa b N j)
      (z := (trunc b N j : ℤ))).1 (by exact_mod_cast hdvd)
    have h2 : ((padicNorm p ((trunc b N j : ℤ) : ℚ) : ℚ) : ℝ) ≤
        (((p : ℚ) ^ (-((e * kappa b N j : ℕ) : ℤ)) : ℚ) : ℝ) := by exact_mod_cast h1
    simp only [Int.cast_natCast] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hpe]; push_cast
    rw [zpow_neg, show ((e : ℤ) * (kappa b N j : ℤ)) = ((e * kappa b N j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]
  have hPile : Pi ≤ (pe ^ kappa b N j)⁻¹ * y 0 * (b : ℝ) ^ r :=
    prod_forms_le (b := b) (p := p) (r := r) (S := Splaces b) (by omega) hp
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ((mem_primesPl (by omega) _).2 hpb))
    (Finset.subset_insert _ _) y (fun i => ⟨dig b N (s + (i.val + 1)), kpos b N (s + (i.val + 1)),
      (dig_lt hb N _).le, by simp [hy, yvec, hs]⟩) hc
  have hlogPile : Real.log Pi ≤ -(kappa b N j * (L / lm)) + Real.log (y 0) + r * L := by
    have hy0R : (0 : ℝ) < y 0 := by exact_mod_cast hypos 0
    calc Real.log Pi ≤ Real.log ((pe ^ kappa b N j)⁻¹ * y 0 * (b : ℝ) ^ r) :=
          Real.log_le_log hPipos hPile
      _ = -(kappa b N j * (L / lm)) + Real.log (y 0) + r * L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_inv, Real.log_pow, hpe, log_pe_eq hb hp hpb, Real.log_pow]
  have htrs0 : 0 < trunc b N s := trunc_pos hb (show 1 ≤ s by omega) (by omega)
  have hlogy0 : Real.log (y 0) < kappa b N s * L := by
    rw [hL, ← Real.log_pow, hy0]
    apply Real.log_lt_log (by exact_mod_cast htrs0)
    exact_mod_cast htrs
  -- the denominators
  have hden : Real.log H ≤ ∑ v ∈ Splaces b, Real.log (vnorm v x) := by
    rw [← Real.log_prod (fun v _ => (hV v).ne')]
    exact Real.log_le_log hHpos (height_le_prod y 0 (hypos 0).ne' (Finset.mem_insert_self _ _))
  have hlogH : Real.log H < kappa b N j * L := by
    have := Real.log_lt_log hHpos hupper
    rwa [Real.log_rpow hbR0] at this
  -- the arithmetic
  have hlm0 : 0 < lm := by linarith
  have hu : ((kappa b N s : ℝ) + r) * L ≤ kappa b N j * L / lm / 2 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hlm0]
    push_cast at hksn
    nlinarith
  have heps : eps b p = 1 / (2 * lm) := rfl
  have hepsL : eps b p * (kappa b N j * L) = kappa b N j * L / lm / 2 := by
    rw [heps]; field_simp
  have heps0 : 0 < eps b p := by rw [heps]; positivity
  have h3 : eps b p * Real.log H ≤ eps b p * (kappa b N j * L) :=
    mul_le_mul_of_nonneg_left hlogH.le heps0.le
  have h5 : ((r + 1 : ℕ) : ℝ) * Real.log H ≤
      ((r + 1 : ℕ) : ℝ) * ∑ v ∈ Splaces b, Real.log (vnorm v x) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have h6 : kappa b N j * (L / lm) = kappa b N j * L / lm := by ring
  have h7 : ((kappa b N s : ℝ) + r) * L = kappa b N s * L + r * L := by ring
  nlinarith

/-- **Lemma 8**, with Lemma 4 taken as the hypothesis `h4` (the statement of
`SparseValuations.lemma_4`). -/
theorem lemma_8_aux
    (h4 : ∀ {b p N : ℕ}, Hyp b p N →
      (∀ j, 1 ≤ j → j < tIndex b p N →
        padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
        (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
        lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
      (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b)
    {b p N n j : ℕ} (h : Hyp b p N) (hn : 2 ≤ n) (hj : IsGood b p N n j) :
    (b : ℝ) ^ ((kappa b N j : ℝ) / 2) < height (xvec b N n j) ∧
    height (xvec b N n j) < (b : ℝ) ^ (kappa b N j : ℝ) ∧
    ∑ v ∈ Splaces b, ∑ i : Fin n,
        Real.log (absv v (evalForm (ourForms p n v i) (xvec b N n j)) / vnorm v (xvec b N n j))
      ≤ -((n : ℝ) + eps b p) * Real.log (height (xvec b N n j)) := by
  obtain ⟨hnj, hjt, hgood⟩ := hj
  have hb := h.two_le
  have hp := h.prime
  have hpb := h.dvd
  have htm := tIndex_le b p N
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  set s := j - (r + 1) + 1 with hs
  set m := nzDigits b N with hm
  have hs1 : 1 ≤ s := by omega
  have hsj : s < j := by omega
  have hjm : j + 1 ≤ m := by omega
  have hlam := one_le_lam hb hp hpb
  set lm := lam b p with hlm
  -- consequences of the goodness condition
  have hks : 4 * (kappa b N s : ℝ) ≤ kappa b N j := by
    have := le_max_left ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)
    have := mul_le_mul_of_nonneg_right hlam (show (0 : ℝ) ≤ 4 * max ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ) by positivity)
    nlinarith
  have hkn : 4 * ((r + 1 : ℕ) : ℝ) ≤ kappa b N j := by
    have := le_max_right ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)
    have := mul_le_mul_of_nonneg_right hlam (show (0 : ℝ) ≤ 4 * max ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ) by positivity)
    nlinarith
  have hksn : 2 * lm * ((kappa b N s : ℝ) + ((r + 1 : ℕ) : ℝ)) ≤ kappa b N j := by
    have h1 := le_max_left ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)
    have h2 := le_max_right ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)
    have : 2 * lm * ((kappa b N s : ℝ) + ((r + 1 : ℕ) : ℝ)) ≤
        4 * lm * max ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ) := by
      have : (kappa b N s : ℝ) + ((r + 1 : ℕ) : ℝ) ≤ 2 * max ((kappa b N s : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ) := by
        linarith
      nlinarith
    linarith
  -- the vector
  set y := yvec b N (r + 1) j with hy
  rw [xvec_eq]
  have : Nonempty (Fin (r + 1)) := ⟨0⟩
  have hy0 : y 0 = trunc b N s := by simp [hy, yvec, hs]
  have hlast : y (Fin.last r) = dig b N j * b ^ kpos b N j := by
    simp only [hy, yvec, Fin.val_last]
    split_ifs with h0
    · omega
    · rw [show j - (r + 1) + 1 + r = j by omega]
  have htrs := trunc_lt (N := N) hb s hs1 (by omega)
  have htrs0 := trunc_pos hb hs1 (show s ≤ m by omega)
  have hy0pos : y 0 ≠ 0 := by rw [hy0]; omega
  have hypos : ∀ i, 0 < y i := by
    intro i
    simp only [hy, yvec]
    split_ifs with h0
    · exact htrs0
    · have := dig_pos (b := b) (N := N) (i := j - (r + 1) + 1 + i.val) (by omega) (by omega)
      have : 0 < b ^ kpos b N (j - (r + 1) + 1 + i.val) := by positivity
      positivity
  have hylt : ∀ i, y i < b ^ kappa b N j := by
    intro i
    simp only [hy, yvec]
    split_ifs with h0
    · exact htrs.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.succ_le_succ (kpos_le hs1 hsj.le (by omega))))
    · have hd := dig_lt hb N (j - (r + 1) + 1 + i.val)
      have hk := kpos_le (b := b) (N := N) (i := j - (r + 1) + 1 + i.val) (j := j)
        (by omega) (by omega) (by omega)
      calc dig b N (j - (r + 1) + 1 + i.val) * b ^ kpos b N (j - (r + 1) + 1 + i.val)
          < b * b ^ kpos b N (j - (r + 1) + 1 + i.val) :=
            Nat.mul_lt_mul_of_pos_right hd (by positivity)
        _ = b ^ (kpos b N (j - (r + 1) + 1 + i.val) + 1) := by ring
        _ ≤ b ^ kappa b N j := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hk)
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbR0 : (0 : ℝ) < b := by linarith
  -- (i), upper bound
  have hupper : height (fun i => (y i : ℚ)) < (b : ℝ) ^ (kappa b N j : ℝ) := by
    have h1 := height_le_prod y 0 hy0pos (T := {Place.infty}) (Finset.mem_singleton_self _)
    rw [Finset.prod_singleton] at h1
    obtain ⟨i1, hi1⟩ := exists_eq_ciSup_of_finite (f := fun i => absv Place.infty (y i : ℚ))
    have h2 : vnorm Place.infty (fun i => (y i : ℚ)) = y i1 := by
      rw [vnorm, ← hi1, absv_infty_nat]
    rw [Real.rpow_natCast]
    calc height (fun i => (y i : ℚ)) ≤ y i1 := h1.trans h2.le
      _ < ((b ^ kappa b N j : ℕ) : ℝ) := by exact_mod_cast hylt i1
      _ = (b : ℝ) ^ kappa b N j := by push_cast; ring
  -- (i), lower bound
  have hkj : (kappa b N j : ℝ) = kpos b N j + 1 := by simp [kappa]
  have hlower : (b : ℝ) ^ ((kappa b N j : ℝ) / 2) < height (fun i => (y i : ℚ)) := by
    have hge := height_ge y 0 (Fin.last r) hy0pos
    rw [hlast, hy0] at hge
    have hdj := dig_pos (b := b) (N := N) (i := j) (by omega) (by omega)
    have hexp : (kappa b N j : ℝ) / 2 ≤ (kpos b N j : ℝ) - (kappa b N s : ℝ) := by
      have : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    calc (b : ℝ) ^ ((kappa b N j : ℝ) / 2) ≤ (b : ℝ) ^ ((kpos b N j : ℝ) - (kappa b N s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbR.le hexp
      _ = (b : ℝ) ^ kpos b N j / (b : ℝ) ^ kappa b N s := by
          rw [Real.rpow_sub hbR0, Real.rpow_natCast, Real.rpow_natCast]
      _ < (b : ℝ) ^ kpos b N j / (trunc b N s : ℝ) := by
          apply div_lt_div_of_pos_left (by positivity) (by exact_mod_cast htrs0)
          exact_mod_cast htrs
      _ ≤ ((dig b N j * b ^ kpos b N j : ℕ) : ℝ) / (trunc b N s : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          push_cast
          have : (1 : ℝ) ≤ dig b N j := by exact_mod_cast hdj
          nlinarith [show (0 : ℝ) < (b : ℝ) ^ kpos b N j by positivity]
      _ ≤ _ := hge
  refine ⟨hlower, hupper, ?_⟩
  exact lemma_8_ii_core h4 h hn hjt hnj hlam hksn hy hy0 hypos htrs hlower hupper

/-! ## Lemma 9 -/

lemma yvec_pos {b p N n j : ℕ} (h : Hyp b p N) (hn : 2 ≤ n) (hj : IsGood b p N n j) :
    ∀ i, 0 < yvec b N n j i := by
  obtain ⟨hnj, hjt, -⟩ := hj
  have hb := h.two_le
  have htm := tIndex_le b p N
  intro i
  simp only [yvec]
  split_ifs with h0
  · exact trunc_pos hb (by omega) (by omega)
  · have := dig_pos (b := b) (N := N) (i := j - n + 1 + i.val) (by omega) (by omega)
    have : 0 < b ^ kpos b N (j - n + 1 + i.val) := by positivity
    positivity

/-- `|L(x)|_v ≤ ‖x‖_v` for the forms of Section 4 (the ultrametric inequality for the sum form). -/
lemma absv_form_le_vnorm {n : ℕ} [Nonempty (Fin n)] (p : ℕ) (v : Place) (i : Fin n)
    (x : Fin n → ℚ) : absv v (evalForm (ourForms p n v i) x) ≤ vnorm v x := by
  cases v with
  | infty => rw [show ourForms p n Place.infty i = some i from rfl, evalForm_some]; exact le_vnorm _ x i
  | prime q =>
    rcases ourForms p n (.prime q) i with _ | k
    · rw [evalForm_none]
      obtain ⟨i1, hi1⟩ := exists_eq_ciSup_of_finite (f := fun i => absv (.prime q) (x i))
      have hv : vnorm (.prime q) x = absv (.prime q) (x i1) := hi1.symm
      rw [hv, absv_prime, absv_prime]
      have := Fact.mk q.2
      have hle : padicNorm q (∑ i, x i) ≤ padicNorm q (x i1) := by
        apply padicNorm.sum_le Finset.univ_nonempty
        intro i _
        have := le_vnorm (.prime q) x i
        rw [hv, absv_prime, absv_prime] at this
        exact_mod_cast this
      exact_mod_cast hle
    · rw [evalForm_some]; exact le_vnorm _ x k

/-- **Lemma 9**, with Lemma 4 taken as the hypothesis `h4` (it enters through Lemma 8,
`lemma_8_aux`). -/
theorem lemma_9_aux
    (h4 : ∀ {b p N : ℕ}, Hyp b p N →
      (∀ j, 1 ≤ j → j < tIndex b p N →
        padicValNat p b * kpos b N (j + 1) ≤ padicValNat p (trunc b N j) ∧
        (kappa b N (j + 1) : ℝ) < lam b p * kappa b N j + 1 ∧
        lam b p * kappa b N j + 1 ≤ (lam b p + 1) * kappa b N j) ∧
      (padicValNat p N : ℝ) < kappa b N (tIndex b p N) * Real.logb p b)
    (b p n : ℕ) (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ∣ b) (hn : 2 ≤ n) :
    ∃ D : Finset (Place → Fin n → ℝ),
      (D.card : ℝ) ≤ (7 * lam b p * sigma b * (n : ℝ) ^ 2) ^ (n * sigma b) ∧
      (∀ d ∈ D, (∀ v ∈ Splaces b, ∀ i, d v i ≤ 0) ∧
        ∑ v ∈ Splaces b, ∑ i, d v i = -(n : ℝ) - eps b p / 2) ∧
      ∀ N : ℕ, 0 < N → ¬ b ∣ N → ∀ j, IsGood b p N n j →
        ∃ d ∈ D, SolvesSystem (Splaces b) (ourForms p n) d (xvec b N n j) := by
  classical
  set S := Splaces b with hS
  have hσ : sigma b = S.card := rfl
  have hlam := one_le_lam hb hp hpb
  set lm := lam b p with hlm
  set ε := eps b p with hε
  have hε' : ε = 1 / (2 * lm) := rfl
  have hε0 : 0 < ε := by rw [hε']; positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ1 : (1 : ℝ) ≤ sigma b := by
    rw [hσ]; exact_mod_cast Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set γ : ℝ := ε / (2 * n * sigma b) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγle : γ ≤ ε / 4 := by
    rw [hγ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ 2 * n * sigma b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  set K := ⌊((n : ℝ) + 1) / γ⌋₊ with hK
  -- the grid tuples and their scalings
  let ext : ({v // v ∈ S} → Fin n → Fin (K + 1)) → Place → Fin n → ℝ := fun g v i =>
    if hv : v ∈ S then -((g ⟨v, hv⟩ i : ℕ) : ℝ) * γ else 0
  have hext0 : ∀ g v i, ext g v i ≤ 0 := by
    intro g v i
    simp only [ext]
    split_ifs
    · have : (0 : ℝ) ≤ ((g ⟨v, ‹_›⟩ i : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · exact le_rfl
  let T : ({v // v ∈ S} → Fin n → Fin (K + 1)) → ℝ := fun g => ∑ v ∈ S, ∑ i, ext g v i
  let F : ({v // v ∈ S} → Fin n → Fin (K + 1)) → Place → Fin n → ℝ := fun g v i =>
    ((n : ℝ) + ε / 2) / (-T g) * ext g v i
  refine ⟨(Finset.univ.filter (fun g => T g ≤ -(n : ℝ) - ε / 2)).image F, ?_, ?_, ?_⟩
  · -- the number of systems
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 7 * lm * sigma b * (n : ℝ) ^ 2 := by
      have hKle : (K : ℝ) ≤ ((n : ℝ) + 1) / γ := Nat.floor_le (by positivity)
      have hval : ((n : ℝ) + 1) / γ = 4 * lm * sigma b * n * (n + 1) := by
        rw [hγ, hε']; field_simp; ring
      rw [hval] at hKle
      push_cast
      have h1 : (1 : ℝ) ≤ lm * sigma b := by nlinarith
      nlinarith
    calc (((Finset.univ.filter (fun g => T g ≤ -(n : ℝ) - ε / 2)).image F).card : ℝ)
        ≤ (Finset.univ : Finset ({v // v ∈ S} → Fin n → Fin (K + 1))).card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ = ((K + 1 : ℕ) : ℝ) ^ (n * sigma b) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_coe, ← pow_mul, hσ]
          push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hK1 _
  · -- the shape of each system
    intro d hd
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hd
    have hT := (Finset.mem_filter.1 hg).2
    have hTneg : 0 < -T g := by linarith
    refine ⟨fun v _ i => ?_, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hext0 g v i)
    · simp only [F]
      rw [← Finset.sum_congr rfl (fun v _ => Finset.mul_sum _ _ _), ← Finset.mul_sum]
      change ((n : ℝ) + ε / 2) / (-T g) * T g = _
      have hT0 : T g ≠ 0 := (show T g < 0 by linarith).ne
      field_simp
      ring
  · -- every good `j` solves one of the systems
    intro N hN hbN j hj
    have h : Hyp b p N := ⟨hb, hp, hpb, hN, hbN⟩
    obtain ⟨hlow, -, hsum⟩ := lemma_8_aux h4 h hn hj
    set x := xvec b N n j with hx
    set H := height x with hH
    have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hκ : (0 : ℝ) < (kappa b N j : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (kappa b N j : ℝ) := by exact_mod_cast Nat.succ_pos _
      linarith
    have hH1 : 1 < H := lt_of_le_of_lt (Real.one_le_rpow hbR.le hκ.le) hlow
    have hHpos : 0 < H := by linarith
    have hlogH : 0 < Real.log H := Real.log_pos hH1
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hypos := yvec_pos h hn hj
    have hxne : ∀ i, x i ≠ 0 := fun i => by
      rw [hx, xvec_eq]
      show ((yvec b N n j i : ℕ) : ℚ) ≠ 0
      exact_mod_cast (hypos i).ne'
    -- the ratios and the actual exponents
    set ratio : Place → Fin n → ℝ := fun v i =>
      absv v (evalForm (ourForms p n v i) x) / vnorm v x with hratio
    have hV : ∀ v, 0 < vnorm v x := fun v => (absv_pos v (hxne ⟨0, by omega⟩)).trans_le
      (le_vnorm v x _)
    have hrpos : ∀ v i, 0 < ratio v i := by
      intro v i
      apply div_pos _ (hV v)
      apply absv_pos
      rcases ourForms p n v i with _ | k
      · rw [evalForm_none, hx, xvec_eq]
        have : (0 : ℚ) < ∑ i, (yvec b N n j i : ℚ) :=
          Finset.sum_pos (fun i _ => by exact_mod_cast hypos i) Finset.univ_nonempty
        exact this.ne'
      · rw [evalForm_some]; exact hxne k
    have hrle : ∀ v i, ratio v i ≤ 1 := fun v i =>
      (div_le_one (hV v)).2 (absv_form_le_vnorm p v i x)
    set a : Place → Fin n → ℝ := fun v i => Real.log (ratio v i) / Real.log H with ha
    have ha0 : ∀ v i, a v i ≤ 0 := fun v i =>
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hrpos v i).le (hrle v i)) hlogH.le
    have hasum : ∑ v ∈ S, ∑ i, a v i ≤ -(n : ℝ) - ε := by
      simp only [ha, ← Finset.sum_div]
      rw [div_le_iff₀ hlogH]
      linarith
    have hpow : ∀ v i, H ^ a v i = ratio v i := by
      intro v i
      rw [Real.rpow_def_of_pos hHpos, ha]
      simp only
      rw [mul_div_cancel₀ _ hlogH.ne', Real.exp_log (hrpos v i)]
    -- rounding to the grid
    let k : {v // v ∈ S} → Fin n → ℕ := fun v i => min ⌊-a v i / γ⌋₊ K
    let g : {v // v ∈ S} → Fin n → Fin (K + 1) := fun v i =>
      ⟨k v i, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hext : ∀ v (hv : v ∈ S) i, ext g v i = -(k ⟨v, hv⟩ i : ℝ) * γ := by
      intro v hv i
      simp only [ext, hv, dite_true]
      rfl
    have hak : ∀ v (hv : v ∈ S) i, a v i ≤ ext g v i := by
      intro v hv i
      rw [hext v hv i]
      have h1 : (k ⟨v, hv⟩ i : ℝ) ≤ -a v i / γ :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (div_nonneg (by linarith [ha0 v i])
          hγ0.le))
      rw [le_div_iff₀ hγ0] at h1
      linarith
    have hTg : T g ≤ -(n : ℝ) - ε / 2 := by
      by_cases hbig : ∃ v, ∃ hv : v ∈ S, ∃ i, K ≤ ⌊-a v i / γ⌋₊
      · obtain ⟨v, hv, i, hvi⟩ := hbig
        have hkK : k ⟨v, hv⟩ i = K := min_eq_right hvi
        have hKγ : ((n : ℝ) + 1) / γ < K + 1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hγ0] at hKγ
        have h1 : T g ≤ ext g v i := by
          simp only [T]
          rw [← Finset.add_sum_erase S _ hv, ← Finset.add_sum_erase Finset.univ _
            (Finset.mem_univ i)]
          have h2 : ∑ w ∈ S.erase v, ∑ l, ext g w l ≤ 0 :=
            Finset.sum_nonpos (fun w _ => Finset.sum_nonpos (fun l _ => hext0 g w l))
          have h3 : ∑ l ∈ Finset.univ.erase i, ext g v l ≤ 0 :=
            Finset.sum_nonpos (fun l _ => hext0 g v l)
          linarith
        rw [hext v hv i, hkK] at h1
        nlinarith
      · push Not at hbig
        have hle : ∀ v ∈ S, ∀ i, ext g v i ≤ a v i + γ := by
          intro v hv i
          rw [hext v hv i]
          have hkk : k ⟨v, hv⟩ i = ⌊-a v i / γ⌋₊ := min_eq_left (hbig v hv i).le
          have h1 : -a v i / γ < ⌊-a v i / γ⌋₊ + 1 := Nat.lt_floor_add_one _
          rw [← hkk, div_lt_iff₀ hγ0] at h1
          linarith
        have hsumγ : ∑ v ∈ S, ∑ _i : Fin n, γ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hγ, ← hσ]
          field_simp
        calc T g ≤ ∑ v ∈ S, ∑ i, (a v i + γ) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun i _ => hle v hv i))
          _ = ∑ v ∈ S, ∑ i, a v i + ∑ v ∈ S, ∑ _i : Fin n, γ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun v _ => Finset.sum_add_distrib)
          _ ≤ -(n : ℝ) - ε / 2 := by rw [hsumγ]; linarith
    refine ⟨F g, Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hTg⟩, rfl⟩, ?_⟩
    intro v hv i
    have hTneg : 0 < -T g := by linarith
    have hρ1 : ((n : ℝ) + ε / 2) / (-T g) ≤ 1 := (div_le_one hTneg).2 (by linarith)
    have hdF : ext g v i ≤ F g v i := by
      simp only [F]
      have := hext0 g v i
      nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + ε / 2) / (-T g) by positivity]
    change ratio v i ≤ H ^ F g v i
    rw [← hpow v i]
    exact Real.rpow_le_rpow_of_exponent_le hH1.le ((hak v hv i).trans hdF)

end SparseValuations.HeightsAux
