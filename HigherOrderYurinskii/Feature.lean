import HigherOrderYurinskii.HermiteBounds
import HigherOrderYurinskii.SetupLemmas

/-! The vector of all monomials of a given degree, scaled by `1/√α!`. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

variable {d : ℕ} {p : ℝ≥0∞}

/-- The scaled monomials `(x^α / √α! : |α| = ℓ)`. -/
noncomputable def feat (ℓ : ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    EuclideanSpace ℝ (multiIndices d ℓ) :=
  WithLp.toLp 2 fun α => monomial α.1 x / √(multiFactorial α.1)

lemma feat_apply (ℓ : ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) (α : multiIndices d ℓ) :
    feat ℓ x α = monomial α.1 x / √(multiFactorial α.1) := rfl

lemma norm2_sq (x : PiLp p (fun _ : Fin d => ℝ)) : norm2 x ^ 2 = ∑ j, x j ^ 2 := by
  rw [norm2, EuclideanSpace.norm_sq_eq]; simp

lemma continuous_monomial [Fact (1 ≤ p)] (α : Fin d → ℕ) :
    Continuous (monomial α : PiLp p (fun _ : Fin d => ℝ) → ℝ) :=
  continuous_finset_prod _ fun l _ => (PiLp.continuous_apply p _ l).pow _

lemma continuous_feat [Fact (1 ≤ p)] (ℓ : ℕ) :
    Continuous (feat ℓ : PiLp p (fun _ : Fin d => ℝ) → _) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => (continuous_monomial α.1).div_const _)

/-- The multinomial theorem for an inner product. -/
lemma sum_monomial_mul_div (ℓ : ℕ) (x y : PiLp p (fun _ : Fin d => ℝ)) :
    ∑ α ∈ multiIndices d ℓ, monomial α x * monomial α y / multiFactorial α =
      (∑ j, x j * y j) ^ ℓ / ℓ.factorial := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have h2 := Nat.multinomial_spec Finset.univ ν
  rw [mem_multiIndices.1 hν] at h2
  have h3 : (multiFactorial ν : ℝ) * Nat.multinomial Finset.univ ν = ℓ.factorial := by
    exact_mod_cast h2
  have h4 := multiFactorial_pos ν
  have h5 : (0 : ℝ) < ℓ.factorial := by exact_mod_cast ℓ.factorial_pos
  have h6 : monomial ν x * monomial ν y = ∏ j, (x j * y j) ^ ν j := by
    rw [monomial, monomial, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm
  rw [h6, div_eq_div_iff h4.ne' h5.ne', ← h3]
  ring

lemma norm_feat_sq (ℓ : ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    ‖feat ℓ x‖ ^ 2 = (norm2 x ^ ℓ) ^ 2 / ℓ.factorial := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_monomial_sq_div,
    ← Finset.sum_coe_sort (multiIndices d ℓ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [feat_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (multiFactorial_pos _).le]

lemma norm_feat_le (ℓ : ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) : ‖feat ℓ x‖ ≤ norm2 x ^ ℓ := by
  refine le_of_sq_le_sq ?_ (pow_nonneg (norm2_nonneg x) _)
  rw [norm_feat_sq]
  exact div_le_self (by positivity) (by exact_mod_cast ℓ.factorial_pos)

lemma norm_feat_sub_sq (ℓ : ℕ) (x y : PiLp p (fun _ : Fin d => ℝ)) :
    ‖feat ℓ x - feat ℓ y‖ ^ 2 = ((norm2 x ^ 2) ^ ℓ - 2 * (∑ j, x j * y j) ^ ℓ +
      (norm2 y ^ 2) ^ ℓ) / ℓ.factorial := by
  have e : ∀ z : PiLp p (fun _ : Fin d => ℝ), (norm2 z ^ 2) ^ ℓ / ℓ.factorial =
      ∑ α ∈ multiIndices d ℓ, monomial α z ^ 2 / multiFactorial α := fun z => by
    rw [sum_monomial_sq_div]; ring
  rw [add_div, sub_div, e, e, mul_div_assoc, ← sum_monomial_mul_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_coe_sort (multiIndices d ℓ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [PiLp.sub_apply, feat_apply, feat_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow,
    Real.sq_sqrt (multiFactorial_pos _).le]
  ring

/-- A Lipschitz bound for the scaled monomials (`lem:multi_index_sum`), for `ℓ ∈ {2, 3}`. -/
lemma norm_feat_sub_le [Fact (1 ≤ p)] {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = 3)
    (x y : PiLp p (fun _ : Fin d => ℝ)) :
    ‖feat ℓ x - feat ℓ y‖ ≤ 2 * norm2 (x - y) * (norm2 x + norm2 y) ^ (ℓ - 1) := by
  have hx := norm2_nonneg x
  have hy := norm2_nonneg y
  have hD := norm2_nonneg (x - y)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_feat_sub_sq]
  set r := ∑ j, x j * y j with hr
  set D := norm2 (x - y) with hDd
  set u := norm2 x
  set v := norm2 y
  have h1 : D ^ 2 = u ^ 2 + v ^ 2 - 2 * r := by
    simp only [hDd, u, v, norm2_sq, hr, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [PiLp.sub_apply]; ring
  have h2 : (u - v) ^ 2 ≤ D ^ 2 := by
    have h3 : ∀ z w : PiLp p (fun _ : Fin d => ℝ), norm2 z ≤ norm2 (z - w) + norm2 w := fun z w => by
      have := norm_add_le (WithLp.toLp 2 (WithLp.ofLp (z - w))) (WithLp.toLp 2 (WithLp.ofLp w))
      rwa [← WithLp.toLp_add, ← WithLp.ofLp_add, sub_add_cancel] at this
    have h4 := h3 x y
    have h5 := h3 y x
    have h6 : norm2 (y - x) = norm2 (x - y) := by
      rw [← neg_sub, norm2, WithLp.ofLp_neg, WithLp.toLp_neg, norm_neg]; rfl
    rw [h6] at h5
    exact sq_le_sq' (by linarith) (by linarith)
  have hr' : r = (u ^ 2 + v ^ 2 - D ^ 2) / 2 := by linarith
  have h7 : D ^ 2 ≤ (u + v) ^ 2 := by
    have h8 : r ^ 2 ≤ (u * v) ^ 2 := by
      rw [mul_pow]; simp only [u, v, norm2_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have := abs_le_of_sq_le_sq h8 (by positivity)
    nlinarith [(abs_le.1 this).1]
  have h9 : ((u - v) * (u + v)) ^ 2 ≤ D ^ 2 * (u + v) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h10 : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith [mul_nonneg hx hy]
  set w := (u + v) ^ 2
  rcases hℓ with rfl | rfl
  · rw [hr']
    have : ((u ^ 2) ^ 2 - 2 * ((u ^ 2 + v ^ 2 - D ^ 2) / 2) ^ 2 + (v ^ 2) ^ 2) =
        ((u - v) * (u + v)) ^ 2 / 2 + (u ^ 2 + v ^ 2) * D ^ 2 - (D ^ 2) ^ 2 / 2 := by ring
    rw [this]
    have h11 := mul_le_mul_of_nonneg_right h10 (sq_nonneg D)
    have : (2 * D * (u + v) ^ (2 - 1)) ^ 2 = 4 * (D ^ 2 * w) := by simp only [w]; ring
    rw [this]
    have h12 : 0 ≤ D ^ 2 * w := by positivity
    simp only [Nat.factorial]
    norm_num
    nlinarith [sq_nonneg (D ^ 2)]
  · rw [hr']
    have : ((u ^ 2) ^ 3 - 2 * ((u ^ 2 + v ^ 2 - D ^ 2) / 2) ^ 3 + (v ^ 2) ^ 3) =
        3 / 4 * (u ^ 2 + v ^ 2) * ((u - v) * (u + v)) ^ 2 + 3 / 4 * (u ^ 2 + v ^ 2) ^ 2 * D ^ 2
        - 3 / 4 * (u ^ 2 + v ^ 2) * (D ^ 2) ^ 2 + (D ^ 2) ^ 3 / 4 := by ring
    rw [this]
    have hq : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    have hw : 0 ≤ w := by positivity
    have hD2 := sq_nonneg D
    have a1 : (u ^ 2 + v ^ 2) * ((u - v) * (u + v)) ^ 2 ≤ w * (D ^ 2 * w) :=
      mul_le_mul h10 h9 (sq_nonneg _) hw
    have a2 : (u ^ 2 + v ^ 2) ^ 2 * D ^ 2 ≤ w ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h10 2) hD2
    have a3 : (D ^ 2) ^ 3 ≤ w ^ 2 * D ^ 2 := by
      calc (D ^ 2) ^ 3 = (D ^ 2) ^ 2 * D ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD2 h7 2) hD2
    have a4 : 0 ≤ (u ^ 2 + v ^ 2) * (D ^ 2) ^ 2 := by positivity
    have : (2 * D * (u + v) ^ (3 - 1)) ^ 2 = 4 * (w ^ 2 * D ^ 2) := by simp only [w]; ring
    rw [this]
    have a5 : 0 ≤ w ^ 2 * D ^ 2 := by positivity
    simp only [Nat.factorial]
    norm_num
    nlinarith

section integrals
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fact (1 ≤ p)]

lemma integrable_feat {ℓ : ℕ} {X : Ω → PiLp p (fun _ : Fin d => ℝ)} (hX : Measurable X)
    (h : Integrable (fun ω => norm2 (X ω) ^ ℓ) μ) : Integrable (fun ω => feat ℓ (X ω)) μ :=
  h.mono' ((continuous_feat ℓ).measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_feat_le ℓ _)

omit [Fact (1 ≤ p)] in
lemma integral_feat_apply {ℓ : ℕ} {X : Ω → PiLp p (fun _ : Fin d => ℝ)}
    (h : Integrable (fun ω => feat ℓ (X ω)) μ) (α : multiIndices d ℓ) :
    (∫ ω, feat ℓ (X ω) ∂μ) α = (∫ ω, monomial α.1 (X ω) ∂μ) / √(multiFactorial α.1) := by
  rw [← integral_div]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm h).symm

end integrals

end HigherOrderYurinskii
