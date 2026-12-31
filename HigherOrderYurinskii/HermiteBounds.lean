import HigherOrderYurinskii.SetupLemmas
import HigherOrderYurinskii.HermiteOrthogonality

/-! Bounds on Gaussian averages weighted by linear combinations of Hermite polynomials, as used
for the `β`, `Δ` and `Γ_η` terms in the proof of `lem:lindeberg`. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- The multivariate Hermite polynomial `H_α`. -/
noncomputable def multiHe {d : ℕ} (α : Fin d → ℕ) (z : Fin d → ℝ) : ℝ := ∏ j, He (α j) (z j)

section
variable {d : ℕ}

lemma mem_multiIndices {ℓ : ℕ} {α : Fin d → ℕ} : α ∈ multiIndices d ℓ ↔ ∑ j, α j = ℓ := by
  simp [multiIndices, Finset.mem_piAntidiag]

lemma multiFactorial_pos (α : Fin d → ℕ) : (0 : ℝ) < multiFactorial α := by
  exact_mod_cast Finset.prod_pos fun j _ => Nat.factorial_pos (α j)

lemma continuous_multiHe (α : Fin d → ℕ) : Continuous (multiHe α) :=
  continuous_finset_prod _ fun j _ => (continuous_He _).comp (continuous_apply j)

lemma integrable_multiHe (α : Fin d → ℕ) : Integrable (multiHe α) (stdG d) :=
  Integrable.fintype_prod fun j => integrable_He (α j)

lemma integrable_multiHe_mul (α β : Fin d → ℕ) :
    Integrable (fun z => multiHe α z * multiHe β z) (stdG d) := by
  have h : Integrable (fun z : Fin d → ℝ => ∏ j, (He (α j) (z j) * He (β j) (z j))) (stdG d) :=
    Integrable.fintype_prod (f := fun j x => He (α j) x * He (β j) x) fun j =>
      (integrable_aeval (Polynomial.hermite (α j) * Polynomial.hermite (β j))).congr
        (ae_of_all _ fun x => by simp [He])
  simpa only [multiHe, Finset.prod_mul_distrib] using h

lemma integral_multiHe_mul (α β : Fin d → ℕ) :
    ∫ z, multiHe α z * multiHe β z ∂(stdG d) =
      if α = β then (multiFactorial α : ℝ) else 0 := hermite_orthogonality α β

lemma integral_multiHe {α : Fin d → ℕ} (hα : α ≠ 0) : ∫ z, multiHe α z ∂(stdG d) = 0 := by
  have h := integral_multiHe_mul α 0
  rw [if_neg hα] at h
  simpa [multiHe, He] using h

/-- Parseval's identity for Hermite expansions. -/
lemma integral_hermite_sum_sq (A : Finset (Fin d → ℕ)) (b : (Fin d → ℕ) → ℝ) :
    Integrable (fun z => (∑ θ ∈ A, b θ * multiHe θ z) ^ 2) (stdG d) ∧
      ∫ z, (∑ θ ∈ A, b θ * multiHe θ z) ^ 2 ∂(stdG d) =
        ∑ θ ∈ A, b θ ^ 2 * multiFactorial θ := by
  have he : ∀ z, (∑ θ ∈ A, b θ * multiHe θ z) ^ 2 =
      ∑ θ ∈ A, ∑ θ' ∈ A, b θ * b θ' * (multiHe θ z * multiHe θ' z) := fun z => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi : ∀ θ θ', Integrable (fun z => b θ * b θ' * (multiHe θ z * multiHe θ' z)) (stdG d) :=
    fun θ θ' => (integrable_multiHe_mul θ θ').const_mul _
  simp_rw [he]
  refine ⟨integrable_finset_sum _ fun θ _ => integrable_finset_sum _ fun θ' _ => hi θ θ', ?_⟩
  rw [integral_finset_sum _ fun θ _ => integrable_finset_sum _ fun θ' _ => hi θ θ']
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [integral_finset_sum _ fun θ' _ => hi θ θ']
  simp_rw [integral_const_mul, integral_multiHe_mul]
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [h.symm]) (fun h => absurd hθ h), if_pos rfl]
  ring

/-- A bounded function integrated against a Hermite expansion. -/
lemma abs_integral_mul_hermite_sum_le (A : Finset (Fin d → ℕ)) (b : (Fin d → ℕ) → ℝ)
    {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hG : ∀ z, |G z| ≤ C) :
    |∫ z, G z * ∑ θ ∈ A, b θ * multiHe θ z ∂(stdG d)| ≤
      C * √(∑ θ ∈ A, b θ ^ 2 * multiFactorial θ) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0)
  obtain ⟨h1, h2⟩ := integral_hermite_sum_sq A b
  set T : (Fin d → ℝ) → ℝ := fun z => ∑ θ ∈ A, b θ * multiHe θ z with hT
  have hTi : Integrable T (stdG d) :=
    integrable_finset_sum _ fun θ _ => (integrable_multiHe θ).const_mul _
  have hL2 : MemLp (fun z => |T z|) 2 (stdG d) :=
    ((memLp_two_iff_integrable_sq hTi.1).2 h1).abs
  have hvar := variance_nonneg (fun z => |T z|) (stdG d)
  rw [variance_eq_sub hL2] at hvar
  have hsq : (∫ z, |T z| ∂(stdG d)) ^ 2 ≤ ∑ θ ∈ A, b θ ^ 2 * multiFactorial θ := by
    rw [← h2]
    simpa [sq_abs] using hvar
  calc _ ≤ ∫ z, |G z * T z| ∂(stdG d) := abs_integral_le_integral_abs
    _ ≤ ∫ z, C * |T z| ∂(stdG d) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hTi.abs.const_mul C)
          (ae_of_all _ fun z => by
            simp only [abs_mul]; exact mul_le_mul_of_nonneg_right (hG z) (abs_nonneg _))
    _ = C * ∫ z, |T z| ∂(stdG d) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hC

/-- Multinomial theorem for squared monomials. -/
lemma sum_monomial_sq_div {p : ℝ≥0∞} (κ : ℕ) (y : PiLp p (fun _ : Fin d => ℝ)) :
    ∑ ν ∈ multiIndices d κ, monomial ν y ^ 2 / multiFactorial ν =
      (norm2 y ^ κ) ^ 2 / κ.factorial := by
  have h1 : norm2 y ^ 2 = ∑ j, y j ^ 2 := by
    rw [norm2, EuclideanSpace.norm_sq_eq]; simp
  rw [← pow_mul, mul_comm κ, pow_mul, h1, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have h2 := Nat.multinomial_spec Finset.univ ν
  rw [mem_multiIndices.1 hν] at h2
  have h3 : (multiFactorial ν : ℝ) * Nat.multinomial Finset.univ ν = κ.factorial := by
    exact_mod_cast h2
  have h4 := multiFactorial_pos ν
  have h5 : (0 : ℝ) < κ.factorial := by exact_mod_cast κ.factorial_pos
  have h6 : monomial ν y ^ 2 = ∏ j, (y j ^ 2) ^ ν j := by
    rw [monomial, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [h6, div_eq_div_iff h4.ne' h5.ne', ← h3]
  ring

/-- The number of ways to split a multi-index is at most `2^|θ|`. -/
lemma card_split_le (S : Finset ((Fin d → ℕ) × (Fin d → ℕ))) (θ : Fin d → ℕ)
    (hS : ∀ x ∈ S, x.1 + x.2 = θ) : S.card ≤ 2 ^ ∑ j, θ j := by
  calc S.card ≤ (Fintype.piFinset fun j => Finset.range (θ j + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy hxy => ?_
        · refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_
          have := congrFun (hS x hx) j
          simp only [Pi.add_apply] at this
          omega
        · refine Prod.ext hxy ?_
          have := (hS x hx).trans (hS y hy).symm
          rw [hxy] at this
          exact add_left_cancel this
    _ = ∏ j, (θ j + 1) := by simp
    _ ≤ ∏ j, 2 ^ θ j := Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

lemma multiFactorial_add_le (α ν : Fin d → ℕ) :
    multiFactorial (α + ν) ≤ 2 ^ (∑ j, (α + ν) j) * (multiFactorial α * multiFactorial ν) := by
  rw [← Finset.prod_pow_eq_pow_sum, multiFactorial, multiFactorial, multiFactorial,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun j _ => ?_
  rw [Pi.add_apply, ← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc]
  gcongr
  exact Nat.choose_le_two_pow _ _

/-- Hermite expansion bound for the product of two homogeneous coefficient families. -/
lemma abs_integral_mul_hermite_convolution_le (ℓ κ : ℕ) (b c : (Fin d → ℕ) → ℝ)
    {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hG : ∀ z, |G z| ≤ C) :
    |∫ z, G z * ∑ ν ∈ multiIndices d κ, ∑ α ∈ multiIndices d ℓ,
        b ν * c α * multiHe (α + ν) z ∂(stdG d)| ≤
      C * (2 ^ (ℓ + κ) * √(∑ ν ∈ multiIndices d κ, b ν ^ 2 * multiFactorial ν) *
        √(∑ α ∈ multiIndices d ℓ, c α ^ 2 * multiFactorial α)) := by
  classical
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0)
  let S := multiIndices d ℓ ×ˢ multiIndices d κ
  let e : (Fin d → ℕ) → ℝ := fun θ => ∑ x ∈ S with x.1 + x.2 = θ, b x.2 * c x.1
  have hmaps : ∀ x ∈ S, x.1 + x.2 ∈ multiIndices d (ℓ + κ) := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    rw [mem_multiIndices] at *
    simp [Finset.sum_add_distrib, h1, h2]
  have hre : ∀ z, ∑ ν ∈ multiIndices d κ, ∑ α ∈ multiIndices d ℓ,
      b ν * c α * multiHe (α + ν) z = ∑ θ ∈ multiIndices d (ℓ + κ), e θ * multiHe θ z := fun z => by
    rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  simp_rw [hre]
  refine (abs_integral_mul_hermite_sum_le _ e hG).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [mul_assoc, ← Real.sqrt_mul (Finset.sum_nonneg fun ν _ => by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg fun ν _ => by positivity)
    (Finset.sum_nonneg fun ν _ => by positivity))]
  calc ∑ θ ∈ multiIndices d (ℓ + κ), e θ ^ 2 * multiFactorial θ
      ≤ ∑ θ ∈ multiIndices d (ℓ + κ), ∑ x ∈ S with x.1 + x.2 = θ, ((2 : ℝ) ^ (ℓ + κ)) ^ 2 *
          (b x.2 ^ 2 * multiFactorial x.2 * (c x.1 ^ 2 * multiFactorial x.1)) := by
        refine Finset.sum_le_sum fun θ hθ => ?_
        have hθ' := mem_multiIndices.1 hθ
        set T := S.filter fun x => x.1 + x.2 = θ with hTdef
        have hT : ∀ x ∈ T, x.1 + x.2 = θ := fun x hx => (Finset.mem_filter.1 hx).2
        have h1 : (T.card : ℝ) ≤ 2 ^ (ℓ + κ) := by
          have := card_split_le T θ hT
          rw [hθ'] at this
          exact_mod_cast this
        have h2 : e θ ^ 2 ≤ T.card * ∑ x ∈ T, (b x.2 * c x.1) ^ 2 := sq_sum_le_card_mul_sum_sq
        have h3 : (0 : ℝ) ≤ ∑ x ∈ T, (b x.2 * c x.1) ^ 2 := by positivity
        calc e θ ^ 2 * multiFactorial θ
            ≤ (2 ^ (ℓ + κ) * ∑ x ∈ T, (b x.2 * c x.1) ^ 2) * multiFactorial θ := by
              gcongr; exact h2.trans (by gcongr)
          _ = ∑ x ∈ T, 2 ^ (ℓ + κ) * (b x.2 * c x.1) ^ 2 * multiFactorial θ := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ _ := Finset.sum_le_sum fun x hx => by
              have h4 : (multiFactorial θ : ℝ) ≤
                  2 ^ (ℓ + κ) * (multiFactorial x.1 * multiFactorial x.2) := by
                have := multiFactorial_add_le x.1 x.2
                rw [hT x hx, hθ'] at this
                exact_mod_cast this
              calc _ ≤ 2 ^ (ℓ + κ) * (b x.2 * c x.1) ^ 2 *
                    (2 ^ (ℓ + κ) * (multiFactorial x.1 * multiFactorial x.2)) := by gcongr
                _ = _ := by ring
    _ = ∑ x ∈ S, ((2 : ℝ) ^ (ℓ + κ)) ^ 2 *
          (b x.2 ^ 2 * multiFactorial x.2 * (c x.1 ^ 2 * multiFactorial x.1)) :=
        Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_comm]

variable {p : ℝ≥0∞} {g : PiLp p (fun _ : Fin d => ℝ) → ℝ} {σ : ℝ}

lemma integrable_mul_multiHe {G : (Fin d → ℝ) → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, |G z| ≤ C) (α : Fin d → ℕ) :
    Integrable (fun z => G z * multiHe α z) (stdG d) :=
  (integrable_multiHe α).bdd_mul hG.aestronglyMeasurable (ae_of_all _ hC)

variable [Fact (1 ≤ p)]

/-- A linear combination of Hermite averages is a single Gaussian average. -/
lemma sum_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (A : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    ∑ α ∈ A, c α * hermiteAvg g σ α x =
      ∫ z, g (x + σ • WithLp.toLp p z) * ∑ α ∈ A, c α * multiHe α z ∂(stdG d) := by
  have hi := fun α => (integrable_mul_multiHe (measurable_comp_affine (σ := σ) hg x)
    (fun z => hb _) α).const_mul (c α)
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun α _ => (hi α).congr (ae_of_all _ fun z => by ring)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hermiteAvg, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [multiHe]; ring)

/-- The bound behind the `Δ` term: `g` may be centred at `1/2` as nonconstant Hermite
polynomials have mean zero. -/
lemma sum_hermiteAvg_le_half (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1)
    (A : Finset (Fin d → ℕ)) (hA : (0 : Fin d → ℕ) ∉ A) (c : (Fin d → ℕ) → ℝ)
    (x : PiLp p (fun _ : Fin d => ℝ)) :
    ∑ α ∈ A, c α * hermiteAvg g σ α x ≤ 1 / 2 * √(∑ α ∈ A, c α ^ 2 * multiFactorial α) := by
  have hb : ∀ x, |g x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have hTi : Integrable (fun z => ∑ α ∈ A, c α * multiHe α z) (stdG d) :=
    integrable_finset_sum _ fun θ _ => (integrable_multiHe θ).const_mul _
  have hT0 : ∫ z, ∑ α ∈ A, c α * multiHe α z ∂(stdG d) = 0 := by
    rw [integral_finset_sum _ fun θ _ => (integrable_multiHe θ).const_mul _]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [integral_const_mul, integral_multiHe (fun h => hA (h ▸ hα)), mul_zero]
  have hgi : Integrable (fun z => g (x + σ • WithLp.toLp p z) * ∑ α ∈ A, c α * multiHe α z)
      (stdG d) :=
    hTi.bdd_mul (measurable_comp_affine hg x).aestronglyMeasurable (ae_of_all _ fun z => hb _)
  have h2 : ∑ α ∈ A, c α * hermiteAvg g σ α x =
      ∫ z, (g (x + σ • WithLp.toLp p z) - 1 / 2) * ∑ α ∈ A, c α * multiHe α z ∂(stdG d) := by
    simp_rw [sub_mul]
    rw [integral_sub hgi (hTi.const_mul _), integral_const_mul, hT0, mul_zero, sub_zero,
      sum_hermiteAvg hg hb]
  rw [h2]
  exact (le_abs_self _).trans (abs_integral_mul_hermite_sum_le A c fun z =>
    abs_le.2 ⟨by linarith [h0 (x + σ • WithLp.toLp p z)],
      by linarith [h1 (x + σ • WithLp.toLp p z)]⟩)

end

end HigherOrderYurinskii
