import HigherOrderYurinskii.HermiteBounds

/-! Multi-index Taylor expansions of Hermite-weighted Gaussian averages. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- Scalar Taylor bound: only the oscillation of the top derivative enters. -/
lemma scalar_taylor (k : ℕ) (φ : ℕ → ℝ → ℝ) {M : ℝ}
    (hφ : ∀ j < k, ∀ t, HasDerivAt (φ j) (φ (j + 1) t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ k t - φ k 0| ≤ M) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |φ 0 t - ∑ j ∈ Finset.range (k + 1), φ j 0 * t ^ j / j.factorial| ≤
        M * t ^ k / k.factorial := by
  induction k generalizing φ with
  | zero => intro t ht; simpa using hM t ht
  | succ k ih =>
    have hP : ∀ t, HasDerivAt
        (fun t => φ 0 t - ∑ j ∈ Finset.range (k + 2), φ j 0 * t ^ j / j.factorial)
        (φ 1 t - ∑ j ∈ Finset.range (k + 1), φ (j + 1) 0 * t ^ j / j.factorial) t := by
      intro t
      refine (hφ 0 k.succ_pos t).sub ?_
      have h1 : ∀ j ∈ Finset.range (k + 2), HasDerivAt
          (fun t : ℝ => φ j 0 * t ^ j / j.factorial)
          (φ j 0 * (j * t ^ (j - 1)) / j.factorial) t := fun j _ =>
        ((hasDerivAt_pow j t).const_mul _).div_const _
      convert HasDerivAt.fun_sum h1 using 1
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have hB : ∀ t, HasDerivAt (fun t : ℝ => M * t ^ (k + 1) / (k + 1).factorial)
        (M * t ^ k / k.factorial) t := by
      intro t
      convert ((hasDerivAt_pow (k + 1) t).const_mul M).div_const
        ((k + 1).factorial : ℝ) using 1
      have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have hIH := ih (fun j => φ (j + 1)) (fun j hj t => hφ (j + 1) (by omega) t) hM
    intro t ht
    have h0 : φ 0 0 - ∑ j ∈ Finset.range (k + 2), φ j 0 * (0 : ℝ) ^ j / j.factorial = 0 := by
      rw [Finset.sum_range_succ' _ (k + 1)]; simp
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => (hP t).continuousAt.continuousWithinAt)
      (fun t _ => (hP t).hasDerivWithinAt) (by simp [h0]) hB
      (fun t ht => hIH t ⟨ht.1, ht.2.le⟩) ht

section
variable {d : ℕ} {p : ℝ≥0∞}

lemma multiFactorial_add_single (ν : Fin d → ℕ) (i : Fin d) :
    multiFactorial (ν + Pi.single i 1) = (ν i + 1) * multiFactorial ν := by
  rw [multiFactorial, multiFactorial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (ν j).factorial) (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma monomial_add_single (ν : Fin d → ℕ) (i : Fin d) (y : PiLp p (fun _ : Fin d => ℝ)) :
    monomial (ν + Pi.single i 1) y = monomial ν y * y i := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Reindexing used to differentiate a multi-index Taylor polynomial. -/
lemma sum_multiIndices_succ (j : ℕ) (y : PiLp p (fun _ : Fin d => ℝ))
    (F : (Fin d → ℕ) → ℝ) :
    ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * ∑ i, y i * F (ν + Pi.single i 1) =
      (j + 1) * ∑ θ ∈ multiIndices d (j + 1), monomial θ y / multiFactorial θ * F θ := by
  classical
  let G : Fin d → (Fin d → ℕ) → ℝ := fun i θ => θ i * (monomial θ y / multiFactorial θ * F θ)
  have h1 : ∀ i, ∑ ν ∈ multiIndices d j, G i (ν + Pi.single i 1) =
      ∑ θ ∈ multiIndices d (j + 1), G i θ := by
    intro i
    rw [← Finset.sum_image (f := G i) (g := fun ν : Fin d → ℕ => ν + Pi.single i 1)
      fun a _ b _ hab => add_right_cancel hab]
    refine Finset.sum_subset (fun θ hθ => ?_) fun θ hθ hn => ?_
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hθ
      rw [mem_multiIndices] at *
      simp [Finset.sum_add_distrib, hν]
    · have : θ i = 0 := by
        by_contra h0
        have h2 : θ - Pi.single i 1 + Pi.single i 1 = θ := by
          ext l
          by_cases hl : l = i
          · subst hl; simp; omega
          · simp [hl]
        refine hn (Finset.mem_image.2 ⟨θ - Pi.single i 1, ?_, h2⟩)
        rw [mem_multiIndices] at *
        have h3 := congrArg (fun a : Fin d → ℕ => ∑ l, a l) h2
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, if_true] at h3
        omega
      simp [G, this]
  calc _ = ∑ ν ∈ multiIndices d j, ∑ i, G i (ν + Pi.single i 1) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := multiFactorial_pos ν
        simp only [G, monomial_add_single, multiFactorial_add_single, Pi.add_apply,
          Pi.single_eq_same]
        push_cast
        field_simp
    _ = ∑ θ ∈ multiIndices d (j + 1), ∑ i, G i θ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        simp only [G]
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast mem_multiIndices.1 hθ

variable [Fact (1 ≤ p)] {g : PiLp p (fun _ : Fin d => ℝ) → ℝ} {σ : ℝ}

/-- Every Hermite average is smooth. -/
lemma differentiable_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    (α : Fin d → ℕ) : Differentiable ℝ (hermiteAvg g σ α) := by
  have hf := contDiff_hermiteAvg hg hb hσ
  let e : (Σ j, Fin (α j)) ≃ Fin (∑ j, α j) := Fintype.equivFinOfCardEq (by simp)
  let v : Fin (∑ j, α j) → Fin d := fun k => (e.symm k).1
  have hv : ∑ k, (Pi.single (v k) 1 : Fin d → ℕ) = α := by
    rw [Equiv.sum_comp e.symm (fun s => (Pi.single s.1 1 : Fin d → ℕ)), Fintype.sum_sigma]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : hermiteAvg g σ α = fun x => σ ^ (∑ j, α j) *
      iteratedFDeriv ℝ (∑ j, α j) (hermiteAvg g σ 0) x (fun k => coordVec p (v k)) := by
    ext x
    rw [iteratedFDeriv_hermiteAvg hg hb hσ hf, hv]
    field_simp
  rw [h1]
  intro x
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (∑ j, α j) (hermiteAvg g σ 0)) x :=
    (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_top _ |>.trans_le le_rfl)) x
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ => PiLp p (fun _ : Fin d => ℝ)) ℝ
    (fun k => coordVec p (v k))).differentiableAt).comp x hd).const_mul _

/-- Derivative of a Hermite average along a line. -/
lemma hasDerivAt_hermiteAvg_line (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    (α : Fin d → ℕ) (w y : PiLp p (fun _ : Fin d => ℝ)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => hermiteAvg g σ α (w + t • y))
      (σ⁻¹ * ∑ i, y i * hermiteAvg g σ (α + Pi.single i 1) (w + t • y)) t := by
  have hd := (differentiable_hermiteAvg hg hb hσ α (w + t • y)).hasFDerivAt
  set D := fderiv ℝ (hermiteAvg g σ α) (w + t • y)
  have h1 : ∀ i, D (coordVec p i) = σ⁻¹ * hermiteAvg g σ (α + Pi.single i 1) (w + t • y) :=
    fun i => by
      rw [add_comm α]
      exact (hd.hasLineDerivAt (coordVec p i)).unique (hasDerivAt_hermiteAvg hg hb hσ α i _)
  have hy : y = ∑ i, y i • coordVec p i := by
    ext j
    simp [Pi.single_apply]
  have h2 : HasDerivAt (fun t : ℝ => w + t • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add w
  have h3 := hd.comp_hasDerivAt t h2
  convert h3 using 1
  conv_rhs => rw [hy]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h1, smul_eq_mul]; ring

/-- Multi-index Taylor expansion of `∑ α, c_α h_α`, where `h_α = σ^|α| ∂_α f`. The hypothesis `hV`
is supplied by the bounds in `HermiteBounds.lean`. -/
lemma taylor_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ)
    (A : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (κ : ℕ)
    (w y : PiLp p (fun _ : Fin d => ℝ)) {V : ℝ}
    (hV : ∀ (G : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ z, |G z| ≤ C) →
      |∫ z, G z * ∑ ν ∈ multiIndices d κ, ∑ α ∈ A,
        monomial ν y / multiFactorial ν * c α * multiHe (α + ν) z ∂(stdG d)| ≤ C * V) :
    |∑ α ∈ A, c α * hermiteAvg g σ α (w + y) -
        ∑ j ∈ Finset.range (κ + 1), (σ ^ j)⁻¹ * ∑ ν ∈ multiIndices d j,
          monomial ν y / multiFactorial ν * ∑ α ∈ A, c α * hermiteAvg g σ (α + ν) w| ≤
      (σ ^ κ)⁻¹ * (‖y‖ / η) ^ γ * V := by
  let F : ℝ → (Fin d → ℕ) → ℝ := fun t ν => ∑ α ∈ A, c α * hermiteAvg g σ (α + ν) (w + t • y)
  let φ : ℕ → ℝ → ℝ := fun j t => (σ ^ j)⁻¹ * (j.factorial *
    ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * F t ν)
  have hF : ∀ ν t, HasDerivAt (fun t => F t ν)
      (σ⁻¹ * ∑ i, y i * F t (ν + Pi.single i 1)) t := fun ν t => by
    convert HasDerivAt.fun_sum fun α (_ : α ∈ A) =>
      (hasDerivAt_hermiteAvg_line hg hb hσ (α + ν) w y t).const_mul (c α) using 1
    simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]; ring
  have hφ : ∀ j < κ, ∀ t, HasDerivAt (φ j) (φ (j + 1) t) t := fun j _ t => by
    convert ((HasDerivAt.fun_sum fun ν (_ : ν ∈ multiIndices d j) =>
      (hF ν t).const_mul (monomial ν y / multiFactorial ν)).const_mul
        (j.factorial : ℝ)).const_mul (σ ^ j)⁻¹ using 1
    have h1 : ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν *
        (σ⁻¹ * ∑ i, y i * F t (ν + Pi.single i 1)) =
        σ⁻¹ * ((j + 1) * ∑ θ ∈ multiIndices d (j + 1), monomial θ y / multiFactorial θ * F t θ) := by
      rw [← sum_multiIndices_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [h1]
    simp only [φ, Nat.factorial_succ, pow_succ, mul_inv]
    push_cast
    ring
  have hfac : (0 : ℝ) < κ.factorial := by exact_mod_cast κ.factorial_pos
  have hsingle : ∀ t, ∑ ν ∈ multiIndices d κ, monomial ν y / multiFactorial ν * F t ν =
      ∫ z, g (w + t • y + σ • WithLp.toLp p z) * ∑ ν ∈ multiIndices d κ, ∑ α ∈ A,
        monomial ν y / multiFactorial ν * c α * multiHe (α + ν) z ∂(stdG d) := fun t => by
    have hi := fun a => integrable_mul_multiHe
      (measurable_comp_affine (σ := σ) hg (w + t • y)) (fun z => hb _) a
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ fun ν _ => integrable_finset_sum _ fun α _ =>
      ((hi (α + ν)).const_mul (monomial ν y / multiFactorial ν * c α)).congr
        (ae_of_all _ fun z => by ring)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [integral_finset_sum _ fun α _ =>
      ((hi (α + ν)).const_mul (monomial ν y / multiFactorial ν * c α)).congr
        (ae_of_all _ fun z => by ring)]
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hermiteAvg, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [multiHe]; ring)
  have hTi : Integrable (fun z => ∑ ν ∈ multiIndices d κ, ∑ α ∈ A,
      monomial ν y / multiFactorial ν * c α * multiHe (α + ν) z) (stdG d) :=
    integrable_finset_sum _ fun ν _ => integrable_finset_sum _ fun α _ =>
      (integrable_multiHe _).const_mul _
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ κ t - φ κ 0| ≤
      κ.factorial * ((σ ^ κ)⁻¹ * (‖y‖ / η) ^ γ * V) := fun t ht => by
    have hgi := fun x => hTi.bdd_mul (measurable_comp_affine (σ := σ) hg x).aestronglyMeasurable
      (ae_of_all _ fun z => hb _)
    have h1 : φ κ t - φ κ 0 = (σ ^ κ)⁻¹ * κ.factorial *
        ∫ z, (g (w + t • y + σ • WithLp.toLp p z) - g (w + (0 : ℝ) • y + σ • WithLp.toLp p z)) *
          ∑ ν ∈ multiIndices d κ, ∑ α ∈ A,
            monomial ν y / multiFactorial ν * c α * multiHe (α + ν) z ∂(stdG d) := by
      simp_rw [sub_mul]
      rw [integral_sub (hgi _) (hgi _), ← hsingle, ← hsingle]
      simp only [φ]; ring
    have h2 := hV (fun z => g (w + t • y + σ • WithLp.toLp p z) -
      g (w + (0 : ℝ) • y + σ • WithLp.toLp p z)) ((‖y‖ / η) ^ γ) fun z => by
        have h3 := hmod (w + (0 : ℝ) • y + σ • WithLp.toLp p z) (t • y)
        have h4 : w + (0 : ℝ) • y + σ • WithLp.toLp p z + t • y =
            w + t • y + σ • WithLp.toLp p z := by rw [zero_smul, add_zero]; abel
        rw [h4] at h3
        refine h3.trans (Real.rpow_le_rpow (by positivity) ?_ hγ.le)
        gcongr
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (σ ^ κ)⁻¹ * κ.factorial * ((‖y‖ / η) ^ γ * V) := by gcongr
      _ = _ := by ring
  have h := scalar_taylor κ φ hφ hM 1 ⟨zero_le_one, le_rfl⟩
  have e1 : φ 0 1 = ∑ α ∈ A, c α * hermiteAvg g σ α (w + y) := by
    have h0 : multiIndices d 0 = {0} := by simp [multiIndices]
    simp [φ, F, h0, monomial, multiFactorial]
  have e2 : ∑ j ∈ Finset.range (κ + 1), φ j 0 * (1 : ℝ) ^ j / j.factorial =
      ∑ j ∈ Finset.range (κ + 1), (σ ^ j)⁻¹ * ∑ ν ∈ multiIndices d j,
        monomial ν y / multiFactorial ν * ∑ α ∈ A, c α * hermiteAvg g σ (α + ν) w := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp only [φ, F, one_pow, mul_one, zero_smul, add_zero]
    field_simp
  rw [e1, e2, one_pow, mul_one, mul_div_cancel_left₀ _ hfac.ne'] at h
  exact h

omit [Fact (1 ≤ p)] in
lemma sqrt_coeff (κ : ℕ) (y : PiLp p (fun _ : Fin d => ℝ)) :
    √(∑ ν ∈ multiIndices d κ, (monomial ν y / multiFactorial ν) ^ 2 * multiFactorial ν) =
      norm2 y ^ κ / √(κ.factorial : ℝ) := by
  have : ∀ ν ∈ multiIndices d κ, (monomial ν y / multiFactorial ν) ^ 2 * multiFactorial ν =
      monomial ν y ^ 2 / multiFactorial ν := fun ν _ => by
    have := multiFactorial_pos ν
    field_simp
  rw [Finset.sum_congr rfl this, sum_monomial_sq_div, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (norm2_nonneg y) κ)]

/-- Taylor expansion of the smoothed function itself, giving the `β` term. -/
theorem taylor_smoothing (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ)
    (k : ℕ) (w y : PiLp p (fun _ : Fin d => ℝ)) :
    |hermiteAvg g σ 0 (w + y) - ∑ j ∈ Finset.range (k + 1), (σ ^ j)⁻¹ *
        ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * hermiteAvg g σ ν w| ≤
      norm2 y ^ k * ‖y‖ ^ γ / (√(k.factorial : ℝ) * σ ^ k * η ^ γ) := by
  have h := taylor_hermiteAvg hg hb hσ hη hγ hmod {0} (fun _ => 1) k w y
    (V := norm2 y ^ k / √(k.factorial : ℝ)) fun G C hG => by
      have := abs_integral_mul_hermite_sum_le (multiIndices d k)
        (fun ν => monomial ν y / multiFactorial ν) hG
      rw [sqrt_coeff] at this
      simpa using this
  simp only [Finset.sum_singleton, one_mul, zero_add] at h
  refine h.trans_eq ?_
  rw [Real.div_rpow (norm_nonneg y) hη.le]
  field_simp

/-- Taylor expansion of a combination of order-`ℓ` derivatives, giving the `Γ_η` term. -/
theorem taylor_derivatives (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ)
    (ℓ κ : ℕ) (a : (Fin d → ℕ) → ℝ) (w y : PiLp p (fun _ : Fin d => ℝ)) :
    |∑ α ∈ multiIndices d ℓ, a α / multiFactorial α * hermiteAvg g σ α (w + y) -
        ∑ j ∈ Finset.range (κ + 1), (σ ^ j)⁻¹ * ∑ ν ∈ multiIndices d j,
          monomial ν y / multiFactorial ν *
            ∑ α ∈ multiIndices d ℓ, a α / multiFactorial α * hermiteAvg g σ (α + ν) w| ≤
      2 ^ (ℓ + κ) / (σ ^ κ * η ^ γ) * (norm2 y ^ κ * ‖y‖ ^ γ / √(κ.factorial : ℝ)) *
        √(∑ α ∈ multiIndices d ℓ, a α ^ 2 / multiFactorial α) := by
  have h2 : ∑ α ∈ multiIndices d ℓ, (a α / multiFactorial α) ^ 2 * multiFactorial α =
      ∑ α ∈ multiIndices d ℓ, a α ^ 2 / multiFactorial α :=
    Finset.sum_congr rfl fun α _ => by
      have := multiFactorial_pos α
      field_simp
  have h := taylor_hermiteAvg hg hb hσ hη hγ hmod (multiIndices d ℓ)
    (fun α => a α / multiFactorial α) κ w y fun G C hG => by
      have := abs_integral_mul_hermite_convolution_le ℓ κ
        (fun ν => monomial ν y / multiFactorial ν) (fun α => a α / multiFactorial α) hG
      rwa [sqrt_coeff, h2] at this
  refine h.trans_eq ?_
  rw [Real.div_rpow (norm_nonneg y) hη.le]
  field_simp

end

end HigherOrderYurinskii
