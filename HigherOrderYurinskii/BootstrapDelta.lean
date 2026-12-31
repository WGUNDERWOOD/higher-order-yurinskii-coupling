import HigherOrderYurinskii.Feature

/-! Expected discrepancy between the population moments and the centred sample moments. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

section norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma norm_mean_pow_le (z : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i, z i‖ ^ 4 ≤ (∑ i, ‖z i‖ ^ 4) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ‖(n : ℝ)⁻¹ • ∑ i, z i‖ ≤ ∑ i, (n : ℝ)⁻¹ * ‖z i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans
    ((Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (n : ℝ)⁻¹) (fun i => ‖z i‖)
      (fun _ _ => by positivity) (by simp [hn']) (fun _ _ => norm_nonneg _) 4).trans_eq ?_)
  rw [← Finset.mul_sum]; ring

lemma sum_norm_sub_mean_pow_le (hn : 0 < n) (z : Fin n → E) :
    ∑ i, ‖z i - (n : ℝ)⁻¹ • ∑ j, z j‖ ^ 4 ≤ 16 * ∑ i, ‖z i‖ ^ 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := norm_mean_pow_le z
  set m := (n : ℝ)⁻¹ • ∑ j, z j
  have h2 : ∀ i, ‖z i - m‖ ^ 4 ≤ 8 * ‖z i‖ ^ 4 + 8 * ‖m‖ ^ 4 := fun i => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans ?_
    have := add_pow_le (norm_nonneg (z i)) (norm_nonneg m) 4
    norm_num at this
    linarith
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [le_div_iff₀ hn'] at h1
  linarith

end norm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- The second moment of a centred sum of independent random vectors. -/
lemma second_moment_sum {ι : Type*} [Fintype ι] {ξ : Fin n → Ω → EuclideanSpace ℝ ι}
    (hm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (h2 : ∀ i, Integrable (fun ω => ‖ξ i ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖∑ i, (ξ i ω - ∫ ω', ξ i ω' ∂μ)‖ ^ 2) μ ∧
      ∫ ω, ‖∑ i, (ξ i ω - ∫ ω', ξ i ω' ∂μ)‖ ^ 2 ∂μ ≤ ∑ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ := by
  have hev : ∀ a : ι, Measurable fun x : EuclideanSpace ℝ ι => x a := fun a =>
    (PiLp.continuous_apply 2 _ a).measurable
  have hsq : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 = ∑ a, x a ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hc : ∀ i a, MemLp (fun ω => ξ i ω a) 2 μ := fun i a => by
    refine (memLp_two_iff_integrable_sq ((hev a).comp (hm i)).aestronglyMeasurable).2
      ((h2 i).mono' (((hev a).comp (hm i)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
    exact Finset.single_le_sum (f := fun a => ξ i ω a ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have hint : ∀ i, Integrable (ξ i) μ := fun i => by
    have : MemLp (ξ i) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (hm i).aestronglyMeasurable).2 (h2 i)
    exact this.integrable (by norm_num)
  have hE : ∀ i a, (∫ ω, ξ i ω ∂μ) a = ∫ ω, ξ i ω a ∂μ := fun i a =>
    ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hint i)).symm
  have hS : ∀ a, MemLp (∑ i, fun ω => ξ i ω a) 2 μ := fun a => memLp_finset_sum' _ fun i _ => hc i a
  have hcoord : ∀ a ω, (∑ i, (ξ i ω - ∫ ω', ξ i ω' ∂μ)) a =
      (∑ i, fun ω => ξ i ω a) ω - ∫ ω', (∑ i, fun ω => ξ i ω a) ω' ∂μ := fun a ω => by
    have e1 : (∑ i, (ξ i ω - ∫ ω', ξ i ω' ∂μ)) a = ∑ i, (ξ i ω a - ∫ ω', ξ i ω' a ∂μ) := by
      refine (map_sum (EuclideanSpace.proj (𝕜 := ℝ) a) _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      change (ξ i ω - ∫ ω', ξ i ω' ∂μ) a = _
      rw [PiLp.sub_apply, hE]
    simp only [Finset.sum_apply]
    rw [e1, integral_finset_sum _ fun i _ => (hc i a).integrable (by norm_num),
      Finset.sum_sub_distrib]
  have hI : ∀ a, Integrable (fun ω => ((∑ i, fun ω => ξ i ω a) ω -
      ∫ ω', (∑ i, fun ω => ξ i ω a) ω' ∂μ) ^ 2) μ := fun a =>
    ((hS a).sub (memLp_const _)).integrable_sq
  have hfun : (fun ω => ‖∑ i, (ξ i ω - ∫ ω', ξ i ω' ∂μ)‖ ^ 2) = fun ω => ∑ a,
      ((∑ i, fun ω => ξ i ω a) ω - ∫ ω', (∑ i, fun ω => ξ i ω a) ω' ∂μ) ^ 2 := by
    funext ω; rw [hsq]; exact Finset.sum_congr rfl fun a _ => by rw [hcoord]
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun a _ => hI a, ?_⟩
  rw [integral_finset_sum _ fun a _ => hI a]
  calc _ = ∑ a, ∑ i, variance (fun ω => ξ i ω a) μ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← variance_eq_integral (hS a).1.aemeasurable]
        exact IndepFun.variance_sum (fun i _ => hc i a) fun i _ j _ hij =>
          (hind.indepFun hij).comp (hev a) (hev a)
    _ ≤ ∑ a, ∑ i, ∫ ω, ξ i ω a ^ 2 ∂μ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
        variance_le_expectation_sq (hc i a).1
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_finset_sum _ fun a _ => (hc i a).integrable_sq]
        exact integral_congr_ae (ae_of_all _ fun ω => (hsq _).symm)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma sq_le_pow_four {b : ℝ} (hb : 0 < b) (x : ℝ) : x ^ 2 ≤ (x ^ 4 / b ^ 2 + b ^ 2) / 2 := by
  rw [div_add' _ _ _ (by positivity), div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - b ^ 2)]

/-- A scalar bound for the effect of centring at the sample mean. -/
lemma drift_scalar {r b x y : ℝ} (hr : 0 < r) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = 3) :
    2 * y * (2 * x + y) ^ (ℓ - 1) ≤ r * y ^ 2 +
      (8 * ((x ^ 4 / b ^ 2 + b ^ 2) / 2) + 2 * ((y ^ 4 / b ^ 2 + b ^ 2) / 2) +
        (128 * x ^ 4 + 8 * y ^ 4)) / r := by
  set w := 2 * x + y with hw
  have hw0 : 0 ≤ w := by positivity
  have l4 : (w ^ (ℓ - 1)) ^ 2 ≤ w ^ 2 + w ^ 4 := by
    rcases hℓ with rfl | rfl
    · have : 0 ≤ w ^ 4 := by positivity
      norm_num; exact this
    · have : 0 ≤ w ^ 2 := by positivity
      norm_num [← pow_mul]; exact this
  have l5 : 2 * y * w ^ (ℓ - 1) ≤ r * y ^ 2 + (w ^ 2 + w ^ 4) / r := by
    rw [add_div' _ _ _ hr.ne', le_div_iff₀ hr]
    nlinarith [sq_nonneg (r * y - w ^ (ℓ - 1))]
  have l6 : w ^ 2 ≤ 8 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]
  have l7 : w ^ 4 ≤ 128 * x ^ 4 + 8 * y ^ 4 := by
    have := add_pow_le (by positivity : 0 ≤ 2 * x) hy 4
    norm_num at this
    rw [mul_pow] at this
    linarith
  have l8 := sq_le_pow_four hb x
  have l9 := sq_le_pow_four hb y
  refine l5.trans ?_
  gcongr
  linarith

/-- The effect of centring the scaled monomials at the sample mean. -/
lemma sum_feat_drift_le (hn : 0 < n) {b : ℝ} (hb : 0 < b) {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = 3)
    (z : Fin n → PiLp p (fun _ : Fin d => ℝ)) :
    ∑ i, ‖feat ℓ (z i) - feat ℓ (z i - (n : ℝ)⁻¹ • ∑ j, z j)‖ ≤
      ‖∑ i, (WithLp.toLp 2 (WithLp.ofLp (z i)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 / √n +
        ((5 / b ^ 2 + 136) * ∑ i, norm2 (z i) ^ 4 + 5 * n * b ^ 2) / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hrr : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  set zb := (n : ℝ)⁻¹ • ∑ j, z j with hzb
  set B := ‖∑ i, (WithLp.toLp 2 (WithLp.ofLp (z i)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 with hB
  set Q := ∑ i, norm2 (z i) ^ 4 with hQ
  have he : (WithLp.toLp 2 (WithLp.ofLp zb) : EuclideanSpace ℝ (Fin d)) =
      (n : ℝ)⁻¹ • ∑ i, WithLp.toLp 2 (WithLp.ofLp (z i)) := by
    ext l; simp [hzb, WithLp.ofLp_sum]
  have h2 : norm2 zb ^ 2 = B / n ^ 2 := by
    rw [norm2, he, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow]; ring
  have h4 : norm2 zb ^ 4 ≤ Q / n := by
    rw [norm2, he]
    exact norm_mean_pow_le fun j => (WithLp.toLp 2 (WithLp.ofLp (z j)) : EuclideanSpace ℝ (Fin d))
  have hz0 := norm2_nonneg zb
  have t1 : ∀ i, ‖feat ℓ (z i) - feat ℓ (z i - zb)‖ ≤ √n * norm2 zb ^ 2 +
      (8 * ((norm2 (z i) ^ 4 / b ^ 2 + b ^ 2) / 2) + 2 * ((Q / n / b ^ 2 + b ^ 2) / 2) +
        (128 * norm2 (z i) ^ 4 + 8 * (Q / n))) / √n := fun i => by
    have hx := norm2_nonneg (z i)
    have l1 := norm_feat_sub_le hℓ (z i) (z i - zb)
    rw [sub_sub_cancel] at l1
    have l2 : norm2 (z i - zb) ≤ norm2 (z i) + norm2 zb := by
      simp only [norm2, WithLp.ofLp_sub, WithLp.toLp_sub]; exact norm_sub_le _ _
    have l0 := norm2_nonneg (z i - zb)
    refine l1.trans (le_trans ?_ ((drift_scalar hr hb hx hz0 hℓ).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity)
    · gcongr
  refine (Finset.sum_le_sum fun i _ => t1 i).trans_eq ?_
  have e1 : (n : ℝ) * (√n * norm2 zb ^ 2) = B / √n := by
    rw [h2, eq_div_iff hr.ne']
    have : (n : ℝ) * (√n * (B / n ^ 2)) * √n = (√n * √n) * B / n := by field_simp
    rw [this, hrr]; field_simp
  have e2 : ∑ i, (8 * ((norm2 (z i) ^ 4 / b ^ 2 + b ^ 2) / 2) + 2 * ((Q / n / b ^ 2 + b ^ 2) / 2) +
      (128 * norm2 (z i) ^ 4 + 8 * (Q / n))) = (5 / b ^ 2 + 136) * Q + 5 * n * b ^ 2 := by
    have : ∀ i, 8 * ((norm2 (z i) ^ 4 / b ^ 2 + b ^ 2) / 2) + 2 * ((Q / n / b ^ 2 + b ^ 2) / 2) +
        (128 * norm2 (z i) ^ 4 + 8 * (Q / n)) = (4 / b ^ 2 + 128) * norm2 (z i) ^ 4 +
          (5 * b ^ 2 + (1 / b ^ 2 + 8) * (Q / n)) := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [Finset.sum_add_distrib, ← Finset.sum_div, e2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, e1]

/-- The expected discrepancy between population and centred sample moments of order `2` or `3`,
for normalized data. -/
lemma moment_discrepancy (hn : 0 < n) {ζ : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}
    (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ μ) (h0 : ∀ i j, ∫ ω, ζ i ω j ∂μ = 0)
    (h4 : ∀ i, Integrable (fun ω => norm2 (ζ i ω) ^ 4) μ) {b : ℝ} (hb : 0 < b)
    (hb4 : ∑ i, ∫ ω, norm2 (ζ i ω) ^ 4 ∂μ ≤ n * b ^ 4) (hu : √n * b ^ 2 ≤ 1)
    {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = 3) :
    ∃ K : Ω → ℝ, Integrable K μ ∧ ∫ ω, K ω ∂μ ≤ 150 * (√n * b ^ 2) ∧
      ∀ ω, ‖∑ i, (∫ ω', feat ℓ (ζ i ω') ∂μ -
        feat ℓ (ζ i ω - (n : ℝ)⁻¹ • ∑ j, ζ j ω))‖ ≤ K ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hr1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hrr : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  set u := √n * b ^ 2 with hudef
  have hu0 : 0 < u := mul_pos hr (pow_pos hb 2)
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have huu : u * u = n * b ^ 4 := by rw [hudef]; linear_combination b ^ 4 * hrr
  have hN := fun i ω => norm2_nonneg (ζ i ω)
  -- the truncated summands
  let T : Set (PiLp p (fun _ : Fin d => ℝ)) := {x | norm2 x ≤ 1}
  have hT : MeasurableSet T := measurableSet_le continuous_norm2.measurable measurable_const
  let φ := T.indicator (feat (p := p) (d := d) ℓ)
  have hφ : Measurable φ := (continuous_feat ℓ).measurable.indicator hT
  let U := fun i ω => φ (ζ i ω)
  have hUm : ∀ i, Measurable (U i) := fun i => hφ.comp (hm i)
  have hU2 : ∀ x, ‖φ x‖ ^ 2 ≤ norm2 x ^ 4 := fun x => by
    have hx := norm2_nonneg x
    by_cases h : x ∈ T
    · simp only [φ, Set.indicator_of_mem h]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_feat_le ℓ x) 2).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hx h (by omega)
    · simp only [φ, Set.indicator_of_notMem h, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
  have hR : ∀ x, ‖feat ℓ x - φ x‖ ≤ norm2 x ^ 4 := fun x => by
    have hx := norm2_nonneg x
    by_cases h : x ∈ T
    · simp only [φ, Set.indicator_of_mem h, sub_self, norm_zero]; positivity
    · simp only [φ, Set.indicator_of_notMem h, sub_zero]
      exact (norm_feat_le ℓ x).trans (pow_le_pow_right₀ (not_le.1 h).le (by omega))
  have hUi2 : ∀ i, Integrable (fun ω => ‖U i ω‖ ^ 2) μ := fun i =>
    (h4 i).mono' ((hUm i).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hU2 _)
  obtain ⟨hA, hA'⟩ := second_moment_sum hUm (hind.comp (fun _ => φ) fun _ => hφ) hUi2
  have hUi : ∀ i, Integrable (U i) μ := fun i =>
    ((memLp_two_iff_integrable_sq_norm (hUm i).aestronglyMeasurable).2 (hUi2 i)).integrable
      (by norm_num)
  have hRi : ∀ i, Integrable (fun ω => feat ℓ (ζ i ω) - U i ω) μ := fun i =>
    (h4 i).mono' ((((continuous_feat ℓ).measurable.comp (hm i)).sub (hUm i)).aestronglyMeasurable)
      (ae_of_all _ fun ω => hR _)
  have hfe : ∀ i, ∫ ω, feat ℓ (ζ i ω) ∂μ = ∫ ω, U i ω ∂μ + ∫ ω, (feat ℓ (ζ i ω) - U i ω) ∂μ :=
    fun i => by
      rw [← integral_add (hUi i) (hRi i)]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp)
  have hRE : ∀ i, ‖∫ ω, (feat ℓ (ζ i ω) - U i ω) ∂μ‖ ≤ ∫ ω, norm2 (ζ i ω) ^ 4 ∂μ := fun i =>
    norm_integral_le_of_norm_le (h4 i) (ae_of_all _ fun ω => hR _)
  -- the sample mean
  let e : PiLp p (fun _ : Fin d => ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun x => WithLp.toLp 2 (WithLp.ofLp x)
  have hec : Continuous e := (PiLp.continuous_toLp 2 _).comp (PiLp.continuous_ofLp p _)
  have h2i : ∀ i, Integrable (fun ω => norm2 (ζ i ω) ^ 2) μ := fun i =>
    ((integrable_const (1 : ℝ)).add (h4 i)).mono'
      ((continuous_norm2.measurable.comp (hm i)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (norm2 (ζ i ω) ^ 2 - 1)])
  obtain ⟨hB, hB'⟩ := second_moment_sum (ξ := fun i ω => e (ζ i ω))
    (fun i => hec.measurable.comp (hm i)) (hind.comp (fun _ => e) fun _ => hec.measurable) h2i
  have he0 : ∀ i, ∫ ω, e (ζ i ω) ∂μ = 0 := fun i => by
    have hi : Integrable (fun ω => e (ζ i ω)) μ :=
      ((memLp_two_iff_integrable_sq_norm (hec.measurable.comp (hm i)).aestronglyMeasurable).2
        (h2i i)).integrable (by norm_num)
    ext j
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hi).symm.trans (h0 i j)
  simp only [he0, sub_zero] at hB hB'
  let A2 := fun ω => ‖∑ i, (U i ω - ∫ ω', U i ω' ∂μ)‖ ^ 2
  let B2 := fun ω => ‖∑ i, e (ζ i ω)‖ ^ 2
  let Q := fun ω => ∑ i, norm2 (ζ i ω) ^ 4
  let E0 := ∑ i, ∫ ω, norm2 (ζ i ω) ^ 4 ∂μ
  have hQ : Integrable Q μ := integrable_finset_sum _ fun i _ => h4 i
  have hQ' : ∫ ω, Q ω ∂μ = E0 := integral_finset_sum _ fun i _ => h4 i
  have hE0 : E0 ≤ u * u := by rw [huu]; exact hb4
  have hE1 : u * u ≤ u := by nlinarith
  have hsqb : ∀ x : ℝ, x ^ 2 ≤ (x ^ 4 / b ^ 2 + b ^ 2) / 2 := fun x => sq_le_pow_four hb x
  have hB2 : ∫ ω, B2 ω ∂μ ≤ n * b ^ 2 := by
    refine hB'.trans ?_
    have h5 : ∀ i, ∫ ω, ‖e (ζ i ω)‖ ^ 2 ∂μ ≤ (∫ ω, norm2 (ζ i ω) ^ 4 ∂μ) / b ^ 2 / 2 + b ^ 2 / 2 :=
      fun i => by
        calc _ ≤ ∫ ω, (norm2 (ζ i ω) ^ 4 / b ^ 2 / 2 + b ^ 2 / 2) ∂μ :=
              integral_mono (h2i i) (((h4 i).div_const _ |>.div_const _).add (integrable_const _))
                fun ω => (hsqb _).trans_eq (by ring)
          _ = _ := by
              rw [integral_add ((h4 i).div_const _ |>.div_const _) (integrable_const _),
                integral_div, integral_div]; simp
    refine (Finset.sum_le_sum fun i _ => h5 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h6 : E0 / b ^ 2 ≤ n * b ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; exact hb4.trans_eq (by ring)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change E0 / b ^ 2 / 2 + _ ≤ _
    linarith
  let K := fun ω => (A2 ω / u + u) / 2 + (Q ω + E0) + (B2 ω / √n +
    ((5 / b ^ 2 + 136) * Q ω + 5 * n * b ^ 2) / √n)
  have i1 : Integrable (fun ω => (A2 ω / u + u) / 2) μ :=
    ((hA.div_const u).add (integrable_const u)).div_const 2
  have i2 : Integrable (fun ω => Q ω + E0) μ := hQ.add (integrable_const _)
  have i3 : Integrable (fun ω => B2 ω / √n) μ := hB.div_const _
  have i4' : Integrable (fun ω => (5 / b ^ 2 + 136) * Q ω + 5 * n * b ^ 2) μ :=
    (hQ.const_mul _).add (integrable_const _)
  have i4 : Integrable (fun ω => ((5 / b ^ 2 + 136) * Q ω + 5 * n * b ^ 2) / √n) μ :=
    i4'.div_const _
  refine ⟨K, (i1.add i2).add (i3.add i4), ?_, fun ω => ?_⟩
  · have hK : ∫ ω, K ω ∂μ = ((∫ ω, A2 ω ∂μ) / u + u) / 2 + (E0 + E0) + ((∫ ω, B2 ω ∂μ) / √n +
        ((5 / b ^ 2 + 136) * E0 + 5 * n * b ^ 2) / √n) := by
      simp only [K]
      have e1 := integral_add (i1.add i2) (i3.add i4)
      simp only [Pi.add_apply] at e1
      rw [e1, integral_add i1 i2, integral_add i3 i4,
        integral_div, integral_add (hA.div_const u) (integrable_const u), integral_div,
        integral_add hQ (integrable_const _), hQ', integral_div, integral_div,
        integral_add (hQ.const_mul _) (integrable_const _),
        integral_const_mul (5 / b ^ 2 + 136) Q, hQ']
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    have j1 : (∫ ω, A2 ω ∂μ) / u ≤ u := by
      rw [div_le_iff₀ hu0]
      refine hA'.trans (le_trans ?_ hE0)
      exact Finset.sum_le_sum fun i _ => integral_mono (hUi2 i) (h4 i) fun ω => hU2 _
    have j2 : (∫ ω, B2 ω ∂μ) / √n ≤ u := by
      rw [div_le_iff₀ hr]
      exact hB2.trans_eq (by rw [hudef]; linear_combination -(b ^ 2) * hrr)
    have j3 : ((5 / b ^ 2 + 136) * E0 + 5 * n * b ^ 2) / √n ≤ 146 * u := by
      rw [div_le_iff₀ hr]
      have e1 : 146 * u * √n = 146 * (n * b ^ 2) := by
        rw [hudef]; linear_combination 146 * b ^ 2 * hrr
      have e2 : (5 / b ^ 2 + 136) * E0 ≤ (5 / b ^ 2 + 136) * (n * b ^ 4) :=
        mul_le_mul_of_nonneg_left hb4 (by positivity)
      have e3 : (5 / b ^ 2 + 136) * (n * b ^ 4) = 5 * (n * b ^ 2) + 136 * (n * b ^ 2) * b ^ 2 := by
        field_simp
      have e4 : (n * b ^ 2) * b ^ 2 ≤ n * b ^ 2 := mul_le_of_le_one_right (by positivity) hb2
      rw [e1]; linarith
    rw [hK]; linarith
  · set zb := (n : ℝ)⁻¹ • ∑ j, ζ j ω with hzb
    have s1 : ‖∑ i, (U i ω - ∫ ω', U i ω' ∂μ)‖ ≤ (A2 ω / u + u) / 2 := by
      set v := ‖∑ i, (U i ω - ∫ ω', U i ω' ∂μ)‖ with hv
      change v ≤ (v ^ 2 / u + u) / 2
      rw [div_add' _ _ _ hu0.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (v - u)]
    have s2 : ∑ i, (‖feat ℓ (ζ i ω) - U i ω‖ + ‖∫ ω, (feat ℓ (ζ i ω) - U i ω) ∂μ‖) ≤ Q ω + E0 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum fun i _ => hR _) (Finset.sum_le_sum fun i _ => hRE i)
    have s3 : ∑ i, ‖feat ℓ (ζ i ω) - feat ℓ (ζ i ω - zb)‖ ≤
        B2 ω / √n + ((5 / b ^ 2 + 136) * Q ω + 5 * n * b ^ 2) / √n :=
      sum_feat_drift_le hn hb hℓ fun i => ζ i ω
    calc _ = ‖-(∑ i, (U i ω - ∫ ω', U i ω' ∂μ)) -
          ∑ i, ((feat ℓ (ζ i ω) - U i ω) - ∫ ω, (feat ℓ (ζ i ω) - U i ω) ∂μ) +
          ∑ i, (feat ℓ (ζ i ω) - feat ℓ (ζ i ω - zb))‖ := by
          congr 1
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfe i]; abel
      _ ≤ ‖∑ i, (U i ω - ∫ ω', U i ω' ∂μ)‖ +
          ∑ i, (‖feat ℓ (ζ i ω) - U i ω‖ + ‖∫ ω, (feat ℓ (ζ i ω) - U i ω) ∂μ‖) +
          ∑ i, ‖feat ℓ (ζ i ω) - feat ℓ (ζ i ω - zb)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
            (norm_sum_le _ _))
          · rw [norm_neg]
          · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sub_le _ _)
      _ ≤ K ω := add_le_add (add_le_add s1 s2) s3

end HigherOrderYurinskii
