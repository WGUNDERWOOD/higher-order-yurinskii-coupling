import HigherOrderYurinskii.BootstrapBorel
import HigherOrderYurinskii.BootstrapDelta

/-! The averaged Borel set approximation for a general resampling scheme. Conditional on the data
`x`, the `i`th bootstrap summand is `h i x wᵢ`, with `w₁, …, wₙ` independent of each other and of
the data. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

section prod
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

omit [IsProbabilityMeasure μ₁] in
lemma integral_prod_left_fun {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Ω₁ → G} (hf : AEStronglyMeasurable f μ₁) :
    ∫ z, f z.1 ∂(μ₁.prod μ₂) = ∫ x, f x ∂μ₁ := by
  have h := (measurePreserving_fst (μ := μ₁) (ν := μ₂)).map_eq
  rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable (by rwa [h]), h]

lemma integral_prod_right_fun {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Ω₂ → G} (hf : AEStronglyMeasurable f μ₂) :
    ∫ z, f z.2 ∂(μ₁.prod μ₂) = ∫ x, f x ∂μ₂ := by
  have h := (measurePreserving_snd (μ := μ₁) (ν := μ₂)).map_eq
  rw [← integral_map (φ := Prod.snd) measurable_snd.aemeasurable (by rwa [h]), h]

lemma iIndepFun_comp_measurePreserving {Ω Ω' β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {n : ℕ} {X : Fin n → Ω → β} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X μ) {f : Ω' → Ω} (hf : MeasurePreserving f μ' μ) :
    iIndepFun (fun i ω => X i (f ω)) μ' := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => X i (f ω))
    fun i => ((hX i).comp hf.measurable).aemeasurable).2 ?_
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 h
  have h2 : ∀ i, μ'.map (fun ω => X i (f ω)) = μ.map (X i) := fun i => by
    rw [← hf.map_eq, Measure.map_map (hX i) hf.measurable]; rfl
  simp_rw [h2]
  rw [← h1, ← hf.map_eq, Measure.map_map (measurable_pi_lambda _ hX) hf.measurable]; rfl

omit [IsProbabilityMeasure μ₁] in
lemma measureReal_prod_eq_integral {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    (μ₁.prod μ₂).real A = ∫ x, μ₂.real (Prod.mk x ⁻¹' A) ∂μ₁ := by
  rw [Measure.real, Measure.prod_apply hA]
  exact (integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)).symm

lemma measurable_measureReal_section {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    Measurable fun x => μ₂.real (Prod.mk x ⁻¹' A) :=
  (measurable_measure_prodMk_left hA).ennreal_toReal

end prod

variable {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Borel set approximation for summands on two probability spaces. -/
lemma borel_two_space {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Fin n → Ω₁ → PiLp p (fun _ : Fin d => ℝ)} {Y : Fin n → Ω₂ → PiLp p (fun _ : Fin d => ℝ)}
    (hn : 0 < n) (hd : 0 < d) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXi : iIndepFun X μ₁) (hYi : iIndepFun Y μ₂)
    (hX4 : ∀ i, Integrable (fun ω => norm2 (X i ω) ^ 4) μ₁)
    (hY4 : ∀ i, Integrable (fun ω => norm2 (Y i ω) ^ 4) μ₂)
    (hX0 : ∀ i j, ∫ ω, X i ω j ∂μ₁ = 0) (hY0 : ∀ i j, ∫ ω, Y i ω j ∂μ₂ = 0)
    {k : ℕ} (hk : k = 2 ∨ k = 3) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {A : Set (PiLp p (fun _ : Fin d => ℝ))} (hA : MeasurableSet A) :
    μ₁.real {ω | partialSum X ω ∈ A} -
        μ₂.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} ≤
      2 * Real.exp (-t ^ 2 / 2) +
        130 * ((phi p d t / η) ^ k * a ^ k * b ^ γ / η ^ γ) *
          ∑ i, (1 + (∫ ω, norm2 (X i ω) ^ 4 ∂μ₁ + ∫ ω, norm2 (Y i ω) ^ 4 ∂μ₂) / a ^ 4 +
            (∫ ω, ‖X i ω‖ ^ 4 ∂μ₁ + ∫ ω, ‖Y i ω‖ ^ 4 ∂μ₂) / b ^ 4) +
        1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k, ‖∑ i, (∫ ω, feat ℓ ((phi p d t / η) • X i ω) ∂μ₁ -
          ∫ ω, feat ℓ ((phi p d t / η) • Y i ω) ∂μ₂)‖ := by
  have m1 := measurePreserving_fst (μ := μ₁) (ν := μ₂)
  have m2 := measurePreserving_snd (μ := μ₁) (ν := μ₂)
  have mn : ∀ q : ℕ, Measurable fun x : PiLp p (fun _ : Fin d => ℝ) => norm2 x ^ q := fun q =>
    continuous_norm2.measurable.pow_const q
  have mc : ∀ j, Measurable fun x : PiLp p (fun _ : Fin d => ℝ) => x j := fun j =>
    (PiLp.continuous_apply p _ j).measurable
  have mf : ∀ (ℓ : ℕ) (s : ℝ), Measurable fun x : PiLp p (fun _ : Fin d => ℝ) => feat ℓ (s • x) :=
    fun ℓ s => ((continuous_feat ℓ).comp (continuous_const_smul s)).measurable
  have mm : Measurable fun x : PiLp p (fun _ : Fin d => ℝ) => ‖x‖ ^ 4 := measurable_norm.pow_const 4
  have main := borel_fourth (μ := μ₁.prod μ₂) (X := fun i z => X i z.1) (Y := fun i z => Y i z.2)
    hn hd (fun i => (hX i).comp measurable_fst) (fun i => (hY i).comp measurable_snd)
    (iIndepFun_comp_measurePreserving hX hXi m1) (iIndepFun_comp_measurePreserving hY hYi m2)
    (fun i => m1.integrable_comp_of_integrable (hX4 i))
    (fun i => m2.integrable_comp_of_integrable (hY4 i))
    (fun i j => (integral_prod_left_fun ((mc j).comp (hX i)).aestronglyMeasurable).trans (hX0 i j))
    (fun i j => (integral_prod_right_fun ((mc j).comp (hY i)).aestronglyMeasurable).trans (hY0 i j))
    hk hγ0 hγ1 ha hb ht hη hA
  have hT : MeasurableSet (Metric.thickening (3 * η) A) := Metric.isOpen_thickening.measurableSet
  have e1 : (μ₁.prod μ₂).real {z | partialSum (fun i z => X i z.1) z ∈ A} =
      μ₁.real {ω | partialSum X ω ∈ A} := by
    have hs : MeasurableSet {ω | partialSum X ω ∈ A} := measurable_partialSum hX hA
    rw [Measure.real, Measure.real, ← m1.measure_preimage hs.nullMeasurableSet]; rfl
  have e2 : (μ₁.prod μ₂).real {z | partialSum (fun i z => Y i z.2) z ∈ Metric.thickening (3 * η) A} =
      μ₂.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} := by
    have hs : MeasurableSet {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} :=
      measurable_partialSum hY hT
    rw [Measure.real, Measure.real, ← m2.measure_preimage hs.nullMeasurableSet]; rfl
  have e3 : ∀ i, fourth (μ₁.prod μ₂) (fun i z => X i z.1) (fun i z => Y i z.2) a b i =
      1 + (∫ ω, norm2 (X i ω) ^ 4 ∂μ₁ + ∫ ω, norm2 (Y i ω) ^ 4 ∂μ₂) / a ^ 4 +
        (∫ ω, ‖X i ω‖ ^ 4 ∂μ₁ + ∫ ω, ‖Y i ω‖ ^ 4 ∂μ₂) / b ^ 4 := fun i => by
    rw [fourth, integral_prod_left_fun (f := fun ω => norm2 (X i ω) ^ 4)
      ((mn 4).comp (hX i)).aestronglyMeasurable,
      integral_prod_right_fun (f := fun ω => norm2 (Y i ω) ^ 4)
      ((mn 4).comp (hY i)).aestronglyMeasurable,
      integral_prod_left_fun (f := fun ω => ‖X i ω‖ ^ 4) (mm.comp (hX i)).aestronglyMeasurable,
      integral_prod_right_fun (f := fun ω => ‖Y i ω‖ ^ 4) (mm.comp (hY i)).aestronglyMeasurable]
  have e4 : ∀ ℓ i, ∫ z, feat ℓ ((phi p d t / η) • X i z.1) ∂(μ₁.prod μ₂) =
      ∫ ω, feat ℓ ((phi p d t / η) • X i ω) ∂μ₁ := fun ℓ i =>
    integral_prod_left_fun (f := fun ω => feat ℓ ((phi p d t / η) • X i ω))
      ((mf ℓ _).comp (hX i)).aestronglyMeasurable
  have e5 : ∀ ℓ i, ∫ z, feat ℓ ((phi p d t / η) • Y i z.2) ∂(μ₁.prod μ₂) =
      ∫ ω, feat ℓ ((phi p d t / η) • Y i ω) ∂μ₂ := fun ℓ i =>
    integral_prod_right_fun (f := fun ω => feat ℓ ((phi p d t / η) • Y i ω))
      ((mf ℓ _).comp (hY i)).aestronglyMeasurable
  rw [e1, e2] at main
  simp_rw [e3, e4, e5] at main
  exact main

/-- The mean of a vector of data points. -/
noncomputable def mean (x : Fin n → PiLp p (fun _ : Fin d => ℝ)) : PiLp p (fun _ : Fin d => ℝ) :=
  (n : ℝ)⁻¹ • ∑ i, x i

/-- A resampling scheme whose conditional moments match the centred sample moments. -/
structure Scheme {E : Type*} [MeasurableSpace E] (θ : Fin n → Measure E)
    (h : Fin n → (Fin n → PiLp p (fun _ : Fin d => ℝ)) → E → PiLp p (fun _ : Fin d => ℝ))
    (k : ℕ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (θ i)
  meas : ∀ i, Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × E => h i q.1 q.2
  int4 : ∀ i x, Integrable (fun w => norm2 (h i x w) ^ 4) (θ i)
  zero : ∀ i x j, ∫ w, h i x w j ∂(θ i) = 0
  feat : ∀ ℓ ∈ Finset.Icc 2 k, ∀ x (s : ℝ),
    ∑ i, ∫ w, feat ℓ (s • h i x w) ∂(θ i) = ∑ i, HigherOrderYurinskii.feat ℓ (s • (x i - mean x))
  four2 : ∀ x, ∑ i, ∫ w, norm2 (h i x w) ^ 4 ∂(θ i) ≤ 16 * ∑ i, norm2 (x i - mean x) ^ 4
  four : ∀ x, ∑ i, ∫ w, ‖h i x w‖ ^ 4 ∂(θ i) ≤ 16 * ∑ i, ‖x i - mean x‖ ^ 4

lemma sum_norm2_sub_mean_le (hn : 0 < n) (z : Fin n → PiLp p (fun _ : Fin d => ℝ)) :
    ∑ i, norm2 (z i - mean z) ^ 4 ≤ 16 * ∑ i, norm2 (z i) ^ 4 := by
  have h := sum_norm_sub_mean_pow_le hn
    fun i => (WithLp.toLp 2 (WithLp.ofLp (z i)) : EuclideanSpace ℝ (Fin d))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [norm2]
  congr 2
  ext l; simp [mean, WithLp.ofLp_sum]

lemma sub_mean_shift (hn : 0 < n) (x : Fin n → PiLp p (fun _ : Fin d => ℝ))
    (m : PiLp p (fun _ : Fin d => ℝ)) (i : Fin n) :
    x i - mean x = (x i - m) - mean fun j => x j - m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : mean (fun j => x j - m) = mean x - m := by
    rw [mean, mean, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [this]; abel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)} {m : PiLp p (fun _ : Fin d => ℝ)}

/-- The averaged Borel set approximation for a resampling scheme. -/
theorem scheme_borel (hn : 0 < n) (hd : 0 < d) (hX : ∀ i, Measurable (X i)) (hXi : iIndepFun X μ)
    (hm : ∀ i, ∫ ω, X i ω ∂μ = m) (hX4 : ∀ i, Integrable (fun ω => norm2 (X i ω - m) ^ 4) μ)
    {k : ℕ} (hk : k = 2 ∨ k = 3) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {E : Type*} [MeasurableSpace E] {θ : Fin n → Measure E}
    {h : Fin n → (Fin n → PiLp p (fun _ : Fin d => ℝ)) → E → PiLp p (fun _ : Fin d => ℝ)}
    (hS : Scheme θ h k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hXa : ∑ i, ∫ ω, norm2 (X i ω - m) ^ 4 ∂μ ≤ n * a ^ 4)
    (hXb : ∑ i, ∫ ω, ‖X i ω - m‖ ^ 4 ∂μ ≤ n * b ^ 4) {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {A B : Set ((Fin n → PiLp p (fun _ : Fin d => ℝ)) × PiLp p (fun _ : Fin d => ℝ))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x s u, (x, s) ∈ A → dist s u < 3 * η → (x, u) ∈ B) :
    ((μ.map fun ω i => X i ω).prod (μ.map (partialSum fun i ω => X i ω - m))).real A -
        ((μ.map fun ω i => X i ω).prod (Measure.pi θ)).real
          {q | (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B} ≤
      2 * Real.exp (-t ^ 2 / 2) +
        66950 * n * ((phi p d t / η) ^ k * a ^ k * b ^ γ / η ^ γ) +
        150 * (√n * (phi p d t / η * a) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hS.prob
  set s := phi p d t / η with hs
  have hs0 : 0 < s := div_pos (phi_pos hd ht.le) hη
  have hbγ := Real.rpow_pos_of_pos hb γ
  have hηγ := Real.rpow_pos_of_pos hη γ
  set Λ := s ^ k * a ^ k * b ^ γ / η ^ γ with hΛ
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  set u := √n * (s * a) ^ 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hDm : Measurable fun ω i => X i ω := measurable_pi_lambda _ hX
  let Z : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ) := fun i ω => X i ω - m
  have hZ : ∀ i, Measurable (Z i) := fun i => (hX i).sub_const m
  have hZi : iIndepFun Z μ := hXi.comp (fun _ x => x - m) fun _ => measurable_id.sub_const m
  have hSm : Measurable (partialSum Z) := measurable_partialSum hZ
  have pD : IsProbabilityMeasure (μ.map fun ω i => X i ω) :=
    Measure.isProbabilityMeasure_map hDm.aemeasurable
  have pS : IsProbabilityMeasure (μ.map (partialSum Z)) :=
    Measure.isProbabilityMeasure_map hSm.aemeasurable
  change ((μ.map fun ω i => X i ω).prod (μ.map (partialSum Z))).real A - _ ≤ _
  rcases le_or_gt u 1 with hu1 | hu1
  swap
  · have h1 := measureReal_le_one
      (μ := (μ.map fun ω i => X i ω).prod (μ.map (partialSum Z))) (s := A)
    have h2 := measureReal_nonneg (μ := (μ.map fun ω i => X i ω).prod (Measure.pi θ))
      (s := {q | (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B})
    have h3 := Real.exp_pos (-t ^ 2 / 2)
    have h4 : 0 ≤ 66950 * n * Λ := by positivity
    linarith
  have hmsum : Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × (Fin n → E) =>
      (q.1, ∑ i, h i q.1 (q.2 i)) :=
    measurable_fst.prodMk (Finset.measurable_sum _ fun i _ =>
      (hS.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hB' : MeasurableSet {q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × (Fin n → E) |
      (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B} := hmsum hB
  rw [measureReal_prod_eq_integral hA, measureReal_prod_eq_integral hB',
    integral_map hDm.aemeasurable (measurable_measureReal_section hA).aestronglyMeasurable,
    integral_map hDm.aemeasurable (measurable_measureReal_section hB').aestronglyMeasurable]
  -- moments of the data
  have hZn := fun i => integrable_norm_four (hZ i) (hX4 i)
  have hZint : ∀ i, Integrable (Z i) μ := fun i =>
    ((integrable_const (1 : ℝ)).add (hZn i)).mono' (hZ i).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Pi.add_apply]
        nlinarith [sq_nonneg (‖Z i ω‖ ^ 2 - 1), sq_nonneg (‖Z i ω‖ - 1), norm_nonneg (Z i ω)])
  have hZ0 : ∀ i j, ∫ ω, Z i ω j ∂μ = 0 := fun i j => by
    have h1 : Integrable (X i) μ := by
      have := (hZint i).add (integrable_const m)
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [Z]
    have h2 : ∫ ω, Z i ω ∂μ = 0 := by
      simp only [Z]
      rw [integral_sub h1 (integrable_const m), hm]; simp
    have h3 := (PiLp.proj (𝕜 := ℝ) p (fun _ : Fin d => ℝ) j).integral_comp_comm (hZint i)
    refine h3.trans ?_
    rw [h2, map_zero]
  -- the discrepancy term
  have hζ4 : ∀ i, Integrable (fun ω => norm2 (s • Z i ω) ^ 4) μ := fun i => by
    simp_rw [norm2_smul, mul_pow]; exact (hX4 i).const_mul _
  have hdisc : ∀ ℓ : ℕ, (ℓ = 2 ∨ ℓ = 3) → ∃ K : Ω → ℝ, Integrable K μ ∧
      ∫ ω, K ω ∂μ ≤ 150 * u ∧ ∀ ω, ‖∑ i, (∫ ω', feat ℓ (s • Z i ω') ∂μ -
        feat ℓ (s • Z i ω - (n : ℝ)⁻¹ • ∑ j, s • Z j ω))‖ ≤ K ω := fun ℓ hℓ => by
    refine moment_discrepancy hn (ζ := fun i ω => s • Z i ω) (fun i => (hZ i).const_smul s)
      (hZi.comp (fun _ x => s • x) fun _ => measurable_const_smul s) (fun i j => ?_) hζ4
      (mul_pos hs0 ha) ?_ hu1 hℓ
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [integral_const_mul, hZ0, mul_zero]
    · simp_rw [norm2_smul, mul_pow, integral_const_mul]
      rw [← Finset.mul_sum, abs_of_pos hs0]
      exact (mul_le_mul_of_nonneg_left hXa (by positivity)).trans_eq (by ring)
  choose! K hK1 hK2 hK3 using hdisc
  let J : Ω → ℝ := fun ω => 3 * n + (256 / a ^ 4 * ∑ i, norm2 (Z i ω) ^ 4 +
    256 / b ^ 4 * ∑ i, ‖Z i ω‖ ^ 4)
  have iJ2 : Integrable (fun ω => 256 / a ^ 4 * ∑ i, norm2 (Z i ω) ^ 4) μ :=
    (integrable_finset_sum _ fun i _ => hX4 i).const_mul _
  have iJp : Integrable (fun ω => 256 / b ^ 4 * ∑ i, ‖Z i ω‖ ^ 4) μ :=
    (integrable_finset_sum _ fun i _ => hZn i).const_mul _
  have iJ : Integrable J μ := (integrable_const _).add (iJ2.add iJp)
  have hJ : ∫ ω, J ω ∂μ ≤ 515 * n := by
    have e1 : ∫ ω, J ω ∂μ = 3 * n + (256 / a ^ 4 * ∑ i, ∫ ω, norm2 (Z i ω) ^ 4 ∂μ +
        256 / b ^ 4 * ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂μ) := by
      simp only [J]
      have := integral_const_add_fun (μ := μ) (iJ2.add iJp) (3 * n)
      simp only [Pi.add_apply] at this
      rw [this, integral_add iJ2 iJp, integral_const_mul, integral_const_mul,
        integral_finset_sum _ fun i _ => hX4 i, integral_finset_sum _ fun i _ => hZn i]
    have e2 : 256 / a ^ 4 * ∑ i, ∫ ω, norm2 (Z i ω) ^ 4 ∂μ ≤ 256 * n :=
      (mul_le_mul_of_nonneg_left hXa (by positivity)).trans_eq (by field_simp)
    have e3 : 256 / b ^ 4 * ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂μ ≤ 256 * n :=
      (mul_le_mul_of_nonneg_left hXb (by positivity)).trans_eq (by field_simp)
    rw [e1]; linarith
  let G : Ω → ℝ := fun ω => 2 * Real.exp (-t ^ 2 / 2) +
    (130 * Λ * J ω + 1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k, K ℓ ω)
  have hℓk : ∀ ℓ ∈ Finset.Icc 2 k, ℓ = 2 ∨ ℓ = 3 := fun ℓ hℓ => by
    rw [Finset.mem_Icc] at hℓ; omega
  have iK : Integrable (fun ω => ∑ ℓ ∈ Finset.Icc 2 k, K ℓ ω) μ :=
    integrable_finset_sum _ fun ℓ hℓ => hK1 ℓ (hℓk ℓ hℓ)
  have iG' : Integrable (fun ω => 130 * Λ * J ω + 1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k, K ℓ ω) μ :=
    (iJ.const_mul _).add (iK.const_mul _)
  have iG : Integrable G μ := (integrable_const _).add iG'
  have hbdd : ∀ {F : Ω → ℝ}, Measurable F → (∀ ω, 0 ≤ F ω) → (∀ ω, F ω ≤ 1) → Integrable F μ :=
    fun hF h0 h1 => (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h0 ω)]; exact h1 ω)
  have i1 := hbdd ((measurable_measureReal_section (μ₂ := μ.map (partialSum Z)) hA).comp hDm)
    (fun _ => measureReal_nonneg) fun _ => measureReal_le_one
  have i2 := hbdd ((measurable_measureReal_section (μ₂ := Measure.pi θ) hB').comp hDm)
    (fun _ => measureReal_nonneg) fun _ => measureReal_le_one
  simp only [Function.comp_def] at i1 i2
  rw [← integral_sub i1 i2]
  have hpt : ∀ ω, (μ.map (partialSum Z)).real (Prod.mk (fun i => X i ω) ⁻¹' A) -
      (Measure.pi θ).real (Prod.mk (fun i => X i ω) ⁻¹'
        {q | (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B}) ≤ G ω := fun ω => by
    set x : Fin n → PiLp p (fun _ : Fin d => ℝ) := fun i => X i ω with hx
    have hAx : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
    have hhm : ∀ i, Measurable (h i x) := fun i => (hS.meas i).comp measurable_prodMk_left
    let Y : Fin n → (Fin n → E) → PiLp p (fun _ : Fin d => ℝ) := fun i w => h i x (w i)
    have hY : ∀ i, Measurable (Y i) := fun i => (hhm i).comp (measurable_pi_apply i)
    have hev := fun i => measurePreserving_eval θ i
    have ev : ∀ {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] (i) (f : E → G'),
        AEStronglyMeasurable f (θ i) → ∫ w, f (w i) ∂(Measure.pi θ) = ∫ w, f w ∂(θ i) :=
      fun i f hf => by
        have h := (hev i).map_eq
        rw [← integral_map (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
          (by rwa [h]), h]
    have main := borel_two_space (μ₁ := μ) (μ₂ := Measure.pi θ) (X := Z) (Y := Y) hn hd hZ hY hZi
      (iIndepFun_pi (X := fun i => h i x) fun i => (hhm i).aemeasurable) hX4
      (fun i => (hev i).integrable_comp_of_integrable (hS.int4 i x)) hZ0
      (fun i j => (ev i (fun w => h i x w j)
        (((PiLp.continuous_apply p _ j).measurable.comp (hhm i)).aestronglyMeasurable)).trans
          (hS.zero i x j)) hk hγ0 hγ1 ha hb ht hη hAx
    rw [← hs, ← hΛ] at main
    have e1 : (μ.map (partialSum Z)).real (Prod.mk x ⁻¹' A) =
        μ.real {ω | partialSum Z ω ∈ Prod.mk x ⁻¹' A} := map_measureReal_apply hSm hAx
    have e2 : (Measure.pi θ).real {w | partialSum Y w ∈ Metric.thickening (3 * η) (Prod.mk x ⁻¹' A)}
        ≤ (Measure.pi θ).real (Prod.mk x ⁻¹' {q | (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B}) := by
      refine measureReal_mono fun w hw => ?_
      obtain ⟨v, hv, hvw⟩ := Metric.mem_thickening_iff.1 hw
      exact hAB x v _ hv (by rwa [dist_comm])
    have e3 : ∀ i, ∫ w, norm2 (Y i w) ^ 4 ∂(Measure.pi θ) = ∫ w, norm2 (h i x w) ^ 4 ∂(θ i) :=
      fun i => ev i (fun w => norm2 (h i x w) ^ 4)
        ((continuous_norm2.measurable.comp (hhm i)).pow_const 4).aestronglyMeasurable
    have e4 : ∀ i, ∫ w, ‖Y i w‖ ^ 4 ∂(Measure.pi θ) = ∫ w, ‖h i x w‖ ^ 4 ∂(θ i) :=
      fun i => ev i (fun w => ‖h i x w‖ ^ 4) ((hhm i).norm.pow_const 4).aestronglyMeasurable
    have e5 : ∀ ℓ i, ∫ w, feat ℓ (s • Y i w) ∂(Measure.pi θ) = ∫ w, feat ℓ (s • h i x w) ∂(θ i) :=
      fun ℓ i => ev i (fun w => feat ℓ (s • h i x w))
        (((continuous_feat ℓ).comp (continuous_const_smul s)).measurable.comp
          (hhm i)).aestronglyMeasurable
    have hshift : ∀ i, x i - mean x = Z i ω - mean fun j => Z j ω := sub_mean_shift hn x m
    have b1 : ∑ i, (1 + (∫ ω, norm2 (Z i ω) ^ 4 ∂μ + ∫ w, norm2 (Y i w) ^ 4 ∂(Measure.pi θ)) / a ^ 4 +
        (∫ ω, ‖Z i ω‖ ^ 4 ∂μ + ∫ w, ‖Y i w‖ ^ 4 ∂(Measure.pi θ)) / b ^ 4) ≤ J ω := by
      simp_rw [e3, e4]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have c1 := (hS.four2 x).trans (mul_le_mul_of_nonneg_left
        (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by rw [hshift])
          (sum_norm2_sub_mean_le hn fun j => Z j ω)) (by norm_num))
      have c2 := (hS.four x).trans (mul_le_mul_of_nonneg_left
        (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by rw [hshift]; rfl)
          (sum_norm_sub_mean_pow_le hn fun j => Z j ω)) (by norm_num))
      have c3 : (∑ i, ∫ ω, norm2 (Z i ω) ^ 4 ∂μ + ∑ i, ∫ w, norm2 (h i x w) ^ 4 ∂(θ i)) / a ^ 4 ≤
          n + 256 / a ^ 4 * ∑ i, norm2 (Z i ω) ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (add_le_add hXa c1).trans_eq ?_
        field_simp; ring
      have c4 : (∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂μ + ∑ i, ∫ w, ‖h i x w‖ ^ 4 ∂(θ i)) / b ^ 4 ≤
          n + 256 / b ^ 4 * ∑ i, ‖Z i ω‖ ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (add_le_add hXb c2).trans_eq ?_
        field_simp; ring
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, J]
      linarith
    have b2 : ∑ ℓ ∈ Finset.Icc 2 k, ‖∑ i, (∫ ω, feat ℓ (s • Z i ω) ∂μ -
        ∫ w, feat ℓ (s • Y i w) ∂(Measure.pi θ))‖ ≤ ∑ ℓ ∈ Finset.Icc 2 k, K ℓ ω := by
      refine Finset.sum_le_sum fun ℓ hℓ => le_trans (le_of_eq ?_) (hK3 ℓ (hℓk ℓ hℓ) ω)
      simp_rw [e5]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hS.feat ℓ hℓ x s]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hshift, smul_sub, mean, smul_comm s, Finset.smul_sum]
    have b3 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 130 * Λ)
    rw [e1]
    simp only [G]
    linarith
  refine (integral_mono (i1.sub i2) iG hpt).trans ?_
  have e1 : ∫ ω, G ω ∂μ = 2 * Real.exp (-t ^ 2 / 2) +
      (130 * Λ * ∫ ω, J ω ∂μ + 1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k, ∫ ω, K ℓ ω ∂μ) := by
    simp only [G]
    rw [integral_const_add_fun iG', integral_add (iJ.const_mul _) (iK.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finset_sum _ fun ℓ hℓ => hK1 ℓ (hℓk ℓ hℓ)]
  have e2 : ∑ ℓ ∈ Finset.Icc 2 k, ∫ ω, K ℓ ω ∂μ ≤ 2 * (150 * u) := by
    refine (Finset.sum_le_sum fun ℓ hℓ => hK2 ℓ (hℓk ℓ hℓ)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : k + 1 - 2 ≤ 2)
  have e3 := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 130 * Λ)
  rw [e1]
  linarith

end HigherOrderYurinskii
