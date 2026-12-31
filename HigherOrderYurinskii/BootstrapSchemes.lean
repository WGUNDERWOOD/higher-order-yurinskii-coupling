import HigherOrderYurinskii.BootstrapCore
import HigherOrderYurinskii.BootstrapSetup

/-! The nonparametric and multiplier bootstraps are resampling schemes in the sense of
`Scheme`. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

variable {n : ℕ}

/-- The uniform distribution on `Fin n`. -/
noncomputable def unif (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

lemma isProbabilityMeasure_unif (hn : 0 < n) : IsProbabilityMeasure (unif n) := ⟨by
  rw [unif, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)⟩

lemma integral_unif {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : Fin n → G) : ∫ j, f j ∂(unif n) = (n : ℝ)⁻¹ • ∑ j, f j := by
  rw [unif, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]

section law
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Xs : Fin n → Ω → E}

lemma measurable_resample : Measurable fun q : (Fin n → E) × (Fin n → Fin n) =>
    (q.1, fun i => q.1 (q.2 i)) := by
  have h : Measurable fun q : (Fin n → E) × Fin n => q.1 q.2 :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    h.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- The nonparametric bootstrap sample is, jointly with the data, distributed as the data
evaluated at independent uniform indices. -/
lemma nonparametric_law (hn : 0 < n) (h : NonparametricBootstrap μ X Xs) :
    μ.map (fun ω => ((fun i => X i ω), fun i => Xs i ω)) =
      ((μ.map fun ω i => X i ω).prod (Measure.pi fun _ : Fin n => unif n)).map
        fun q => (q.1, fun i => q.1 (q.2 i)) := by
  have := isProbabilityMeasure_unif hn
  have hDm : Measurable fun ω i => X i ω := measurable_pi_lambda _ h.measurable_X
  have hXm : Measurable fun ω i => Xs i ω := measurable_pi_lambda _ h.measurable_Xs
  have pD : IsProbabilityMeasure (μ.map fun ω i => X i ω) :=
    Measure.isProbabilityMeasure_map hDm.aemeasurable
  have p1 : IsProbabilityMeasure (μ.map (fun ω => ((fun i => X i ω), fun i => Xs i ω))) :=
    Measure.isProbabilityMeasure_map (hDm.prodMk hXm).aemeasurable
  have p2 : IsProbabilityMeasure (((μ.map fun ω i => X i ω).prod
      (Measure.pi fun _ : Fin n => unif n)).map fun q => (q.1, fun i => q.1 (q.2 i))) :=
    Measure.isProbabilityMeasure_map measurable_resample.aemeasurable
  let C1 : Set (Set (Fin n → E)) := {s | MeasurableSet s}
  let C2 : Set (Set (Fin n → E)) := Set.pi Set.univ '' Set.pi Set.univ fun _ => {s | MeasurableSet s}
  have hC2 : IsCountablySpanning C2 := ⟨fun _ => Set.univ, fun _ =>
    ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, Set.pi_univ _⟩, Set.iUnion_const _⟩
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace ((Fin n → E) × (Fin n → E))) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C1 C2) :=
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet hC2).symm
  refine ext_of_generate_finite _ hgen
    (MeasurableSpace.isPiSystem_measurableSet.prod (IsPiSystem.pi fun _ =>
      MeasurableSpace.isPiSystem_measurableSet)) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨C, hC, _, ⟨A, hA, rfl⟩, rfl⟩
  have hC : MeasurableSet C := hC
  have hA : ∀ i, MeasurableSet (A i) := fun i => hA i (Set.mem_univ i)
  have hCA : MeasurableSet (C ×ˢ Set.univ.pi A) := hC.prod (MeasurableSet.univ_pi hA)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (μ.map _).real _ = (Measure.map _ _).real _
  rw [map_measureReal_apply (hDm.prodMk hXm) hCA, map_measureReal_apply measurable_resample hCA,
    measureReal_prod_eq_integral (measurable_resample hCA),
    integral_map hDm.aemeasurable
      (measurable_measureReal_section (measurable_resample hCA)).aestronglyMeasurable]
  -- the resampling probability of a box
  have hu : ∀ x : Fin n → E, (Measure.pi fun _ : Fin n => unif n).real
      {σ | ∀ i, x (σ i) ∈ A i} = ∏ i, (∑ j, (A i).indicator (fun _ => (1 : ℝ)) (x j)) / n := by
    intro x
    have e1 : {σ : Fin n → Fin n | ∀ i, x (σ i) ∈ A i} = Set.univ.pi fun i => {j | x j ∈ A i} := by
      ext σ; simp
    rw [e1, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (unif n).real _ = _
    have hm : MeasurableSet {j : Fin n | x j ∈ A i} := Set.toFinite _ |>.measurableSet
    rw [← integral_indicator_one hm, integral_unif, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hle := hDm.comap_le
  have hsC : MeasurableSet[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi] {ω | (fun i => X i ω) ∈ C} := ⟨C, hC, rfl⟩
  have hsA : MeasurableSet {ω | ∀ i, Xs i ω ∈ A i} := by
    have : {ω | ∀ i, Xs i ω ∈ A i} = (fun ω i => Xs i ω) ⁻¹' Set.univ.pi A := by ext; simp
    rw [this]; exact hXm (MeasurableSet.univ_pi hA)
  have hI : Integrable ({ω | ∀ i, Xs i ω ∈ A i}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hsA
  have hset : (fun ω => ((fun i => X i ω), fun i => Xs i ω)) ⁻¹' (C ×ˢ Set.univ.pi A) =
      {ω | ∀ i, Xs i ω ∈ A i} ∩ {ω | (fun i => X i ω) ∈ C} := by
    ext ω; simp [and_comm]
  have hsec : ∀ ω, (Measure.pi fun _ : Fin n => unif n).real (Prod.mk (fun i => X i ω) ⁻¹'
      ((fun q : (Fin n → E) × (Fin n → Fin n) => (q.1, fun i => q.1 (q.2 i))) ⁻¹'
        (C ×ˢ Set.univ.pi A))) = {ω | (fun i => X i ω) ∈ C}.indicator
          (fun ω => ∏ i, (∑ j, (A i).indicator (fun _ => (1 : ℝ)) (X j ω)) / n) ω := fun ω => by
    by_cases hω : (fun i => X i ω) ∈ C
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (fun i => X i ω) ∈ C} from hω), ← hu]
      congr 1; ext σ; simp [hω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (fun i => X i ω) ∈ C} from hω)]
      convert measureReal_empty
      ext σ; simp [hω]
  simp_rw [hsec]
  rw [integral_indicator (hle _ hsC), hset,
    ← setIntegral_congr_ae (hle _ hsC) ((h.condProb A hA).mono fun ω hω _ => hω),
    setIntegral_condExp hle hI hsC, integral_indicator_const _ hsA,
    measureReal_restrict_apply hsA]
  simp

end law

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma measurable_mean : Measurable (mean : (Fin n → PiLp p (fun _ : Fin d => ℝ)) → _) :=
  (measurable_const_smul (n : ℝ)⁻¹).comp
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

lemma sum_sub_mean (hn : 0 < n) (x : Fin n → PiLp p (fun _ : Fin d => ℝ)) :
    ∑ i, (x i - mean x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, mean, smul_smul, mul_inv_cancel₀ hn', one_smul, sub_self]

/-- The nonparametric bootstrap resamples the centred data points. -/
lemma scheme_nonparametric (hn : 0 < n) (k : ℕ) :
    Scheme (d := d) (p := p) (fun _ : Fin n => unif n) (fun _ x j => x j - mean x) k := by
  have := isProbabilityMeasure_unif hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : Fin n → G), ∑ _i : Fin n, ∫ j, f j ∂(unif n) = ∑ j, f j := fun f => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, integral_unif,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  refine ⟨fun _ => this, fun _ => ?_, fun _ x => Integrable.of_finite, fun _ x l => ?_,
    fun ℓ _ x s => ?_, fun x => ?_, fun x => ?_⟩
  · have h : Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × Fin n => q.1 q.2 :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply j
    exact h.sub (measurable_mean.comp measurable_fst)
  · rw [integral_unif]
    have h := congrArg (PiLp.proj (𝕜 := ℝ) p (fun _ : Fin d => ℝ) l) (sum_sub_mean hn x)
    rw [map_sum, map_zero] at h
    exact (congrArg _ h).trans (smul_zero _)
  · exact hs fun j => feat ℓ (s • (x j - mean x))
  · rw [hs fun j => norm2 (x j - mean x) ^ 4]
    have : 0 ≤ ∑ j, norm2 (x j - mean x) ^ 4 :=
      Finset.sum_nonneg fun j _ => pow_nonneg (norm2_nonneg _) _
    linarith
  · rw [hs fun j => ‖x j - mean x‖ ^ 4]
    have : 0 ≤ ∑ j, ‖x j - mean x‖ ^ 4 := Finset.sum_nonneg fun j _ => by positivity
    linarith

omit [Fact (1 ≤ p)] in
lemma feat_smul (ℓ : ℕ) (c : ℝ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    feat ℓ (c • x) = c ^ ℓ • feat ℓ x := by
  ext α
  rw [PiLp.smul_apply, feat_apply, feat_apply, monomial_smul, mem_multiIndices.1 α.2, smul_eq_mul]
  ring

section multiplier
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
  {χ : Fin n → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma multiplier_fourth (h : MultiplierWeights μ k χ) (i : Fin n) :
    Integrable (fun ω => χ i ω ^ 4) μ ∧ ∫ ω, χ i ω ^ 4 ∂μ ≤ 16 := by
  have hae := (h.measurable i).aestronglyMeasurable (μ := μ)
  have hL : MemLp (χ i) 4 μ := ⟨hae, (h.norm_le i).trans_lt (by norm_num)⟩
  have h1 : ∀ x : ℝ, ‖x‖ ^ (4 : ℝ≥0∞).toReal = x ^ 4 := fun x => by
    have : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  have hi : Integrable (fun ω => χ i ω ^ 4) μ := by
    have := hL.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [h1] using this
  refine ⟨hi, ?_⟩
  have h2 := h.norm_le i
  rw [hL.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h2
  simp only [h1] at h2
  have h0 : 0 ≤ ∫ ω, χ i ω ^ 4 ∂μ := integral_nonneg fun ω => by positivity
  have h3 : (∫ ω, χ i ω ^ 4 ∂μ) ^ ((4 : ℝ≥0∞).toReal)⁻¹ ≤ 2 := by
    have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h4] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h2
  have h5 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h3 4
  have h6 : ((∫ ω, χ i ω ^ 4 ∂μ) ^ ((4 : ℝ≥0∞).toReal)⁻¹) ^ 4 = ∫ ω, χ i ω ^ 4 ∂μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [h6] at h5; linarith

/-- The multiplier bootstrap reweights the centred data points. -/
lemma scheme_multiplier (h : MultiplierWeights μ k χ) :
    Scheme (d := d) (p := p) (fun i => μ.map (χ i)) (fun i x w => w • (x i - mean x)) k := by
  have him : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (i) (f : ℝ → G),
      Continuous f → ∫ w, f w ∂(μ.map (χ i)) = ∫ ω, f (χ i ω) ∂μ := fun i f hf =>
    integral_map (h.measurable i).aemeasurable
      hf.aestronglyMeasurable
  have h4 := fun i => multiplier_fourth h i
  have hab : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => Even.pow_abs (by decide) x
  refine ⟨fun i => Measure.isProbabilityMeasure_map (h.measurable i).aemeasurable, fun i => ?_,
    fun i x => ?_, fun i x l => ?_, fun ℓ hℓ x s => ?_, fun x => ?_, fun x => ?_⟩
  · exact measurable_snd.smul (((measurable_pi_apply i).comp measurable_fst).sub
      (measurable_mean.comp measurable_fst))
  · simp_rw [norm2_smul, mul_pow, hab]
    exact ((integrable_map_measure (continuous_pow 4).aestronglyMeasurable
      (h.measurable i).aemeasurable).2 (h4 i).1).mul_const _
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [integral_mul_const, him i (fun w => w) continuous_id, h.mean, zero_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [smul_comm s, feat_smul ℓ (_ : ℝ) (s • (x i - mean x))]
    rw [integral_smul_const, him i (fun w => w ^ ℓ) (continuous_pow ℓ)]
    have : ∫ ω, χ i ω ^ ℓ ∂μ = 1 := by
      rw [Finset.mem_Icc] at hℓ
      rcases h.order with hk | hk
      · have : ℓ = 2 := by omega
        rw [this]; exact h.second i
      · rcases (by omega : ℓ = 2 ∨ ℓ = k) with hl | hl
        · rw [hl]; exact h.second i
        · rw [hl]; exact h.moment_k i
    rw [this, one_smul]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [norm2_smul, mul_pow, hab]
    rw [integral_mul_const, him i (fun w => w ^ 4) (continuous_pow 4)]
    exact mul_le_mul_of_nonneg_right (h4 i).2 (pow_nonneg (norm2_nonneg _) _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, hab]
    rw [integral_mul_const, him i (fun w => w ^ 4) (continuous_pow 4)]
    exact mul_le_mul_of_nonneg_right (h4 i).2 (by positivity)

end multiplier

/-- Either bootstrap has the law of a resampling scheme. -/
lemma exists_scheme {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)} {k : ℕ} (hn : 0 < n)
    (hX : ∀ i, Measurable (X i)) (hY : IsBootstrap μ k X Y) :
    (∀ i, Measurable (Y i)) ∧ ∃ (E : Type) (_ : MeasurableSpace E) (θ : Fin n → Measure E)
      (h : Fin n → (Fin n → PiLp p (fun _ : Fin d => ℝ)) → E → PiLp p (fun _ : Fin d => ℝ)),
      Scheme θ h k ∧ μ.map (fun ω => ((fun i => X i ω), partialSum Y ω)) =
        ((μ.map fun ω i => X i ω).prod (Measure.pi θ)).map
          fun q => (q.1, ∑ i, h i q.1 (q.2 i)) := by
  have hDm : Measurable fun ω i => X i ω := measurable_pi_lambda _ hX
  have hMm : Measurable (sampleMean X) := 
    (measurable_const_smul (n : ℝ)⁻¹).comp (Finset.measurable_sum _ fun i _ => hX i)
  rcases hY with ⟨Xs, hB, hY⟩ | ⟨χ, hW, hind, hY⟩
  · have hYe : ∀ i, Y i = fun ω => Xs i ω - sampleMean X ω := fun i => funext (hY i)
    refine ⟨fun i => by rw [hYe]; exact (hB.measurable_Xs i).sub hMm, Fin n, inferInstance, _, _,
      scheme_nonparametric hn k, ?_⟩
    have hF : Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) ×
        (Fin n → PiLp p (fun _ : Fin d => ℝ)) => (q.1, ∑ i, (q.2 i - mean q.1)) :=
      measurable_fst.prodMk (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).sub (measurable_mean.comp measurable_fst))
    have h1 := congrArg (Measure.map fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) ×
        (Fin n → PiLp p (fun _ : Fin d => ℝ)) => (q.1, ∑ i, (q.2 i - mean q.1)))
      (nonparametric_law hn hB)
    rw [Measure.map_map hF (hDm.prodMk (measurable_pi_lambda _ hB.measurable_Xs)),
      Measure.map_map hF measurable_resample] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext ω
    simp only [Function.comp, partialSum, hY]; rfl
  · have hYe : ∀ i, Y i = fun ω => χ i ω • (X i ω - sampleMean X ω) := fun i => funext (hY i)
    refine ⟨fun i => by rw [hYe]; exact (hW.measurable i).smul ((hX i).sub hMm), ℝ, inferInstance,
      _, _, scheme_multiplier hW, ?_⟩
    have hχm : Measurable fun ω i => χ i ω := measurable_pi_lambda _ hW.measurable
    have h1 : μ.map (fun ω => ((fun i => X i ω), fun i => χ i ω)) =
        (μ.map fun ω i => X i ω).prod (Measure.pi fun i => μ.map (χ i)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hDm.aemeasurable hχm.aemeasurable).1 hind.symm,
        (iIndepFun_iff_map_fun_eq_pi_map fun i => (hW.measurable i).aemeasurable).1 hW.indep]
    have hF : Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × (Fin n → ℝ) =>
        (q.1, ∑ i, q.2 i • (q.1 i - mean q.1)) :=
      measurable_fst.prodMk (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).smul
          (((measurable_pi_apply i).comp measurable_fst).sub (measurable_mean.comp measurable_fst)))
    rw [← h1, Measure.map_map hF (hDm.prodMk hχm)]
    congr 1
    funext ω
    simp only [Function.comp, partialSum, hY]; rfl

end HigherOrderYurinskii
