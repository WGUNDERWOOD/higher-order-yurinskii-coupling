import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- The law of a vector of independent standard normal coordinates. -/
noncomputable def standardGaussian (d : ℕ) (p : ℝ≥0∞) : Measure (PiLp p (fun _ : Fin d => ℝ)) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp p)

/-- The cutoff `g` from the smoothing lemma. Extended distance gives zero when the set is empty. -/
noncomputable def smoothingCutoff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : Set (PiLp p (fun _ : Fin d => ℝ))) (η : ℝ)
    (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  (1 - Metric.infEDist x (Metric.thickening η A) / ENNReal.ofReal η).toReal

/-- The Gaussian average `f` of the cutoff. -/
noncomputable def gaussianSmoothing {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : Set (PiLp p (fun _ : Fin d => ℝ))) (η σ : ℝ)
    (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  ∫ z, smoothingCutoff A η (x + σ • z) ∂standardGaussian d p

/-- Evaluate the iterated Fréchet derivative on `α j` copies of each coordinate vector. -/
noncomputable def multiIndexPartial {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (α : Fin d → ℕ) (f : PiLp p (fun _ : Fin d => ℝ) → ℝ)
    (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  let e : (Σ j, Fin (α j)) ≃ Fin (∑ j, α j) :=
    Fintype.equivFinOfCardEq (by simp)
  iteratedFDeriv ℝ (∑ j, α j) f x fun k =>
    WithLp.toLp p (Pi.single (e.symm k).1 (1 : ℝ))

/-- Exponential tilt relating `N(c, 1)` to `N(0, 1)`. -/
lemma gaussianReal_eq_withDensity (c : ℝ) :
    gaussianReal c 1 = (gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (√_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

lemma integrable_tilt (c : ℝ) :
    Integrable (fun x => Real.exp (c * x - c ^ 2 / 2)) (gaussianReal 0 1) := by
  simp_rw [Real.exp_sub]
  exact (integrable_exp_mul_gaussianReal c).div_const _

lemma pi_gaussian_eq_withDensity {d : ℕ} (c : Fin d → ℝ) :
    Measure.pi (fun j => gaussianReal (c j) 1) =
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).withDensity
        (fun z => ENNReal.ofReal (∏ j, Real.exp (c j * z j - c j ^ 2 / 2))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hint : ∀ j, Integrable ((s j).indicator
      (fun x => Real.exp (c j * x - c j ^ 2 / 2))) (gaussianReal 0 1) :=
    fun j => (integrable_tilt (c j)).indicator (hs j)
  have hnn : ∀ j x, 0 ≤ (s j).indicator (fun x => Real.exp (c j * x - c j ^ 2 / 2)) x :=
    fun j x => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have : ∀ z : Fin d → ℝ, (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (∏ j, Real.exp (c j * z j - c j ^ 2 / 2))) z =
      ENNReal.ofReal (∏ j, (s j).indicator (fun x => Real.exp (c j * x - c j ^ 2 / 2)) (z j)) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hz j trivial)]
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨j, hj⟩ : ∃ j, z j ∉ s j := by simpa [Set.mem_pi] using hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _),
        ENNReal.ofReal_zero]
  simp_rw [this]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ fun z => Finset.prod_nonneg fun j _ => hnn j _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => integral_nonneg (hnn j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ (hnn j)),
    gaussianReal_eq_withDensity (c j), withDensity_apply _ (hs j), ← lintegral_indicator (hs j)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s j <;> simp [hx]

/-- Cameron--Martin formula for the standard Gaussian on `ℝ^d`. -/
lemma integral_translate {d : ℕ} (c : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ) :
    ∫ z, F (z + c) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      ∫ z, F z * ∏ j, Real.exp (c j * z j - c j ^ 2 / 2)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  have h1 : (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun z => z + c) =
      Measure.pi (fun j => gaussianReal (c j) 1) := by
    have := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun j x => x + c j) (fun j => by fun_prop)
    simp only [gaussianReal_map_add_const, zero_add] at this
    exact this
  have h2 := (measurableEmbedding_addRight c).integral_map
    (μ := Measure.pi fun _ : Fin d => gaussianReal 0 1) F
  rw [← h2, h1, pi_gaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le), mul_comm]

/-- Real evaluation of the Hermite polynomials. -/
noncomputable def He (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite n)

lemma aeval_bound (P : Polynomial ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Polynomial.aeval x P| ≤ C * Real.exp |x| := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, h1⟩ := hp
    obtain ⟨D, hD, h2⟩ := hq
    refine ⟨C + D, by positivity, fun x => ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 x) (h2 x))
  | monomial n a =>
    refine ⟨|(a : ℝ)| * n.factorial, by positivity, fun x => ?_⟩
    have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    rw [div_le_iff₀ (by positivity)] at h
    rw [Polynomial.aeval_monomial, abs_mul, abs_pow, mul_assoc]
    simp only [eq_intCast]
    gcongr
    linarith

lemma integrable_exp_abs (t : ℝ) :
    Integrable (fun x => Real.exp (t * |x|)) (gaussianReal 0 1) :=
  integrable_exp_mul_abs (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal (-t))

lemma integrable_aeval (P : Polynomial ℤ) :
    Integrable (fun x : ℝ => Polynomial.aeval x P) (gaussianReal 0 1) := by
  obtain ⟨C, -, h⟩ := aeval_bound P
  refine ((integrable_exp_abs 1).const_mul C).mono'
    (Polynomial.continuous_aeval P).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa using h x

lemma hasDerivAt_He (n : ℕ) (x : ℝ) :
    HasDerivAt (He n) (x * He n x - He (n + 1) x) x := by
  have h := (Polynomial.hermite n).hasDerivAt_aeval x
  convert h using 1
  simp [He, Polynomial.hermite_succ]

lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n : Polynomial ℤ) + 1) * Polynomial.hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul, ih,
      Polynomial.derivative_mul]
    simp only [Polynomial.derivative_X, Polynomial.derivative_add, Polynomial.derivative_natCast,
      Polynomial.derivative_one, Polynomial.hermite_succ n]
    push_cast
    ring

lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    convert this using 1
    simp; ring
  have := h.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  convert this using 1
  simp only [gaussianPDFReal]; ring

lemma integrable_aeval_mul_pdf (P : Polynomial ℤ) :
    Integrable (fun x : ℝ => Polynomial.aeval x P * gaussianPDFReal 0 1 x) := by
  have h := integrable_aeval P
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm]

/-- Gaussian integration by parts. -/
lemma integral_mul_hermite_succ (P : Polynomial ℤ) (n : ℕ) :
    ∫ x : ℝ, Polynomial.aeval x (P * Polynomial.hermite (n + 1)) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, Polynomial.aeval x (Polynomial.derivative P * Polynomial.hermite n)
        ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => Polynomial.aeval x P)
    (u' := fun x : ℝ => Polynomial.aeval x (Polynomial.derivative P))
    (v := fun x => -(He n x * gaussianPDFReal 0 1 x))
    (v' := fun x => He (n + 1) x * gaussianPDFReal 0 1 x)
    (fun x _ => P.hasDerivAt_aeval x)
    (fun x _ => by
      convert ((hasDerivAt_He n x).mul (hasDerivAt_pdf x)).neg using 1
      ring)
    ((integrable_aeval_mul_pdf (P * Polynomial.hermite (n + 1))).congr
      (ae_of_all _ fun x => by simp [He, mul_assoc]))
    ((integrable_aeval_mul_pdf (Polynomial.derivative P * Polynomial.hermite n)).neg.congr
      (ae_of_all _ fun x => by simp [He, mul_assoc]))
    ((integrable_aeval_mul_pdf (P * Polynomial.hermite n)).neg.congr
      (ae_of_all _ fun x => by simp [He, mul_assoc]))
  calc _ = ∫ x : ℝ, Polynomial.aeval x P * (He (n + 1) x * gaussianPDFReal 0 1 x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [He, map_mul, smul_eq_mul]; ring
    _ = _ := by
        rw [key, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [He, map_mul, smul_eq_mul]; ring

lemma integral_He_sq (n : ℕ) : ∫ x, He n x ^ 2 ∂(gaussianReal 0 1) = n.factorial := by
  induction n with
  | zero => simp [He]
  | succ n ih =>
    have h := integral_mul_hermite_succ (Polynomial.hermite (n + 1)) n
    rw [derivative_hermite_succ] at h
    calc _ = ∫ x : ℝ, Polynomial.aeval x
          (Polynomial.hermite (n + 1) * Polynomial.hermite (n + 1)) ∂(gaussianReal 0 1) := by
          simp [He, sq]
      _ = ∫ x : ℝ, ((n : ℝ) + 1) * He n x ^ 2 ∂(gaussianReal 0 1) := by
          rw [h]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp [He]; ring
      _ = _ := by rw [integral_const_mul, ih, Nat.factorial_succ]; push_cast; ring

lemma integrable_He (n : ℕ) : Integrable (He n) (gaussianReal 0 1) := integrable_aeval _

lemma integrable_He_sq (n : ℕ) : Integrable (fun x => He n x ^ 2) (gaussianReal 0 1) :=
  (integrable_aeval (Polynomial.hermite n ^ 2)).congr (ae_of_all _ fun x => by simp [He])

lemma integral_abs_prod_He_le {d : ℕ} (a : Fin d → ℕ) :
    ∫ z, |∏ j, He (a j) (z j)| ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤
      Real.sqrt ((∏ j, (a j).factorial : ℕ) : ℝ) := by
  set c := Real.sqrt ((∏ j, (a j).factorial : ℕ) : ℝ) with hc
  have hpos : (0 : ℝ) < ((∏ j, (a j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ => Nat.factorial_pos _
  have hc0 : 0 < c := Real.sqrt_pos.2 hpos
  have hcc : c ^ 2 = ((∏ j, (a j).factorial : ℕ) : ℝ) := Real.sq_sqrt hpos.le
  have hi : Integrable (fun z : Fin d → ℝ => ∏ j, He (a j) (z j) ^ 2)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun j x => He (a j) x ^ 2) fun j => integrable_He_sq (a j)
  have hv : ∫ z, ∏ j, He (a j) (z j) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = c ^ 2 := by
    rw [integral_fintype_prod_eq_prod (f := fun j x => He (a j) x ^ 2), hcc]
    simp_rw [integral_He_sq]
    push_cast; rfl
  calc _ ≤ ∫ z, ((∏ j, He (a j) (z j) ^ 2) * (2 * c)⁻¹ + c / 2)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((hi.mul_const _).add (integrable_const _)) (ae_of_all _ fun z => ?_)
        simp only
        rw [Finset.prod_pow, ← sq_abs (∏ j, He (a j) (z j)), ← sub_nonneg]
        have : |∏ j, He (a j) (z j)| ^ 2 * (2 * c)⁻¹ + c / 2 - |∏ j, He (a j) (z j)| =
          (|∏ j, He (a j) (z j)| - c) ^ 2 * (2 * c)⁻¹ := by field_simp; ring
        rw [this]; positivity
    _ = c := by
        rw [integral_add (hi.mul_const _) (integrable_const _), integral_mul_const, hv]
        simp; field_simp; ring

/-- The degree `n` term in the expansion of `exp ∘ l`. -/
noncomputable def expTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : V →L[ℝ] ℝ) (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ :=
  ((n.factorial : ℝ)⁻¹) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap (fun _ => l)

lemma expTerm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : V →L[ℝ] ℝ) (n : ℕ) (y : V) :
    expTerm l n (fun _ => y) = (l y) ^ n / n.factorial := by
  simp [expTerm, div_eq_inv_mul]

lemma norm_expTerm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : V →L[ℝ] ℝ) (n : ℕ) : ‖expTerm l n‖ ≤ ‖l‖ ^ n / n.factorial := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  simp only [expTerm, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
  rw [norm_mul, norm_prod, div_eq_inv_mul, mul_assoc, norm_inv, Real.norm_natCast]
  gcongr
  calc _ ≤ ∏ i, ‖l‖ * ‖m i‖ := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        fun i _ => l.le_opNorm _
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma continuous_expTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :
    Continuous (fun l : V →L[ℝ] ℝ => expTerm l n) := by
  have h := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => V) (fun _ : Fin n => ℝ) ℝ).cont
  have h2 : Continuous (fun l : V →L[ℝ] ℝ => (fun _ : Fin n => l)) := by fun_prop
  exact (((ContinuousLinearMap.apply ℝ _
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ)).continuous.comp (h.comp h2))).const_smul
      ((n.factorial : ℝ)⁻¹)

/-- Bounded exponential integrals are entire. -/
lemma analytic_exp_integral {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Ω → ℝ) (hm : AEStronglyMeasurable h μ) (hb : ∀ w, |h w| ≤ 1)
    (L : Ω → V →L[ℝ] ℝ) (hL : AEStronglyMeasurable L μ)
    (hexp : ∀ r : ℝ, 0 ≤ r → Integrable (fun w => Real.exp (r * ‖L w‖)) μ) :
    AnalyticOnNhd ℝ (fun y => ∫ w, h w * Real.exp (L w y) ∂μ) Set.univ := by
  have hsum : ∀ (r : ℝ) w, HasSum (fun n : ℕ => (r * ‖L w‖) ^ n / n.factorial)
      (Real.exp (r * ‖L w‖)) := fun r w => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r * ‖L w‖)
  have hPm : ∀ n, AEStronglyMeasurable (fun w => h w • expTerm (L w) n) μ := fun n =>
    hm.smul ((continuous_expTerm n).comp_aestronglyMeasurable hL)
  have hterm : ∀ (r : ℝ), 0 ≤ r → ∀ n : ℕ,
      Integrable (fun w => (r * ‖L w‖) ^ n / n.factorial) μ := fun r hr n =>
    (hexp r hr).mono' (by have := hL.norm; fun_prop) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.pow_div_factorial_le_exp _ (by positivity) n)
  have hPb : ∀ n w, ‖h w • expTerm (L w) n‖ ≤ ‖L w‖ ^ n / n.factorial := fun n w => by
    rw [norm_smul]
    calc _ ≤ 1 * (‖L w‖ ^ n / n.factorial) :=
          mul_le_mul (hb w) (norm_expTerm_le _ _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hPi : ∀ n, Integrable (fun w => h w • expTerm (L w) n) μ := fun n =>
    (hterm 1 zero_le_one n).mono' (hPm n) (ae_of_all _ fun w => by simpa using hPb n w)
  let p : FormalMultilinearSeries ℝ V ℝ := fun n => ∫ w, h w • expTerm (L w) n ∂μ
  have hp : HasFPowerSeriesOnBall (fun y => ∫ w, h w * Real.exp (L w y) ∂μ) p 0 ∞ := by
    refine ⟨?_, ENNReal.zero_lt_top, ?_⟩
    · refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
      refine p.le_radius_of_bound (∫ w, Real.exp (r * ‖L w‖) ∂μ) fun n => ?_
      calc ‖p n‖ * (r : ℝ) ^ n ≤ (∫ w, ‖L w‖ ^ n / n.factorial ∂μ) * (r : ℝ) ^ n := by
            gcongr
            exact norm_integral_le_of_norm_le (by simpa using hterm 1 zero_le_one n)
              (ae_of_all _ (hPb n))
        _ = ∫ w, (r * ‖L w‖) ^ n / n.factorial ∂μ := by
            rw [← integral_mul_const]
            congr 1; ext w; rw [mul_pow]; ring
        _ ≤ _ := integral_mono (hterm r r.2 n) (hexp r r.2) fun w =>
            Real.pow_div_factorial_le_exp _ (by positivity) n
    · intro y _
      rw [zero_add]
      have hpy : ∀ n, p n (fun _ => y) = ∫ w, h w * ((L w y) ^ n / n.factorial) ∂μ := fun n => by
        change (∫ w, h w • expTerm (L w) n ∂μ) (fun _ => y) = _
        rw [ContinuousMultilinearMap.integral_apply (hPi n)]
        simp [expTerm_apply]
      simp_rw [hpy]
      refine hasSum_integral_of_dominated_convergence
        (fun n w => (‖y‖ * ‖L w‖) ^ n / n.factorial) (fun n => ?_) (fun n => ae_of_all _ fun w => ?_)
        (ae_of_all _ fun w => (hsum _ w).summable) ?_ (ae_of_all _ fun w => ?_)
      · have : AEStronglyMeasurable (fun w => L w y) μ :=
          (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp_aestronglyMeasurable hL
        simp_rw [div_eq_mul_inv]
        exact hm.mul ((this.pow n).mul_const _)
      · have h1 : |L w y| ≤ ‖y‖ * ‖L w‖ := by rw [mul_comm]; exact (L w).le_opNorm y
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
        calc _ ≤ 1 * ((‖y‖ * ‖L w‖) ^ n / n.factorial) := by
              gcongr
              exact hb w
          _ = _ := one_mul _
      · simp_rw [(hsum _ _).tsum_eq]
        exact hexp _ (norm_nonneg y)
      · refine HasSum.mul_left _ ?_
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (L w y)
  intro y _
  exact hp.analyticOnNhd y (by simp)

section
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : Set (PiLp p (fun _ : Fin d => ℝ))) {η : ℝ}

lemma measurable_cutoff : Measurable (smoothingCutoff A η) := by
  unfold smoothingCutoff
  exact ((measurable_const.sub (measurable_infEDist.div_const _))).ennreal_toReal

lemma cutoff_nonneg (x) : 0 ≤ smoothingCutoff A η x := ENNReal.toReal_nonneg

lemma cutoff_le_one (x) : smoothingCutoff A η x ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    (tsub_le_self : 1 - Metric.infEDist x (Metric.thickening η A) / ENNReal.ofReal η ≤ 1)
  simpa [smoothingCutoff] using this

lemma cutoff_eq_one {x y : PiLp p (fun _ : Fin d => ℝ)} (hη : 0 < η) (hx : x ∈ A)
    (hy : ‖y‖ ≤ η) : smoothingCutoff A η (x + y) = 1 := by
  have h1 : x + y ∈ closure (Metric.thickening η A) := by
    have h2 : x + y ∈ closure (Metric.ball x η) := by
      rw [closure_ball x hη.ne']; simpa using hy
    exact closure_mono (Metric.ball_subset_thickening hx η) h2
  rw [smoothingCutoff, Metric.mem_closure_iff_infEDist_zero.1 h1]
  simp

lemma cutoff_eq_zero {x y : PiLp p (fun _ : Fin d => ℝ)} (hη : 0 < η)
    (hx : x ∉ Metric.thickening (3 * η) A) (hy : ‖y‖ ≤ η) : smoothingCutoff A η (x + y) = 0 := by
  have h : ENNReal.ofReal η ≤ Metric.infEDist (x + y) (Metric.thickening η A) := by
    refine Metric.le_infEDist.2 fun w hw => ?_
    obtain ⟨a, ha, hwa⟩ := Metric.mem_thickening_iff.1 hw
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 3 * η ≤ dist x a := by
      by_contra hlt
      exact hx (Metric.mem_thickening_iff.2 ⟨a, ha, not_le.1 hlt⟩)
    have h4 : dist x (x + y) ≤ η := by simpa using hy
    have h5 := dist_triangle4 x (x + y) w a
    linarith
  have : 1 ≤ Metric.infEDist (x + y) (Metric.thickening η A) / ENNReal.ofReal η := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hη)) (Or.inl ENNReal.ofReal_ne_top)]
    simpa using h
  rw [smoothingCutoff, tsub_eq_zero_of_le this, ENNReal.toReal_zero]

lemma sandwich {μ : Measure (PiLp p (fun _ : Fin d => ℝ))} [IsProbabilityMeasure μ]
    {σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    (1 - (μ {z | η / σ < ‖z‖}).toReal) * A.indicator (fun _ => (1 : ℝ)) x ≤
        ∫ z, smoothingCutoff A η (x + σ • z) ∂μ ∧
      ∫ z, smoothingCutoff A η (x + σ • z) ∂μ ≤ (μ {z | η / σ < ‖z‖}).toReal +
        (1 - (μ {z | η / σ < ‖z‖}).toReal) *
          (Metric.thickening (3 * η) A).indicator (fun _ => 1) x := by
  set S := {z : PiLp p (fun _ : Fin d => ℝ) | η / σ < ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hgm : Measurable (fun z => smoothingCutoff A η (x + σ • z)) :=
    (measurable_cutoff A).comp (by fun_prop)
  have hgi : Integrable (fun z => smoothingCutoff A η (x + σ • z)) μ :=
    (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (cutoff_nonneg A _)]; exact cutoff_le_one A _)
  have hsmall : ∀ z, z ∉ S → ‖σ • z‖ ≤ η := fun z hz => by
    have : ‖z‖ ≤ η / σ := not_lt.1 hz
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    rwa [le_div_iff₀ hσ, mul_comm] at this
  have hc : ∫ z, Sᶜ.indicator (fun _ => (1 : ℝ)) z ∂μ = 1 - (μ S).toReal := by
    rw [integral_indicator_const _ hSm.compl, probReal_compl_eq_one_sub hSm]
    simp [Measure.real]
  have hs : ∫ z, S.indicator (fun _ => (1 : ℝ)) z ∂μ = (μ S).toReal := by
    rw [integral_indicator_const _ hSm]; simp [Measure.real]
  constructor
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, mul_one, ← hc]
      refine integral_mono ((integrable_const _).indicator hSm.compl) hgi fun z => ?_
      by_cases hz : z ∈ S
      · simpa [hz] using cutoff_nonneg A _
      · simp [hz, cutoff_eq_one A hη hx (hsmall z hz)]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact integral_nonneg fun z => cutoff_nonneg A _
  · by_cases hx : x ∈ Metric.thickening (3 * η) A
    · rw [Set.indicator_of_mem hx]
      calc _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hgi (integrable_const _) fun z => cutoff_le_one A _
        _ = _ := by simp
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero, ← hs]
      refine integral_mono hgi ((integrable_const _).indicator hSm) fun z => ?_
      by_cases hz : z ∈ S
      · simpa [hz] using cutoff_le_one A _
      · simp [hz, cutoff_eq_zero A hη hx (hsmall z hz)]
end

/-- The standard Gaussian on the underlying product space. -/
noncomputable abbrev stdG (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Gaussian average of `g` weighted by a Hermite product. -/
noncomputable def hermiteAvg {d : ℕ} {p : ℝ≥0∞} (g : PiLp p (fun _ : Fin d => ℝ) → ℝ) (σ : ℝ)
    (a : Fin d → ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  ∫ z, g (x + σ • WithLp.toLp p z) * ∏ j, He (a j) (z j) ∂(stdG d)

/-- The `i`th coordinate vector. -/
noncomputable abbrev coordVec {d : ℕ} (p : ℝ≥0∞) (i : Fin d) : PiLp p (fun _ : Fin d => ℝ) :=
  WithLp.toLp p (Pi.single i 1)

/-- Translated and tilted Hermite polynomial. -/
noncomputable def tiltHe (n : ℕ) (s w : ℝ) : ℝ := He n (w - s) * Real.exp (s * w - s ^ 2 / 2)

lemma continuous_He (n : ℕ) : Continuous (He n) := Polynomial.continuous_aeval _

lemma continuous_tiltHe (n : ℕ) (s : ℝ) : Continuous (tiltHe n s) :=
  ((continuous_He n).comp (by fun_prop)).mul (by fun_prop)

lemma tiltHe_zero (n : ℕ) (w : ℝ) : tiltHe n 0 w = He n w := by simp [tiltHe]

lemma tiltHe_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ w,
    |tiltHe n s w| ≤ C * Real.exp (2 * |w|) := by
  obtain ⟨C, hC, h⟩ := aeval_bound (Polynomial.hermite n)
  refine ⟨C * Real.exp 1, by positivity, fun s hs w => ?_⟩
  have hs1 : |s| ≤ 1 := by simpa using (Metric.mem_ball.1 hs).le
  have h1 : |w - s| ≤ |w| + 1 := (abs_sub _ _).trans (by linarith)
  have h2 : s * w - s ^ 2 / 2 ≤ |w| := by
    have : s * w ≤ |s| * |w| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg w, sq_nonneg s]
  rw [tiltHe, abs_mul, Real.abs_exp]
  calc _ ≤ (C * Real.exp (|w| + 1)) * Real.exp |w| := by
        gcongr
        exact (h _).trans (by gcongr)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

lemma hasDerivAt_tiltHe (n : ℕ) (s w : ℝ) :
    HasDerivAt (fun s => tiltHe n s w) (tiltHe (n + 1) s w) s := by
  have h1 : HasDerivAt (fun s => w - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub w
  have h2 : HasDerivAt (fun s => s * w - s ^ 2 / 2) (w - s) s := by
    convert ((hasDerivAt_id s).mul_const w).sub (((hasDerivAt_id s).pow 2).div_const 2) using 1
    simp
  convert ((hasDerivAt_He n (w - s)).comp s h1).mul h2.exp using 1
  simp only [tiltHe, Function.comp]; ring

section
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : PiLp p (fun _ : Fin d => ℝ) → ℝ} {σ : ℝ}

lemma measurable_comp_affine (hg : Measurable g) (x : PiLp p (fun _ : Fin d => ℝ)) :
    Measurable fun z : Fin d → ℝ => g (x + σ • WithLp.toLp p z) := by
  have : Measurable (fun z : Fin d → ℝ => WithLp.toLp p z) := WithLp.measurable_toLp _ _
  exact hg.comp (by fun_prop)

lemma hermiteAvg_shift (hσ : 0 < σ) (a : Fin d → ℕ) (i : Fin d)
    (x : PiLp p (fun _ : Fin d => ℝ)) (t : ℝ) :
    hermiteAvg g σ a (x + t • coordVec p i) =
      ∫ z, g (x + σ • WithLp.toLp p z) *
        (tiltHe (a i) (t / σ) (z i) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j)) ∂(stdG d) := by
  have h := integral_translate (Pi.single i (t / σ)) (fun z : Fin d → ℝ =>
    g (x + σ • WithLp.toLp p z) *
      ∏ j, He (a j) (z j - (Pi.single i (t / σ) : Fin d → ℝ) j))
  have e1 : ∀ z : Fin d → ℝ, x + σ • WithLp.toLp p (z + Pi.single i (t / σ)) =
      x + t • coordVec p i + σ • WithLp.toLp p z := fun z => by
    ext j
    by_cases hj : j = i
    · subst hj; simp; field_simp; ring
    · simp [hj]
  simp only [e1, Pi.add_apply, add_sub_cancel_right] at h
  rw [hermiteAvg, h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  have h1 : ∏ j, Real.exp ((Pi.single i (t / σ) : Fin d → ℝ) j * z j -
      (Pi.single i (t / σ) : Fin d → ℝ) j ^ 2 / 2) =
        Real.exp (t / σ * z i - (t / σ) ^ 2 / 2) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
  have h2 : ∏ j, He (a j) (z j - (Pi.single i (t / σ) : Fin d → ℝ) j) =
      He (a i) (z i - t / σ) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), sub_zero]
  rw [h1, h2, tiltHe]
  ring

lemma hasDerivAt_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    (a : Fin d → ℕ) (i : Fin d) (x : PiLp p (fun _ : Fin d => ℝ)) :
    HasDerivAt (fun t : ℝ => hermiteAvg g σ a (x + t • coordVec p i))
      (σ⁻¹ * hermiteAvg g σ (Pi.single i 1 + a) x) 0 := by
  simp_rw [hermiteAvg_shift hσ]
  obtain ⟨C, hC, hK⟩ := tiltHe_bound (a i + 1)
  obtain ⟨D, hD, hK0⟩ := tiltHe_bound (a i)
  have hGm := measurable_comp_affine (σ := σ) hg x
  have hRm : Continuous fun z : Fin d → ℝ => ∏ j ∈ Finset.univ.erase i, He (a j) (z j) :=
    continuous_finset_prod _ fun j _ => (continuous_He _).comp (continuous_apply j)
  have hFm : ∀ n s, AEStronglyMeasurable (fun z : Fin d → ℝ => g (x + σ • WithLp.toLp p z) *
      (tiltHe n s (z i) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j))) (stdG d) := fun n s =>
    hGm.aestronglyMeasurable.mul
      ((((continuous_tiltHe n s).comp (continuous_apply i)).mul hRm).aestronglyMeasurable)
  have hBi : ∀ C : ℝ, Integrable (fun z : Fin d → ℝ => C * Real.exp (2 * |z i|) *
      ∏ j ∈ Finset.univ.erase i, |He (a j) (z j)|) (stdG d) := fun C => by
    have := Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun j w => if j = i then C * Real.exp (2 * |w|) else |He (a j) w|) (fun j => by
        by_cases hj : j = i
        · simpa [hj] using (integrable_exp_abs 2).const_mul C
        · simpa [hj] using (integrable_He (a j)).abs)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  have hFb : ∀ {n C}, (∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ w, |tiltHe n s w| ≤ C * Real.exp (2 * |w|)) →
      ∀ (z : Fin d → ℝ), ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖g (x + σ • WithLp.toLp p z) *
      (tiltHe n s (z i) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j))‖ ≤
        C * Real.exp (2 * |z i|) * ∏ j ∈ Finset.univ.erase i, |He (a j) (z j)| := by
    intro n C h z s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    refine (mul_le_of_le_one_left (by positivity) (hb _)).trans ?_
    gcongr
    exact h s hs _
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => g (x + σ • WithLp.toLp p z) *
      (tiltHe (a i) s (z i) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j)))
    (F' := fun s z => g (x + σ • WithLp.toLp p z) *
      (tiltHe (a i + 1) s (z i) * ∏ j ∈ Finset.univ.erase i, He (a j) (z j)))
    (μ := stdG d) (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 one_pos) (Filter.Eventually.of_forall fun s => hFm _ s)
    ((hBi D).mono' (hFm _ 0) (ae_of_all _ fun z => hFb hK0 z 0 h0)) (hFm _ 0)
    (ae_of_all _ (hFb hK)) (hBi C)
    (ae_of_all _ fun z s _ => ((hasDerivAt_tiltHe (a i) s (z i)).mul_const _).const_mul _)).2
  have hdiv : HasDerivAt (fun t : ℝ => t / σ) σ⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const σ
  have h2 := HasDerivAt.comp (0 : ℝ) (by simpa using key) hdiv
  convert h2 using 1
  rw [mul_comm, hermiteAvg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [tiltHe_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 2
  · simp [add_comm]
  · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma iteratedFDeriv_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    (hf : ContDiff ℝ ⊤ (hermiteAvg g σ 0)) (n : ℕ) (v : Fin n → Fin d)
    (x : PiLp p (fun _ : Fin d => ℝ)) :
    iteratedFDeriv ℝ n (hermiteAvg g σ 0) x
        (fun k => coordVec p (v k)) =
      (σ ^ n)⁻¹ * hermiteAvg g σ (∑ k, Pi.single (v k) 1) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (hermiteAvg g σ 0)) x :=
      (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_top _ |>.trans_le le_rfl)) x
    have h1 := hd.hasFDerivAt.hasLineDerivAt (coordVec p (v 0))
    have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => PiLp p (fun _ : Fin d => ℝ)) ℝ
      (fun k => coordVec p (v k.succ))).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h1
    have h3 := (hasDerivAt_hermiteAvg hg hb hσ (∑ k : Fin n, Pi.single (v k.succ) 1) (v 0)
      x).const_mul (σ ^ n)⁻¹
    have h4 := h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      ih (fun k => v k.succ) _))
    rw [iteratedFDeriv_succ_apply_left, Fin.sum_univ_succ]
    refine Eq.trans h4 ?_
    rw [pow_succ, mul_inv, mul_assoc]
end

section
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : PiLp p (fun _ : Fin d => ℝ) → ℝ} {σ : ℝ}

lemma contDiff_hermiteAvg (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ) :
    ContDiff ℝ ⊤ (hermiteAvg g σ 0) := by
  let L : (Fin d → ℝ) → PiLp p (fun _ : Fin d => ℝ) →L[ℝ] ℝ := fun z =>
    ∑ j, (z j / σ) • PiLp.proj p (fun _ : Fin d => ℝ) j
  have hLc : Continuous L := by
    refine continuous_finset_sum _ fun j _ => ?_
    exact ((continuous_apply (A := fun _ : Fin d => ℝ) j).div_const σ).smul continuous_const
  have hLa : ∀ z x, L z x = ∑ j, z j / σ * x j := fun z x => by
    simp [L, ContinuousLinearMap.sum_apply]
  let D : Fin d → ℝ := fun j => ‖(PiLp.proj p (fun _ : Fin d => ℝ) j : PiLp p (fun _ : Fin d => ℝ) →L[ℝ] ℝ)‖ / σ
  have hLn : ∀ z, ‖L z‖ ≤ ∑ j, D j * |z j| := fun z => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hσ]
    apply le_of_eq; simp only [D]; ring
  have hexp : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun z => Real.exp (r * ‖L z‖)) (stdG d) := fun r hr => by
    refine (Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun j w => Real.exp (r * D j * |w|)) fun j => integrable_exp_abs _).mono'
      (by have := hLc.norm; exact (by fun_prop : Continuous _).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hLn z) hr).trans (le_of_eq ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA := analytic_exp_integral (μ := stdG d) (fun z => g (0 + σ • WithLp.toLp p z))
    (measurable_comp_affine hg 0).aestronglyMeasurable (fun z => hb _) L
    hLc.aestronglyMeasurable hexp
  have hM : ContDiff ℝ ⊤ (fun y => ∫ z, g (0 + σ • WithLp.toLp p z) * Real.exp (L z y)
      ∂(stdG d)) := contDiff_omega_iff_analyticOnNhd.2 hA
  have hQ : ContDiff ℝ ⊤ (fun y : PiLp p (fun _ : Fin d => ℝ) =>
      Real.exp (-∑ j, (y j / σ) ^ 2 / 2)) := by
    refine Real.contDiff_exp.comp (ContDiff.neg (ContDiff.sum fun j _ => ?_))
    have : ContDiff ℝ ⊤ (fun y : PiLp p (fun _ : Fin d => ℝ) => y j) :=
      (PiLp.proj p (fun _ : Fin d => ℝ) j : PiLp p (fun _ : Fin d => ℝ) →L[ℝ] ℝ).contDiff
    exact ((this.div_const σ).pow 2).div_const 2
  convert hQ.mul hM using 1
  ext x
  have h := integral_translate (fun j => x j / σ) (fun z : Fin d → ℝ =>
    g (0 + σ • WithLp.toLp p z))
  have e1 : ∀ z : Fin d → ℝ, 0 + σ • WithLp.toLp p (z + fun j => x j / σ) =
      x + σ • WithLp.toLp p z := fun z => by
    ext j; simp; field_simp; ring
  simp only [e1] at h
  have h0 : hermiteAvg g σ 0 x = ∫ z, g (x + σ • WithLp.toLp p z) ∂(stdG d) := by
    simp [hermiteAvg, He]
  rw [h0, h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hLa]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, sub_eq_add_neg, Real.exp_add]
  have : ∑ j, x j / σ * z j = ∑ j, z j / σ * x j := Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

omit [Fact (1 ≤ p)] in
lemma abs_hermiteAvg_le (hb : ∀ x, |g x| ≤ 1) (a : Fin d → ℕ)
    (x : PiLp p (fun _ : Fin d => ℝ)) :
    |hermiteAvg g σ a x| ≤ Real.sqrt ((∏ j, (a j).factorial : ℕ) : ℝ) := by
  refine le_trans ?_ (integral_abs_prod_He_le a)
  have hi : Integrable (fun z : Fin d → ℝ => ∏ j, He (a j) (z j)) (stdG d) :=
    Integrable.fintype_prod (f := fun j => He (a j)) fun j => integrable_He (a j)
  rw [hermiteAvg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi.abs (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
end

/-- Borel set smoothing (`lem:smoothing`). -/
theorem smoothing {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : Set (PiLp p (fun _ : Fin d => ℝ))) (hA : MeasurableSet A)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    let f := gaussianSmoothing A η σ
    let μ := standardGaussian d p
    let ε := (μ {z | η / σ < ‖z‖}).toReal
    ContDiff ℝ ⊤ f ∧
      (∀ (α : Fin d → ℕ) x,
        multiIndexPartial α f x =
          (σ ^ (∑ j, α j))⁻¹ *
            ∫ z, smoothingCutoff A η (x + σ • z) *
              (∏ j, (Polynomial.aeval (z j) (Polynomial.hermite (α j)) : ℝ)) ∂μ) ∧
      (∀ (α : Fin d → ℕ) x,
        |multiIndexPartial α f x| ≤
          (σ ^ (∑ j, α j))⁻¹ * Real.sqrt ((∏ j, (α j).factorial : ℕ) : ℝ)) ∧
      (∀ x,
        (1 - ε) * A.indicator (fun _ => (1 : ℝ)) x ≤ f x ∧
          f x ≤ ε + (1 - ε) * (Metric.thickening (3 * η) A).indicator (fun _ => 1) x) := by
  intro f μ ε
  have hm : Measurable (smoothingCutoff A η) := measurable_cutoff A
  have hb : ∀ x, |smoothingCutoff A η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (cutoff_nonneg A x)]; exact cutoff_le_one A x
  have hT : Measurable (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d => ℝ)) :=
    WithLp.measurable_toLp _ _
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hint : ∀ (α : Fin d → ℕ) x, ∫ z, smoothingCutoff A η (x + σ • z) *
      (∏ j, (Polynomial.aeval (z j) (Polynomial.hermite (α j)) : ℝ)) ∂μ =
        hermiteAvg (smoothingCutoff A η) σ α x := fun α x => by
    refine integral_map hT.aemeasurable (Measurable.aestronglyMeasurable ?_)
    refine (hm.comp (by fun_prop)).mul (Finset.measurable_prod _ fun j _ => ?_)
    exact (Polynomial.continuous_aeval (Polynomial.hermite (α j))).measurable.comp
      (PiLp.proj p (fun _ : Fin d => ℝ) j : PiLp p (fun _ : Fin d => ℝ) →L[ℝ] ℝ).continuous.measurable
  have hf : f = hermiteAvg (smoothingCutoff A η) σ 0 := by
    ext x
    rw [← hint]
    simp [f, μ, gaussianSmoothing]
  have hcd : ContDiff ℝ ⊤ f := hf ▸ contDiff_hermiteAvg hm hb hσ
  have hder : ∀ (α : Fin d → ℕ) x, multiIndexPartial α f x =
      (σ ^ (∑ j, α j))⁻¹ * hermiteAvg (smoothingCutoff A η) σ α x := fun α x => by
    rw [multiIndexPartial, hf]
    refine (iteratedFDeriv_hermiteAvg hm hb hσ (hf ▸ hcd) _ _ x).trans ?_
    congr 2
    rw [Equiv.sum_comp (Fintype.equivFinOfCardEq (by simp) : (Σ j, Fin (α j)) ≃ _).symm
      (fun s => (Pi.single s.1 1 : Fin d → ℕ)), Fintype.sum_sigma]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨hcd, fun α x => by rw [hder, hint], fun α x => ?_, fun x => sandwich A hη hσ x⟩
  rw [hder, abs_mul, abs_of_pos (by positivity)]
  gcongr
  exact abs_hermiteAvg_le hb α x

end HigherOrderYurinskii
