import HigherOrderYurinskii.Smoothing
import HigherOrderYurinskii.PrekopaLeindler

/-! Gaussian concentration, deduced from the Prékopa--Leindler inequality. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace HigherOrderYurinskii

/-- The normalizing constant of the standard Gaussian density on `ℝ^d`. -/
noncomputable def gaussConst (d : ℕ) : ℝ := (√(2 * Real.pi))⁻¹ ^ d

lemma gaussConst_pos (d : ℕ) : 0 < gaussConst d := by unfold gaussConst; positivity

lemma prod_pdf {d : ℕ} (z : Fin d → ℝ) :
    ∏ j, gaussianPDFReal 0 1 (z j) = gaussConst d * Real.exp (-(∑ j, z j ^ 2) / 2) := by
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, gaussConst]
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [neg_div]

/-- The standard Gaussian on `ℝ^d` has density `∏ j, φ(z_j)`. -/
lemma stdG_eq_withDensity (d : ℕ) :
    stdG d = volume.withDensity
      (fun z : Fin d → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (z j))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hint : ∀ j, Integrable ((s j).indicator (gaussianPDFReal 0 1)) :=
    fun j => (integrable_gaussianPDFReal 0 1).indicator (hs j)
  have hnn : ∀ j x, 0 ≤ (s j).indicator (gaussianPDFReal 0 1) x :=
    fun j x => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) x
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have : ∀ z : Fin d → ℝ, (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (z j))) z =
      ENNReal.ofReal (∏ j, (s j).indicator (gaussianPDFReal 0 1) (z j)) := by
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
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ fun z => Finset.prod_nonneg fun j _ => hnn j _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => integral_nonneg (hnn j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ (hnn j)),
    gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs j),
    ← lintegral_indicator (hs j)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s j <;> simp [hx, gaussianPDF]

lemma lintegral_exp_stdG {d : ℕ} {G : (Fin d → ℝ) → ℝ} (hG : Measurable G) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (G z)) ∂(stdG d) =
      ∫⁻ z : Fin d → ℝ, ENNReal.ofReal
        (gaussConst d * Real.exp (G z - (∑ j, z j ^ 2) / 2)) := by
  have hm : Measurable fun z : Fin d → ℝ =>
      ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (z j)) := by
    simp_rw [prod_pdf]; fun_prop
  rw [stdG_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, prod_pdf, ← ENNReal.ofReal_mul (by have := gaussConst_pos d; positivity),
    mul_assoc, ← Real.exp_add]
  congr 3
  ring

lemma rpow_mix {c s : ℝ} (hc : 0 < c) (a b : ℝ) :
    (c * Real.exp a) ^ (1 - s) * (c * Real.exp b) ^ s =
      c * Real.exp ((1 - s) * a + s * b) := by
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, Real.exp_add]
  calc _ = (c ^ (1 - s) * c ^ s) * (Real.exp (a * (1 - s)) * Real.exp (b * s)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one, mul_comm a, mul_comm b]

section
variable {d : ℕ} {F : (Fin d → ℝ) → ℝ} {L : ℝ}

/-- The two-function inequality obtained from Prékopa--Leindler. -/
lemma exp_moment_mix (hFm : Measurable F)
    (hF : ∀ x y, F y - F x ≤ L * √(∑ j, (x j - y j) ^ 2)) {s l : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < l) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-(s * l / (1 - s)) * F z)) ∂(stdG d)) ^ (1 - s) *
      (∫⁻ z, ENNReal.ofReal (Real.exp (l * F z)) ∂(stdG d)) ^ s ≤
      ENNReal.ofReal (Real.exp (s * l ^ 2 * L ^ 2 / (2 * (1 - s)))) := by
  have hs1' : 0 < 1 - s := by linarith
  have hc := gaussConst_pos d
  set K := s * l ^ 2 * L ^ 2 / (2 * (1 - s)) with hK
  have hR : ENNReal.ofReal (Real.exp K) =
      ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (gaussConst d * Real.exp (K - (∑ j, z j ^ 2) / 2)) := by
    rw [← lintegral_exp_stdG (G := fun _ => K) measurable_const]; simp
  rw [hR, lintegral_exp_stdG (by fun_prop), lintegral_exp_stdG (by fun_prop)]
  refine prekopa_leindler hs0 hs1 (by fun_prop) (by fun_prop) (by fun_prop) fun x y => ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), rpow_mix hc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le)
  set r := √(∑ j, (x j - y j) ^ 2) with hr
  have hr2 : r ^ 2 = ∑ j, (x j - y j) ^ 2 := Real.sq_sqrt (by positivity)
  have hQ : (1 - s) * ∑ j, x j ^ 2 + s * ∑ j, y j ^ 2 =
      ∑ j, ((1 - s) • x + s • y) j ^ 2 + s * (1 - s) * r ^ 2 := by
    rw [hr2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : s * l * (F y - F x) ≤ s * l * (L * r) :=
    mul_le_mul_of_nonneg_left (hF x y) (by positivity)
  have h2 : s * l * (L * r) ≤ K + s * (1 - s) * r ^ 2 / 2 := by
    have : K + s * (1 - s) * r ^ 2 / 2 - s * l * (L * r) =
        s / (2 * (1 - s)) * (l * L - (1 - s) * r) ^ 2 := by rw [hK]; field_simp; ring
    have h3 : 0 ≤ s / (2 * (1 - s)) * (l * L - (1 - s) * r) ^ 2 := by positivity
    linarith
  have h4 : (1 - s) * (-(s * l / (1 - s)) * F x - (∑ j, x j ^ 2) / 2) +
      s * (l * F y - (∑ j, y j ^ 2) / 2) =
      s * l * (F y - F x) - ((1 - s) * ∑ j, x j ^ 2 + s * ∑ j, y j ^ 2) / 2 := by
    field_simp; ring
  rw [h4, hQ]
  linarith

/-- Sub-Gaussian moment generating function of a Lipschitz function of a Gaussian vector. -/
lemma exp_moment_le (hFm : Measurable F) (hFi : Integrable F (stdG d))
    (hF : ∀ x y, F y - F x ≤ L * √(∑ j, (x j - y j) ^ 2)) {l : ℝ} (hl : 0 < l) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (l * F z)) ∂(stdG d) ≤
      ENNReal.ofReal (Real.exp (l * ∫ z, F z ∂(stdG d) + l ^ 2 * L ^ 2 / 2)) := by
  set E := ∫ z, F z ∂(stdG d) with hE
  set I := ∫⁻ z, ENNReal.ofReal (Real.exp (l * F z)) ∂(stdG d)
  have hmain : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      I ≤ ENNReal.ofReal (Real.exp (l * E + l ^ 2 * L ^ 2 / (2 * (1 - s)))) := by
    rintro s ⟨hs0, hs1⟩
    have hs1' : 0 < 1 - s := by linarith
    set a := -(s * l / (1 - s)) with ha
    have hJ : ENNReal.ofReal (Real.exp (a * E)) ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (a * F z)) ∂(stdG d) := by
      by_cases htop : ∫⁻ z, ENNReal.ofReal (Real.exp (a * F z)) ∂(stdG d) = ∞
      · rw [htop]; exact le_top
      have hi : Integrable (fun z => Real.exp (a * F z)) (stdG d) :=
        (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
          (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 htop
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Integrable (fun z => a * (F z - E)) (stdG d) :=
        (hFi.sub (integrable_const _)).const_mul _
      have hlin : Integrable (fun z => Real.exp (a * E) * (1 + a * (F z - E))) (stdG d) :=
        ((integrable_const _).add hsub).const_mul _
      calc Real.exp (a * E) = ∫ z, Real.exp (a * E) * (1 + a * (F z - E)) ∂(stdG d) := by
            rw [integral_const_mul, integral_add (integrable_const _) hsub, integral_const_mul,
              integral_sub hFi (integrable_const _)]
            simp [← hE]
        _ ≤ _ := integral_mono hlin hi fun z => by
            have h1 := Real.add_one_le_exp (a * (F z - E))
            calc _ ≤ Real.exp (a * E) * Real.exp (a * (F z - E)) := by gcongr; linarith
              _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h1 := exp_moment_mix hFm hF hs0 hs1 hl
    have h2 : ENNReal.ofReal (Real.exp (-(s * l * E))) * I ^ s ≤
        ENNReal.ofReal (Real.exp (s * l ^ 2 * L ^ 2 / (2 * (1 - s)))) := by
      refine le_trans ?_ h1
      gcongr
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hJ hs1'.le)
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      rw [ha]; field_simp
    have h3 : I ^ s ≤ ENNReal.ofReal
        (Real.exp (s * (l * E + l ^ 2 * L ^ 2 / (2 * (1 - s))))) := by
      calc I ^ s = ENNReal.ofReal (Real.exp (s * l * E)) *
            (ENNReal.ofReal (Real.exp (-(s * l * E))) * I ^ s) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
        _ ≤ ENNReal.ofReal (Real.exp (s * l * E)) *
            ENNReal.ofReal (Real.exp (s * l ^ 2 * L ^ 2 / (2 * (1 - s)))) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
    have h4 := ENNReal.rpow_le_rpow h3 (inv_pos.2 hs0).le
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hs0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      mul_comm s, mul_inv_cancel_right₀ hs0.ne'] at h4
  have hcont : Filter.Tendsto
      (fun s : ℝ => ENNReal.ofReal (Real.exp (l * E + l ^ 2 * L ^ 2 / (2 * (1 - s)))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ENNReal.ofReal (Real.exp (l * E + l ^ 2 * L ^ 2 / 2)))) := by
    have h5 : ContinuousAt
        (fun s : ℝ => Real.exp (l * E + l ^ 2 * L ^ 2 / (2 * (1 - s)))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.add (continuousAt_const.div (by fun_prop) (by norm_num)))
    have h6 := (ENNReal.continuous_ofReal.tendsto _).comp h5.tendsto
    simp only [sub_zero, mul_one] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using hmain s hs

end

/-- Gaussian concentration for functions which are `L`-Lipschitz in the Euclidean norm.
Cited in the paper from Boucheron, Lugosi and Massart (2013), Theorem 5.6. -/
theorem gaussian_concentration {d : ℕ} {F : PiLp 2 (fun _ : Fin d => ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < L) (hF : LipschitzWith L F) {t : ℝ} (ht : 0 < t) :
    (standardGaussian d 2).real {z | t ≤ F z - ∫ y, F y ∂(standardGaussian d 2)} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  have hm2 := WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hL' : (0 : ℝ) < L := hL
  rw [standardGaussian, integral_map hm2.aemeasurable hF.continuous.aestronglyMeasurable,
    map_measureReal_apply hm2 (measurableSet_le measurable_const
      (hF.continuous.measurable.sub_const _))]
  set G : (Fin d → ℝ) → ℝ := fun z => F (WithLp.toLp 2 z) with hG
  have hGm : Measurable G := hF.continuous.measurable.comp hm2
  have hlip : ∀ x y, F y - F x ≤ L * dist x y := fun x y =>
    (le_abs_self _).trans (by rw [← Real.dist_eq, dist_comm x y]; exact hF.dist_le_mul y x)
  have hGl : ∀ x y, G y - G x ≤ L * √(∑ j, (x j - y j) ^ 2) := fun x y => by
    refine (hlip _ _).trans_eq ?_
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs]
  have hGi : Integrable G (stdG d) := by
    have hsum : Integrable (fun z : Fin d → ℝ => ∑ j, z j ^ 2) (stdG d) :=
      integrable_finset_sum _ fun j _ => by
        have h := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
        have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
          simpa [He] using integrable_He_sq 1
        exact h.integrable_comp_of_integrable h2
    refine ((integrable_const (|G 0| + L)).add (hsum.const_mul L)).mono'
      hGm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 := hGl 0 z
    have h2 := hGl z 0
    simp only [Pi.zero_apply, zero_sub, neg_sq, sub_zero] at h1 h2
    set Q := ∑ j, z j ^ 2
    have hQ0 : 0 ≤ Q := by positivity
    have h3 : √Q ≤ 1 + Q := by
      nlinarith [Real.sq_sqrt hQ0, Real.sqrt_nonneg Q, sq_nonneg (√Q - 1)]
    have h4 := mul_le_mul_of_nonneg_left h3 hL'.le
    have h5 := neg_abs_le (G 0)
    have h6 := le_abs_self (G 0)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  set E := ∫ z, G z ∂(stdG d) with hE
  set l := t / (L : ℝ) ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hB := exp_moment_le hGm hGi hGl hl0
  have hM := mul_meas_ge_le_lintegral (μ := stdG d)
    (f := fun z => ENNReal.ofReal (Real.exp (l * G z))) (by fun_prop)
    (ENNReal.ofReal (Real.exp (l * (E + t))))
  have hsub : (WithLp.toLp 2 ⁻¹' {z | t ≤ F z - E}) ⊆
      {z | ENNReal.ofReal (Real.exp (l * (E + t))) ≤ ENNReal.ofReal (Real.exp (l * G z))} := by
    intro z hz
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl0.le))
    have : t ≤ G z - E := hz
    linarith
  have h1 : ENNReal.ofReal (Real.exp (l * (E + t))) *
      (stdG d) (WithLp.toLp 2 ⁻¹' {z | t ≤ F z - E}) ≤
      ENNReal.ofReal (Real.exp (l * E + l ^ 2 * L ^ 2 / 2)) :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hM).trans hB
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← le_div_iff₀' (Real.exp_pos _),
    ← Real.exp_sub] at h2
  refine h2.trans_eq (congrArg Real.exp ?_)
  rw [hl]; field_simp; ring

end HigherOrderYurinskii
