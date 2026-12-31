import HigherOrderYurinskii.Setup
import HigherOrderYurinskii.SetupLemmas
import HigherOrderYurinskii.GaussianNormMean
import HigherOrderYurinskii.GaussianConcentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- For `p ≥ 2` the `ℓ_p`-norm is at most the Euclidean norm. -/
lemma norm_le_norm2_of_two_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (x : PiLp p (fun _ : Fin d => ℝ)) : ‖x‖ ≤ norm2 x := by
  set N := norm2 x with hN
  have hN0 : 0 ≤ N := norm2_nonneg x
  have hN2 : N ^ 2 = ∑ j, |x j| ^ 2 := by
    rw [hN, norm2, EuclideanSpace.norm_sq_eq]; rfl
  have hc : ∀ j, |x j| ≤ N := fun j => by
    refine abs_le_of_sq_le_sq ?_ hN0
    rw [hN2, ← sq_abs]
    exact Finset.single_le_sum (f := fun j => |x j| ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  by_cases h : p = ∞
  · subst h
    rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le hc hN0
  · have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
    have hq0 : 0 < p.toReal := by linarith
    rw [PiLp.norm_eq_sum hq0, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hN0 hq0]
    have hs : ∀ y : ℝ, 0 ≤ y → y ^ p.toReal = y ^ (p.toReal - 2) * y ^ 2 := fun y hy => by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg hy (by linarith) (by norm_num)]
      congr 1; push_cast; ring
    calc ∑ j, ‖x j‖ ^ p.toReal ≤ ∑ j, N ^ (p.toReal - 2) * |x j| ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.norm_eq_abs, hs _ (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) (hc j) (by linarith)) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, ← hN2, ← hs N hN0]

/-- For `p < 2` the `ℓ_p`-norm is controlled by Hölder's inequality. -/
lemma norm_le_norm2_of_lt_two {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p < 2)
    (x : PiLp p (fun _ : Fin d => ℝ)) :
    ‖x‖ ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) * norm2 x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : p ≠ ∞ := (hp.trans (by simp)).ne
  set q := p.toReal
  have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono h hp1.out
  have hq2 : q < 2 := by simpa using (ENNReal.toReal_lt_toReal h (by simp)).2 hp
  have hq0 : 0 < q := by linarith
  have hN2 : norm2 x ^ 2 = ∑ j, |x j| ^ 2 := by
    rw [norm2, EuclideanSpace.norm_sq_eq]; rfl
  have hJ := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d))
    (fun j => |x j| ^ q) (p := 2 / q) ((one_le_div hq0).2 hq2.le)
  have h1 : ∀ j, |(|x j| ^ q)| ^ (2 / q) = |x j| ^ 2 := fun j => by
    rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  simp_rw [h1, ← hN2] at hJ
  simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), Finset.card_univ,
    Fintype.card_fin] at hJ
  have hn : ‖x‖ ^ q = ∑ j, |x j| ^ q := by
    rw [PiLp.norm_eq_sum hq0, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne',
      Real.rpow_one]
    rfl
  rw [← hn, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two] at hJ
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (norm2_nonneg x)) |>.2
  refine hJ.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul hd0.le]
  congr 2
  push_cast; field_simp

/-- Concentration of the `ℓ_p`-norm about its mean. -/
lemma gaussian_norm_tail_aux {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) (h : ∀ x : PiLp p (fun _ : Fin d => ℝ), ‖x‖ ≤ c * norm2 x) :
    (standardGaussian d p).real {z | (∫ y, ‖y‖ ∂(standardGaussian d p)) + c * t < ‖z‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  let F : PiLp 2 (fun _ : Fin d => ℝ) → ℝ := fun z => ‖WithLp.toLp p (WithLp.ofLp z)‖
  have hF : LipschitzWith ⟨c, hc.le⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    exact h (WithLp.toLp p (WithLp.ofLp (x - y)))
  have hmp := WithLp.measurable_toLp p (Fin d → ℝ)
  have hm2 := WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hint : ∫ y, F y ∂(standardGaussian d 2) = ∫ y, ‖y‖ ∂(standardGaussian d p) := by
    rw [standardGaussian, standardGaussian, integral_map hm2.aemeasurable
      hF.continuous.aestronglyMeasurable, integral_map hmp.aemeasurable
      continuous_norm.aestronglyMeasurable]
  have hC := gaussian_concentration (L := ⟨c, hc.le⟩) hc hF (mul_pos hc ht)
  rw [hint] at hC
  have hexp : -(c * t) ^ 2 / (2 * ((⟨c, hc.le⟩ : NNReal) : ℝ) ^ 2) = -t ^ 2 / 2 := by
    change -(c * t) ^ 2 / (2 * c ^ 2) = _
    field_simp
  refine le_trans ?_ (hC.trans_eq (congrArg Real.exp hexp))
  rw [standardGaussian, standardGaussian, map_measureReal_apply hmp
      (measurableSet_lt measurable_const measurable_norm),
    map_measureReal_apply hm2 (measurableSet_le measurable_const
      (hF.continuous.measurable.sub_const _))]
  refine measureReal_mono fun z hz => ?_
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hz ⊢
  change _ ≤ ‖WithLp.toLp p z‖ - _
  exact le_sub_iff_add_le'.2 hz.le

/-- Gaussian `ℓ_p`-norm tail bound (`lem:gaussian_norm_tail`). -/
theorem gaussian_norm_tail {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {t : ℝ} (ht : 0 ≤ t) :
    (standardGaussian d p).real {z | phi p d t < ‖z‖} ≤ Real.exp (-t ^ 2 / 2) := by
  have hprob : IsProbabilityMeasure (standardGaussian d p) :=
    Measure.isProbabilityMeasure_map (WithLp.measurable_toLp _ _).aemeasurable
  rcases ht.eq_or_lt with rfl | ht
  · simpa using measureReal_le_one (μ := standardGaussian d p)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, hc, hφ, h⟩ : ∃ c : ℝ, 0 < c ∧ phi p d t = psi p d + c * t ∧
      ∀ x : PiLp p (fun _ : Fin d => ℝ), ‖x‖ ≤ c * norm2 x := by
    by_cases hp : p < 2
    · refine ⟨(d : ℝ) ^ (1 / p.toReal - 1 / 2), by positivity, ?_,
        norm_le_norm2_of_lt_two hd hp⟩
      simp [psi, phi, hp, (hp.trans (by simp : (2 : ℝ≥0∞) < ∞)).ne]
    · refine ⟨1, one_pos, ?_, fun x => ?_⟩
      · simp only [psi, phi, if_neg hp]; split_ifs <;> ring
      · rw [one_mul]; exact norm_le_norm2_of_two_le (not_lt.1 hp) x
  refine le_trans (measureReal_mono fun z hz => ?_) (gaussian_norm_tail_aux hc ht h)
  have := gaussian_norm_mean hd (p := p)
  simp only [Set.mem_setOf_eq] at hz ⊢
  linarith

end HigherOrderYurinskii
