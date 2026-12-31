import HigherOrderYurinskii.Smoothing

/-! Continuity modulus of the cutoff `g`, and `f` as a Hermite average. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : Set (PiLp p (fun _ : Fin d => ℝ))) {η : ℝ}

/-- The cutoff in terms of the real-valued distance, for nonempty `A`. -/
lemma cutoff_eq_max (hη : 0 < η) (hA : (Metric.thickening η A).Nonempty)
    (x : PiLp p (fun _ : Fin d => ℝ)) :
    smoothingCutoff A η x = max (1 - Metric.infDist x (Metric.thickening η A) / η) 0 := by
  have h1 := Metric.infEDist_ne_top (x := x) hA
  have h2 : Metric.infEDist x (Metric.thickening η A) / ENNReal.ofReal η =
      ENNReal.ofReal (Metric.infDist x (Metric.thickening η A) / η) := by
    rw [ENNReal.ofReal_div_of_pos hη, Metric.infDist, ENNReal.ofReal_toReal h1]
  rw [smoothingCutoff, h2, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (div_nonneg Metric.infDist_nonneg hη.le), ENNReal.toReal_ofReal']

/-- `|g(x + v) - g(x)| ≤ (‖v‖_p / η)^γ` for `γ ∈ (0, 1]`. -/
lemma cutoff_modulus (hη : 0 < η) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (x v : PiLp p (fun _ : Fin d => ℝ)) :
    |smoothingCutoff A η (x + v) - smoothingCutoff A η x| ≤ (‖v‖ / η) ^ γ := by
  have hr : 0 ≤ ‖v‖ / η := by positivity
  have h1 : |smoothingCutoff A η (x + v) - smoothingCutoff A η x| ≤ 1 :=
    abs_le.2 ⟨by linarith [cutoff_nonneg A (η := η) (x + v), cutoff_le_one A (η := η) x],
      by linarith [cutoff_nonneg A (η := η) x, cutoff_le_one A (η := η) (x + v)]⟩
  rcases (Metric.thickening η A).eq_empty_or_nonempty with hA | hA
  · have h0 : ∀ y, smoothingCutoff A η y = 0 := fun y => by
      rw [smoothingCutoff, hA, Metric.infEDist_empty, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
      simp
    rw [h0, h0, sub_zero, abs_zero]
    positivity
  have h2 : |smoothingCutoff A η (x + v) - smoothingCutoff A η x| ≤ ‖v‖ / η := by
    rw [cutoff_eq_max A hη hA, cutoff_eq_max A hη hA]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h3 : |Metric.infDist (x + v) (Metric.thickening η A) -
        Metric.infDist x (Metric.thickening η A)| ≤ ‖v‖ := by
      have := (Metric.lipschitz_infDist_pt (Metric.thickening η A)).dist_le_mul (x + v) x
      simpa [Real.dist_eq] using this
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hη, abs_sub_comm]
    gcongr
  rcases le_total (‖v‖ / η) 1 with h | h
  · exact h2.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge' hr h hγ.le hγ1)
  · exact h1.trans (Real.one_le_rpow h hγ.le)

/-- The smoothed function `f` is the Hermite average with `α = 0`. -/
lemma gaussianSmoothing_eq_hermiteAvg {σ : ℝ} (x : PiLp p (fun _ : Fin d => ℝ)) :
    gaussianSmoothing A η σ x = hermiteAvg (smoothingCutoff A η) σ 0 x := by
  have hm : Measurable fun z : PiLp p (fun _ : Fin d => ℝ) => smoothingCutoff A η (x + σ • z) :=
    (measurable_cutoff A).comp (by fun_prop)
  rw [gaussianSmoothing, standardGaussian,
    integral_map (WithLp.measurable_toLp _ _).aemeasurable hm.aestronglyMeasurable]
  simp [hermiteAvg, He]

end HigherOrderYurinskii
