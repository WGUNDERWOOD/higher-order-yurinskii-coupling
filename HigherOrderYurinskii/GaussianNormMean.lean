import HigherOrderYurinskii.Setup
import HigherOrderYurinskii.SetupLemmas
import HigherOrderYurinskii.Smoothing

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

lemma integral_exp_mul_std (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using this

lemma integral_exp_abs_le (t : ℝ) :
    ∫ x, Real.exp (t * |x|) ∂(gaussianReal 0 1) ≤ 2 * Real.exp (t ^ 2 / 2) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t)
  calc _ ≤ ∫ x, (Real.exp (t * x) + Real.exp (-t * x)) ∂(gaussianReal 0 1) := by
        refine integral_mono (integrable_exp_abs t) (h1.add h2) fun x => ?_
        rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h]
        · linarith [Real.exp_pos (-t * x)]
        · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * x)]
    _ = _ := by
        rw [integral_add h1 h2, integral_exp_mul_std, integral_exp_mul_std, neg_sq]; ring

lemma abs_rpow_le_exp {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q ≤ √q ^ q * Real.exp (-q) * Real.exp (√q * |x|) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have h1 : |x| / √q ≤ Real.exp (|x| / √q - 1) := by
    linarith [Real.add_one_le_exp (|x| / √q - 1)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hq.le
  rw [Real.div_rpow (abs_nonneg x) hs.le, div_le_iff₀ (by positivity), ← Real.exp_mul] at h2
  refine h2.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  have : q = √q * √q := (Real.mul_self_sqrt hq.le).symm
  have h3 : |x| / √q * q = √q * |x| := by
    nth_rw 2 [this]; field_simp
  linarith

lemma integrable_abs_rpow {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 1) := by
  refine ((integrable_exp_abs √q).const_mul (√q ^ q * Real.exp (-q))).mono'
    (continuous_abs.rpow_const fun _ => Or.inr hq.le).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact abs_rpow_le_exp hq x

/-- Absolute moments of the standard normal distribution. -/
lemma integral_abs_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    ∫ x, |x| ^ q ∂(gaussianReal 0 1) ≤ √q ^ q := by
  have hq0 : 0 < q := by linarith
  rcases le_total q 2 with h2 | h2
  · have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa [He] using integrable_He_sq 1
    have hsq1 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by simpa [He] using integral_He_sq 1
    have h1 : 1 ≤ √q ^ q := Real.one_le_rpow (Real.one_le_sqrt.2 hq) hq0.le
    refine le_trans ?_ h1
    calc _ ≤ ∫ x, ((1 - q / 2) + q / 2 * x ^ 2) ∂(gaussianReal 0 1) := by
          refine integral_mono (integrable_abs_rpow hq0)
            ((integrable_const _).add (hsq.const_mul _)) fun x => ?_
          have h := rpow_one_add_le_one_add_mul_self (s := x ^ 2 - 1)
            (by nlinarith [sq_nonneg x]) (p := q / 2) (by linarith) (by linarith)
          have h3 : (1 + (x ^ 2 - 1)) ^ (q / 2) = |x| ^ q := by
            rw [add_sub_cancel, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
            congr 1; push_cast; ring
          rw [h3] at h
          simp only
          linarith
      _ = 1 := by
          rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const_mul, hsq1]
          simp
  · calc _ ≤ ∫ x, √q ^ q * Real.exp (-q) * Real.exp (√q * |x|) ∂(gaussianReal 0 1) :=
          integral_mono (integrable_abs_rpow hq0) ((integrable_exp_abs √q).const_mul _)
            fun x => abs_rpow_le_exp hq0 x
      _ ≤ √q ^ q * Real.exp (-q) * (2 * Real.exp (q / 2)) := by
          rw [integral_const_mul]
          gcongr
          simpa [Real.sq_sqrt hq0.le] using integral_exp_abs_le √q
      _ = √q ^ q * (2 * Real.exp (-(q / 2))) := by
          rw [show -(q / 2) = -q + q / 2 by ring, Real.exp_add]; ring
      _ ≤ √q ^ q * 1 := by
          gcongr
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (q / 2)]
      _ = _ := mul_one _

lemma coord_integral {d : ℕ} (j : Fin d) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z : Fin d → ℝ => f (z j)) (stdG d) ∧
      ∫ z, f (z j) ∂(stdG d) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have h := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
  have hf' : AEStronglyMeasurable f ((stdG d).map (Function.eval j)) := by
    rw [h.map_eq]; exact hf.1
  refine ⟨h.integrable_comp_of_integrable hf, ?_⟩
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf']

/-- Bound on the expected Gaussian `ℓ_p`-norm: `E‖Z‖_p ≤ ψ_{p,d}`.
Cited in the paper from Cattaneo, Masini and Underwood (2025), Lemma SA.4. -/
theorem gaussian_norm_mean {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∫ z, ‖z‖ ∂(standardGaussian d p) ≤ psi p d := by
  have hψ := psi_pos (p := p) hd
  rw [standardGaussian, integral_map (WithLp.measurable_toLp _ _).aemeasurable
    continuous_norm.aestronglyMeasurable]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hp : p = ∞
  · subst hp
    set l := psi ∞ d with hl
    have hl2 : l ^ 2 = 2 * Real.log (2 * d) := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
      simp only [hl, psi, phi, if_true, add_zero]
      exact Real.sq_sqrt (by positivity)
    have hi := fun j : Fin d => coord_integral j (integrable_exp_abs l)
    have hpt : ∀ z : Fin d → ℝ, ‖WithLp.toLp ∞ z‖ ≤
        l⁻¹ * (Real.exp (-l ^ 2) * ∑ j, Real.exp (l * |z j|) + (l ^ 2 - 1)) := fun z => by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ‖z j‖)
      have hn : ‖WithLp.toLp ∞ z‖ = |z j| := by
        rw [PiLp.norm_eq_ciSup]; exact hj.symm
      rw [hn, ← div_eq_inv_mul, le_div_iff₀ hψ]
      have h1 : Real.exp (l * |z j|) ≤ ∑ j, Real.exp (l * |z j|) :=
        Finset.single_le_sum (f := fun j => Real.exp (l * |z j|))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      have h2 := Real.add_one_le_exp (-l ^ 2 + l * |z j|)
      rw [Real.exp_add] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-l ^ 2)).le
      linarith
    have hs : Integrable (fun z : Fin d → ℝ => ∑ j, Real.exp (l * |z j|)) (stdG d) :=
      integrable_finset_sum _ fun j _ => (hi j).1
    calc _ ≤ ∫ z, l⁻¹ * (Real.exp (-l ^ 2) * ∑ j, Real.exp (l * |z j|) + (l ^ 2 - 1))
          ∂(stdG d) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (((hs.const_mul _).add (integrable_const _)).const_mul _) (ae_of_all _ hpt)
      _ = l⁻¹ * (Real.exp (-l ^ 2) * ∑ _j : Fin d, ∫ x, Real.exp (l * |x|) ∂(gaussianReal 0 1)
            + (l ^ 2 - 1)) := by
          rw [integral_const_mul, integral_add (hs.const_mul _) (integrable_const _),
            integral_const_mul, integral_finset_sum _ fun j _ => (hi j).1]
          simp_rw [fun j => (hi j).2]
          simp
      _ ≤ l⁻¹ * (Real.exp (-l ^ 2) * ∑ _j : Fin d, 2 * Real.exp (l ^ 2 / 2) + (l ^ 2 - 1)) := by
          gcongr
          exact integral_exp_abs_le l
      _ = l⁻¹ * (1 + (l ^ 2 - 1)) := by
          congr 2
          have h4 : Real.exp (l ^ 2 / 2) = 2 * d := by
            rw [hl2, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]
          have h5 : Real.exp (-l ^ 2) = (2 * d * (2 * d) : ℝ)⁻¹ := by
            rw [Real.exp_neg, ← h4, ← Real.exp_add]; congr 2; ring
          rw [h4, h5]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ = l := by field_simp; ring
  · set q := p.toReal with hq
    have hq1 : 1 ≤ q := by
      have := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      simpa using this
    have hq0 : 0 < q := by linarith
    set M := psi p d with hM
    have hMeq : M = √q * (d : ℝ) ^ (1 / q) := by
      simp only [hM, psi, phi, if_neg hp, mul_zero, add_zero, ite_self, ← hq]
    have hMq : M ^ q = √q ^ q * d := by
      rw [hMeq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd0.le,
        one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hi := fun j : Fin d => coord_integral j (integrable_abs_rpow hq0)
    have hs : Integrable (fun z : Fin d → ℝ => ∑ j, |z j| ^ q) (stdG d) :=
      integrable_finset_sum _ fun j _ => (hi j).1
    have hpt : ∀ z : Fin d → ℝ, ‖WithLp.toLp p z‖ ≤
        M / q * ((M ^ q)⁻¹ * ∑ j, |z j| ^ q + (q - 1)) := fun z => by
      have hn : ‖WithLp.toLp p z‖ ^ q = ∑ j, |z j| ^ q := by
        rw [PiLp.norm_eq_sum hq0, ← hq, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
        rfl
      rw [← hn]
      set y := ‖WithLp.toLp p z‖
      have hy : 0 ≤ y := norm_nonneg _
      have h := one_add_mul_self_le_rpow_one_add (s := y / M - 1)
        (by linarith [div_nonneg hy hψ.le]) hq1
      rw [add_sub_cancel, Real.div_rpow hy hψ.le] at h
      have h2 : y = M / q * (1 + q * (y / M - 1) + (q - 1)) := by field_simp; ring
      rw [h2]
      have h3 : (M ^ q)⁻¹ * y ^ q = y ^ q / M ^ q := by rw [div_eq_inv_mul]
      rw [← h2, h3]
      nth_rw 1 [h2]
      gcongr
    calc _ ≤ ∫ z, M / q * ((M ^ q)⁻¹ * ∑ j, |z j| ^ q + (q - 1)) ∂(stdG d) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (((hs.const_mul _).add (integrable_const _)).const_mul _) (ae_of_all _ hpt)
      _ = M / q * ((M ^ q)⁻¹ * ∑ _j : Fin d, ∫ x, |x| ^ q ∂(gaussianReal 0 1) + (q - 1)) := by
          rw [integral_const_mul, integral_add (hs.const_mul _) (integrable_const _),
            integral_const_mul, integral_finset_sum _ fun j _ => (hi j).1]
          simp_rw [fun j => (hi j).2]
          simp
      _ ≤ M / q * ((M ^ q)⁻¹ * ∑ _j : Fin d, √q ^ q + (q - 1)) := by
          gcongr
          exact integral_abs_rpow_le hq1
      _ = M := by
          have h6 : (M ^ q)⁻¹ * ∑ _j : Fin d, √q ^ q = 1 := by
            rw [hMq]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
          rw [h6]; field_simp; ring

end HigherOrderYurinskii
