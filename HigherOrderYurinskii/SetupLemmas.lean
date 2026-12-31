import HigherOrderYurinskii.Setup

/-! Elementary properties of the quantities defined in `Setup.lean`. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

section
variable {d : ℕ} {p : ℝ≥0∞}

lemma norm2_nonneg (x : PiLp p (fun _ : Fin d => ℝ)) : 0 ≤ norm2 x := norm_nonneg _

lemma continuous_norm2 : Continuous (norm2 : PiLp p (fun _ : Fin d => ℝ) → ℝ) :=
  continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (PiLp.continuous_ofLp p _))

lemma norm2_eq_zero {x : PiLp p (fun _ : Fin d => ℝ)} : norm2 x = 0 ↔ x = 0 := by
  simp [norm2]

/-- The `ℓ_p`-norm is bounded by a multiple of the Euclidean norm. -/
lemma exists_norm_le_norm2 [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : PiLp p (fun _ : Fin d => ℝ), ‖x‖ ≤ C * norm2 x := by
  let L : PiLp 2 (fun _ : Fin d => ℝ) →ₗ[ℝ] PiLp p (fun _ : Fin d => ℝ) :=
    { toFun := fun x => WithLp.toLp p (WithLp.ofLp x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun x => ?_⟩
  exact (LinearMap.toContinuousLinearMap L).le_opNorm (WithLp.toLp 2 (WithLp.ofLp x))

lemma phi_pos (hd : 0 < d) [hp : Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) : 0 < phi p d t := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold phi
  split_ifs with h1 h2
  · have : 0 < Real.log (2 * d) := Real.log_pos (by linarith)
    positivity
  all_goals
    have : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' h1
    positivity

lemma psi_pos (hd : 0 < d) [Fact (1 ≤ p)] : 0 < psi p d := phi_pos hd le_rfl

lemma psi_le_phi [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) : psi p d ≤ phi p d t := by
  unfold psi phi
  split_ifs
  · linarith
  · have : 0 ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) * t := by positivity
    linarith
  · linarith

end

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)} {k : ℕ} {γ : ℝ} {m : ℕ} {κ : ℕ → ℕ}

lemma beta_integrand_nonneg (a : ℕ) (b : ℝ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    0 ≤ norm2 x ^ a * ‖x‖ ^ b := by
  have := norm2_nonneg x
  positivity

lemma beta_nonneg (a : ℕ) (b : ℝ) (i : Fin n) : 0 ≤ beta μ X Y a b i :=
  mul_nonneg (by positivity) (integral_nonneg fun _ =>
    add_nonneg (beta_integrand_nonneg ..) (beta_integrand_nonneg ..))

lemma betaBar_nonneg (a : ℕ) (b : ℝ) : 0 ≤ betaBar μ X Y a b :=
  div_nonneg (Finset.sum_nonneg fun _ _ => beta_nonneg ..) (by positivity)

omit [Fact (1 ≤ p)] in
lemma Delta_nonneg (s : ℝ) : 0 ≤ Delta μ X Y k s := by unfold Delta; positivity

lemma Gamma_nonneg {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) : 0 ≤ Gamma μ X Y k γ m κ η s :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ℓ _ => by
    have h1 := betaBar_nonneg (μ := μ) (X := X) (Y := Y) (κ ℓ) γ
    have h2 := beta_nonneg (μ := μ) (X := X) (Y := Y) (κ ℓ) γ i
    positivity

lemma measurable_partialSum (hX : ∀ i, Measurable (X i)) : Measurable (partialSum X) :=
  Finset.measurable_sum _ fun i _ => hX i

/-- Lower-order mixed moments are finite. -/
lemma integrable_mixed [IsFiniteMeasure μ] {V : Ω → PiLp p (fun _ : Fin d => ℝ)}
    (hV : Measurable V) {r : ℝ} (hr : Integrable (fun ω => norm2 (V ω) ^ r) μ)
    {a : ℕ} {b : ℝ} (hb : 0 ≤ b) (hab : a + b ≤ r) :
    Integrable (fun ω => norm2 (V ω) ^ a * ‖V ω‖ ^ b) μ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_norm2 (d := d) (p := p)
  refine (((integrable_const (1 : ℝ)).add hr).const_mul (C ^ b)).mono' ?_
    (ae_of_all _ fun ω => ?_)
  · exact (((continuous_norm2.measurable.comp hV).pow_const a).mul
      ((measurable_norm.comp hV).pow_const b)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (beta_integrand_nonneg ..)]
    have h0 := norm2_nonneg (V ω)
    have h1 : ‖V ω‖ ^ b ≤ C ^ b * norm2 (V ω) ^ b := by
      rw [← Real.mul_rpow hC h0]
      exact Real.rpow_le_rpow (norm_nonneg _) (h _) hb
    have h2 : norm2 (V ω) ^ a * norm2 (V ω) ^ b ≤ 1 + norm2 (V ω) ^ r := by
      rcases le_total (norm2 (V ω)) 1 with h3 | h3
      · have h4 : norm2 (V ω) ^ a * norm2 (V ω) ^ b ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ h0 h3) (Real.rpow_le_one h0 h3 hb) (by positivity) zero_le_one
        have : 0 ≤ norm2 (V ω) ^ r := by positivity
        linarith
      · rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
        have := Real.rpow_le_rpow_of_exponent_le h3 hab
        linarith
    calc _ ≤ norm2 (V ω) ^ a * (C ^ b * norm2 (V ω) ^ b) := by gcongr
      _ = C ^ b * (norm2 (V ω) ^ a * norm2 (V ω) ^ b) := by ring
      _ ≤ _ := by simp only [Pi.add_apply]; gcongr

end

end HigherOrderYurinskii
