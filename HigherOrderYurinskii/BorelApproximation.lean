import HigherOrderYurinskii.Setup
import HigherOrderYurinskii.SetupLemmas
import HigherOrderYurinskii.Smoothing
import HigherOrderYurinskii.Lindeberg
import HigherOrderYurinskii.GaussianNormTail

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}
  {k : ℕ} {γ : ℝ} {m : ℕ} {κ : ℕ → ℕ}

/-- Borel set approximation (`lem:borel`), general bound. -/
theorem borel_approximation (h : DataAssumption μ X Y k γ m κ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {A : Set (PiLp p (fun _ : Fin d => ℝ))} (hA : MeasurableSet A) :
    μ.real {ω | partialSum X ω ∈ A} -
        μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} ≤
      2 * Real.exp (-t ^ 2 / 2) +
        n * betaBar μ X Y k γ * phi p d t ^ k / η ^ ((k : ℝ) + γ) +
        Delta μ X Y k (phi p d t / η) + Gamma μ X Y k γ m κ η (phi p d t / η) := by
  have hφ := phi_pos (p := p) h.d_pos ht.le
  set φ := phi p d t
  have hσ : 0 < η / φ := div_pos hη hφ
  set f := gaussianSmoothing A η (η / φ)
  obtain ⟨hf, -, -, hs⟩ := smoothing A hη hσ
  set ε := (standardGaussian d p {z | η / (η / φ) < ‖z‖}).toReal with hε
  have hε1 : ε ≤ Real.exp (-t ^ 2 / 2) := by
    have := gaussian_norm_tail h.d_pos (p := p) ht.le
    rw [hε, div_div_cancel₀ hη.ne']
    exact this
  have hprob : IsProbabilityMeasure (standardGaussian d p) :=
    Measure.isProbabilityMeasure_map (WithLp.measurable_toLp _ _).aemeasurable
  have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
  have hε2 : ε ≤ 1 := by simpa [Measure.real] using
    (measureReal_le_one (μ := standardGaussian d p) (s := {z | η / (η / φ) < ‖z‖}))
  have hSm := measurable_partialSum h.measurable_X
  have hTm := measurable_partialSum h.measurable_Y
  have hBm : MeasurableSet (Metric.thickening (3 * η) A) := Metric.isOpen_thickening.measurableSet
  have hf0 : ∀ x, 0 ≤ f x := fun x => integral_nonneg fun z => cutoff_nonneg A _
  have hf1 : ∀ x, f x ≤ 1 := fun x => (hs x).2.trans (by
    by_cases hx : x ∈ Metric.thickening (3 * η) A
    · simp [hx]
    · simpa [hx] using hε2)
  have hfi : ∀ {V : Ω → PiLp p (fun _ : Fin d => ℝ)}, Measurable V →
      Integrable (fun ω => f (V ω)) μ := fun {V} hV =>
    (integrable_const (1 : ℝ)).mono' (hf.continuous.measurable.comp hV).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hf0 _)]; exact hf1 _)
  have hind : ∀ {V : Ω → PiLp p (fun _ : Fin d => ℝ)} (_ : Measurable V)
      {B : Set (PiLp p (fun _ : Fin d => ℝ))} (_ : MeasurableSet B),
      Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) (V ω)) μ ∧
      ∫ ω, B.indicator (fun _ => (1 : ℝ)) (V ω) ∂μ = μ.real {ω | V ω ∈ B} := fun {V} hV {B} hB => by
    have : (fun ω => B.indicator (fun _ => (1 : ℝ)) (V ω)) =
        (V ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
      ext ω; rfl
    rw [this]
    refine ⟨(integrable_const _).indicator (hV hB), ?_⟩
    rw [integral_indicator_const _ (hV hB)]
    rw [smul_eq_mul, mul_one]; rfl
  have hS : (1 - ε) * μ.real {ω | partialSum X ω ∈ A} ≤ ∫ ω, f (partialSum X ω) ∂μ := by
    rw [← (hind hSm hA).2, ← integral_const_mul]
    exact integral_mono ((hind hSm hA).1.const_mul _) (hfi hSm) fun ω => (hs _).1
  have hT : ∫ ω, f (partialSum Y ω) ∂μ ≤
      ε + (1 - ε) * μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} := by
    calc _ ≤ ∫ ω, (ε + (1 - ε) * (Metric.thickening (3 * η) A).indicator (fun _ => (1 : ℝ))
          (partialSum Y ω)) ∂μ :=
          integral_mono (hfi hTm) ((integrable_const _).add ((hind hTm hBm).1.const_mul _))
            fun ω => (hs _).2
      _ = _ := by
          rw [integral_add (integrable_const _) ((hind hTm hBm).1.const_mul _),
            integral_const_mul, (hind hTm hBm).2]
          simp
  have hL := lindeberg (A := A) h hη hσ
  rw [integral_sub (hfi hSm) (hfi hTm), one_div_div] at hL
  have hp1 : μ.real {ω | partialSum X ω ∈ A} ≤ 1 := measureReal_le_one
  have hp2 : 0 ≤ μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} := measureReal_nonneg
  have hm1 := mul_le_mul_of_nonneg_left hp1 hε0
  have hm2 := mul_nonneg hε0 hp2
  have hpow : n * betaBar μ X Y k γ / ((η / φ) ^ k * η ^ γ) =
      n * betaBar μ X Y k γ * φ ^ k / η ^ ((k : ℝ) + γ) := by
    rw [Real.rpow_add hη, Real.rpow_natCast, div_pow]
    field_simp
  rw [hpow] at hL
  linarith

/-- Borel set approximation (`lem:borel`), bound when `Δ` and `Γ_η` vanish
(`eq:borel_matching`). -/
theorem borel_approximation_matching (h : DataAssumption μ X Y k γ m κ)
    {η : ℝ} (hη : 0 < η)
    (hDelta : ∀ s, 0 < s → Delta μ X Y k s = 0)
    (hGamma : ∀ s, 0 < s → Gamma μ X Y k γ m κ η s = 0)
    (hbeta : 0 < betaBar μ X Y k γ)
    {A : Set (PiLp p (fun _ : Fin d => ℝ))} (hA : MeasurableSet A) :
    μ.real {ω | partialSum X ω ∈ A} -
        μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} ≤
      3 * n * betaBar μ X Y k γ / η ^ ((k : ℝ) + γ) *
        phi p d (√(2 * Real.posLog
          (η ^ ((k : ℝ) + γ) / (n * betaBar μ X Y k γ * psi p d ^ k)))) ^ k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hψ := psi_pos (p := p) h.d_pos
  set b := betaBar μ X Y k γ
  set E := η ^ ((k : ℝ) + γ) with hE
  have hE0 : 0 < E := by positivity
  set t := √(2 * Real.posLog (E / (n * b * psi p d ^ k))) with ht
  have hψφ : psi p d ^ k ≤ phi p d t ^ k :=
    pow_le_pow_left₀ hψ.le (psi_le_phi (Real.sqrt_nonneg _)) k
  have hD : 0 < n * b * psi p d ^ k := by positivity
  rcases le_or_gt E (n * b * psi p d ^ k) with hle | hgt
  · have h1 : 1 ≤ n * b / E * phi p d t ^ k := by
      calc 1 ≤ n * b * psi p d ^ k / E := (one_le_div hE0).2 hle
        _ = n * b / E * psi p d ^ k := by ring
        _ ≤ _ := by gcongr
    have hp1 : μ.real {ω | partialSum X ω ∈ A} ≤ 1 := measureReal_le_one
    have hp2 : 0 ≤ μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} :=
      measureReal_nonneg
    calc _ ≤ 3 * (n * b / E * phi p d t ^ k) := by linarith
      _ = _ := by ring
  · have hr : 1 < E / (n * b * psi p d ^ k) := (one_lt_div hD).2 hgt
    have hlog : 0 < Real.log (E / (n * b * psi p d ^ k)) := Real.log_pos hr
    have hpl : Real.posLog (E / (n * b * psi p d ^ k)) =
        Real.log (E / (n * b * psi p d ^ k)) :=
      Real.posLog_eq_log (hr.le.trans (le_abs_self _))
    have ht0 : 0 < t := Real.sqrt_pos.2 (by rw [hpl]; positivity)
    have hexp : Real.exp (-t ^ 2 / 2) = n * b * psi p d ^ k / E := by
      rw [ht, Real.sq_sqrt (by rw [hpl]; positivity), hpl,
        show -(2 * Real.log (E / (n * b * psi p d ^ k))) / 2 =
          -Real.log (E / (n * b * psi p d ^ k)) by ring, Real.exp_neg,
        Real.exp_log (by positivity), inv_div]
    have hB := borel_approximation h ht0 hη hA
    have hφ := phi_pos (p := p) h.d_pos ht0.le
    rw [hDelta _ (div_pos hφ hη), hGamma _ (div_pos hφ hη), hexp] at hB
    have h2 : n * b * psi p d ^ k / E ≤ n * b * phi p d t ^ k / E := by gcongr
    calc _ ≤ 3 * (n * b * phi p d t ^ k / E) := by linarith
      _ = _ := by ring

/-- Borel set approximation (`lem:borel`), degenerate case `β̄_{k,γ} = 0`. -/
theorem borel_approximation_degenerate (h : DataAssumption μ X Y k γ m κ)
    (hbeta : betaBar μ X Y k γ = 0) :
    (∀ᵐ ω ∂μ, partialSum X ω = 0) ∧ (∀ᵐ ω ∂μ, partialSum Y ω = 0) ∧
      ∀ {η : ℝ}, 0 < η → ∀ {A : Set (PiLp p (fun _ : Fin d => ℝ))}, MeasurableSet A →
        μ.real {ω | partialSum X ω ∈ A} -
          μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} ≤ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hγ := h.gamma_pos
  have hsum : ∑ i, beta μ X Y k γ i = 0 := by
    simpa [betaBar, hn.ne'] using hbeta
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => beta_nonneg ..).1 hsum
  have hzero : ∀ x : PiLp p (fun _ : Fin d => ℝ), norm2 x ^ k * ‖x‖ ^ γ = 0 → x = 0 := by
    intro x hx
    rcases mul_eq_zero.1 hx with h1 | h1
    · exact norm2_eq_zero.1 (by by_contra h2; exact pow_ne_zero k h2 h1)
    · exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hγ.ne').1 h1)
  have hXY : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∧ Y i ω = 0 := fun i => by
    have h1 := hi i (Finset.mem_univ i)
    have h2 : ∫ ω, (norm2 (X i ω) ^ k * ‖X i ω‖ ^ γ + norm2 (Y i ω) ^ k * ‖Y i ω‖ ^ γ) ∂μ = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 (by positivity)
      · exact h3
    rw [integral_eq_zero_iff_of_nonneg
      (fun ω => add_nonneg (beta_integrand_nonneg ..) (beta_integrand_nonneg ..))
      ((integrable_mixed (h.measurable_X i) (h.integrable_X i) hγ.le le_rfl).add
        (integrable_mixed (h.measurable_Y i) (h.integrable_Y i) hγ.le le_rfl))] at h2
    filter_upwards [h2] with ω hω
    have h3 := (add_eq_zero_iff_of_nonneg (beta_integrand_nonneg ..)
      (beta_integrand_nonneg ..)).1 hω
    exact ⟨hzero _ h3.1, hzero _ h3.2⟩
  have hae := ae_all_iff.2 hXY
  have hS : ∀ᵐ ω ∂μ, partialSum X ω = 0 := by
    filter_upwards [hae] with ω hω
    exact Finset.sum_eq_zero fun i _ => (hω i).1
  have hT : ∀ᵐ ω ∂μ, partialSum Y ω = 0 := by
    filter_upwards [hae] with ω hω
    exact Finset.sum_eq_zero fun i _ => (hω i).2
  refine ⟨hS, hT, fun {η} hη {A} hA => sub_nonpos.2 ?_⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hS, hT] with ω h1 h2 h3
  change partialSum Y ω ∈ Metric.thickening (3 * η) A
  have h3' : partialSum X ω ∈ A := h3
  rw [h2, ← h1]
  exact Metric.self_subset_thickening (by positivity) A h3'

end HigherOrderYurinskii
