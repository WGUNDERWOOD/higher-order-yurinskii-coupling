import HigherOrderYurinskii.Setup
import HigherOrderYurinskii.SetupLemmas
import HigherOrderYurinskii.BorelApproximation
import HigherOrderYurinskii.Strassen

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- Strassen's theorem applied to a pair of random vectors. -/
lemma exists_coupling {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S T : Ω → PiLp p (fun _ : Fin d => ℝ)}
    (hS : Measurable S) (hT : Measurable T) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (h : ∀ A, MeasurableSet A →
      μ.real {ω | S ω ∈ A} - μ.real {ω | T ω ∈ Metric.thickening ε A} ≤ ε') :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω')
      (S' T' : Ω' → PiLp p (fun _ : Fin d => ℝ)),
      IsProbabilityMeasure ν ∧ IdentDistrib S' S ν μ ∧ IdentDistrib T' T ν μ ∧
      ν.real {ω | ε < ‖S' ω - T' ω‖} ≤ ε' := by
  have := Measure.isProbabilityMeasure_map (μ := μ) hS.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := μ) hT.aemeasurable
  obtain ⟨π, hπ, h1, h2, h3⟩ := strassen (μ.map S) (μ.map T) hε hε' fun A hA => by
    rw [map_measureReal_apply hS hA,
      map_measureReal_apply hT Metric.isClosed_cthickening.measurableSet]
    have h4 : μ.real {ω | T ω ∈ Metric.thickening ε A} ≤
        μ.real (T ⁻¹' Metric.cthickening ε A) :=
      measureReal_mono fun ω hω => Metric.thickening_subset_cthickening ε A hω
    have h5 := h A hA
    change μ.real {ω | S ω ∈ A} ≤ _
    linarith
  refine ⟨_, _, π, Prod.fst, Prod.snd, hπ, ⟨by fun_prop, hS.aemeasurable, h1⟩,
    ⟨by fun_prop, hT.aemeasurable, h2⟩, ?_⟩
  simpa only [dist_eq_norm] using h3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}
  {k : ℕ} {γ : ℝ} {m : ℕ} {κ : ℕ → ℕ}

/-- Higher-order Yurinskii coupling (`thm:yurinskii`). -/
theorem yurinskii (h : DataAssumption μ X Y k γ m κ) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω')
      (S' T' : Ω' → PiLp p (fun _ : Fin d => ℝ)),
      IsProbabilityMeasure ν ∧
      IdentDistrib S' (partialSum X) ν μ ∧ IdentDistrib T' (partialSum Y) ν μ ∧
      ν.real {ω | 3 * η < ‖S' ω - T' ω‖} ≤
        2 * Real.exp (-t ^ 2 / 2) +
          n * betaBar μ X Y k γ * phi p d t ^ k / η ^ ((k : ℝ) + γ) +
          Delta μ X Y k (phi p d t / η) + Gamma μ X Y k γ m κ η (phi p d t / η) := by
  have h1 := phi_pos (p := p) h.d_pos ht.le
  have h2 := betaBar_nonneg (μ := μ) (X := X) (Y := Y) k γ
  have h3 := Delta_nonneg (μ := μ) (X := X) (Y := Y) (k := k) (phi p d t / η)
  have h4 := Gamma_nonneg (μ := μ) (X := X) (Y := Y) (k := k) (γ := γ) (m := m) (κ := κ) hη
    (div_pos h1 hη).le
  exact exists_coupling (measurable_partialSum h.measurable_X)
    (measurable_partialSum h.measurable_Y) (by positivity) (by positivity)
    fun A hA => borel_approximation h ht hη hA

/-- Higher-order Yurinskii coupling under exact moment matching up to order `k`
(`eq:yurinskii_matching`). -/
theorem yurinskii_matching (h : DataAssumption μ X Y k γ m κ) {η : ℝ} (hη : 0 < η)
    (hmatch : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 k → ∀ i,
      ∫ ω, monomial α (X i ω) ∂μ = ∫ ω, monomial α (Y i ω) ∂μ)
    (hbeta : 0 < betaBar μ X Y k γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω')
      (S' T' : Ω' → PiLp p (fun _ : Fin d => ℝ)),
      IsProbabilityMeasure ν ∧
      IdentDistrib S' (partialSum X) ν μ ∧ IdentDistrib T' (partialSum Y) ν μ ∧
      ν.real {ω | 3 * η < ‖S' ω - T' ω‖} ≤
        3 * n * betaBar μ X Y k γ / η ^ ((k : ℝ) + γ) *
          phi p d (√(2 * Real.posLog
            (η ^ ((k : ℝ) + γ) / (n * betaBar μ X Y k γ * psi p d ^ k)))) ^ k := by
  have hd : ∀ α : Fin d → ℕ, ∀ ℓ ∈ Finset.Icc 1 k, α ∈ multiIndices d ℓ →
      ∀ i, delta μ X Y α i = 0 := fun α ℓ hℓ hα i => by
    have : ∑ j, α j = ℓ := (Finset.mem_piAntidiag.1 hα).1
    exact sub_eq_zero.2 (hmatch α (this ▸ hℓ) i)
  have hDelta : ∀ s, 0 < s → Delta μ X Y k s = 0 := fun s _ => by
    unfold Delta
    rw [Finset.sum_eq_zero, Real.sqrt_zero, mul_zero]
    refine fun ℓ hℓ => Finset.sum_eq_zero fun α hα => ?_
    simp [deltaBar, hd α ℓ hℓ hα]
  have hGamma : ∀ s, 0 < s → Gamma μ X Y k γ m κ η s = 0 := fun s _ => by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ℓ hℓ => ?_
    have hℓ' : ℓ ∈ Finset.Icc 1 k := by simp only [Finset.mem_Icc] at hℓ ⊢; omega
    rw [Finset.sum_eq_zero fun α hα => by simp [hd α ℓ hℓ' hα], Real.sqrt_zero, mul_zero]
  have h1 := phi_pos (p := p) h.d_pos (Real.sqrt_nonneg (2 * Real.posLog
    (η ^ ((k : ℝ) + γ) / (n * betaBar μ X Y k γ * psi p d ^ k))))
  have hn : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  exact exists_coupling (measurable_partialSum h.measurable_X)
    (measurable_partialSum h.measurable_Y) (by positivity) (by positivity)
    fun A hA => borel_approximation_matching h hη hDelta hGamma hbeta hA

end HigherOrderYurinskii
