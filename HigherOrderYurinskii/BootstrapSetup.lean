import HigherOrderYurinskii.Setup

/-! The bootstrap schemes (`ass:bootstrap`, `ass:multiplier`) and the constants `M_q`. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {p : ℝ≥0∞}

/-- The nonparametric bootstrap (`ass:bootstrap`). Conditional on the data `(X₁, …, Xₙ)`, the
variables `X₁*, …, Xₙ*` are i.i.d. from the empirical measure: their joint conditional probability
of a measurable box `A₁ × ⋯ × Aₙ` is `∏ i, (∑ j, 𝟙{X_j ∈ A_i}) / n`. -/
structure NonparametricBootstrap {E : Type*} [MeasurableSpace E] (μ : Measure Ω)
    (X Xs : Fin n → Ω → E) : Prop where
  measurable_X : ∀ i, Measurable (X i)
  measurable_Xs : ∀ i, Measurable (Xs i)
  condProb : ∀ A : Fin n → Set E, (∀ i, MeasurableSet (A i)) →
    μ⟦{ω | ∀ i, Xs i ω ∈ A i} | MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi⟧
      =ᵐ[μ] fun ω => ∏ i, (∑ j, (A i).indicator (fun _ => (1 : ℝ)) (X j ω)) / n

/-- Multiplier bootstrap weights of order `k` (`ass:multiplier`). -/
structure MultiplierWeights (μ : Measure Ω) (k : ℕ) (χ : Fin n → Ω → ℝ) : Prop where
  order : k = 2 ∨ k = 3
  measurable : ∀ i, Measurable (χ i)
  indep : iIndepFun χ μ
  mean : ∀ i, ∫ ω, χ i ω ∂μ = 0
  second : ∀ i, ∫ ω, χ i ω ^ 2 ∂μ = 1
  moment_k : ∀ i, ∫ ω, χ i ω ^ k ∂μ = 1
  norm_le : ∀ i, eLpNorm (χ i) 4 μ ≤ 2

/-- The sample mean `X̄ₙ`. -/
noncomputable def sampleMean [Fact (1 ≤ p)] (X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)) (ω : Ω) :
    PiLp p (fun _ : Fin d => ℝ) :=
  (n : ℝ)⁻¹ • ∑ i, X i ω

/-- The constant `M_q`, given by `M_q ^ 4 = (∑ i, E ‖X_i - m‖_q ^ 4) / n`. -/
noncomputable def fourthMoment (μ : Measure Ω) (X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (m : PiLp p (fun _ : Fin d => ℝ)) (q : ℝ≥0∞) : ℝ :=
  ((∑ i, ∫ ω, ‖WithLp.toLp q (WithLp.ofLp (X i ω - m))‖ ^ 4 ∂μ) / n) ^ (1 / 4 : ℝ)

/-- `Y` consists of the bootstrap summands `Y_i*`, from either the nonparametric bootstrap
(`it:thm_bootstrap_nonparametric`) or the multiplier bootstrap of order `k`
(`it:thm_bootstrap_multiplier`). -/
def IsBootstrap [Fact (1 ≤ p)] (μ : Measure Ω) (k : ℕ)
    (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)) : Prop :=
  (∃ Xs : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ), NonparametricBootstrap μ X Xs ∧
    ∀ i ω, Y i ω = Xs i ω - sampleMean X ω) ∨
  (∃ χ : Fin n → Ω → ℝ, MultiplierWeights μ k χ ∧
    IndepFun (fun ω i => χ i ω) (fun ω i => X i ω) μ ∧
    ∀ i ω, Y i ω = χ i ω • (X i ω - sampleMean X ω))

end HigherOrderYurinskii
