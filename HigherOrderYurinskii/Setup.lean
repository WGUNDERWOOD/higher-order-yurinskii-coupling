import Mathlib

/-! Notation and standing assumption (`ass:data`) for the higher-order Yurinskii coupling. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- The multi-indices `α ∈ ℕ₀^d` with `|α| = ℓ`. -/
def multiIndices (d ℓ : ℕ) : Finset (Fin d → ℕ) := Finset.piAntidiag Finset.univ ℓ

/-- The multi-index factorial `α!`. -/
def multiFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j, (α j).factorial

/-- The monomial `x^α`. -/
def monomial {d : ℕ} {p : ℝ≥0∞} (α : Fin d → ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  ∏ j, x j ^ α j

/-- The Euclidean norm on `ℝ^d`; the native norm on `PiLp p` is the `ℓ_p`-norm. -/
noncomputable def norm2 {d : ℕ} {p : ℝ≥0∞} (x : PiLp p (fun _ : Fin d => ℝ)) : ℝ :=
  ‖WithLp.toLp 2 (WithLp.ofLp x)‖

/-- The function `φ_{p,d}(t)`. -/
noncomputable def phi (p : ℝ≥0∞) (d : ℕ) (t : ℝ) : ℝ :=
  if p = ∞ then √(2 * Real.log (2 * d)) + t
  else if p < 2 then
    √p.toReal * (d : ℝ) ^ (1 / p.toReal) + (d : ℝ) ^ (1 / p.toReal - 1 / 2) * t
  else √p.toReal * (d : ℝ) ^ (1 / p.toReal) + t

/-- The constant `ψ_{p,d} = φ_{p,d}(0)`. -/
noncomputable def psi (p : ℝ≥0∞) (d : ℕ) : ℝ := phi p d 0

section
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The partial sum `S_n = ∑ i, X_i`. -/
noncomputable def partialSum (X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)) (ω : Ω) :
    PiLp p (fun _ : Fin d => ℝ) :=
  ∑ i, X i ω

/-- The moment discrepancy `δ_{α,i}`. -/
noncomputable def delta (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (α : Fin d → ℕ) (i : Fin n) : ℝ :=
  ∫ ω, monomial α (X i ω) ∂μ - ∫ ω, monomial α (Y i ω) ∂μ

/-- The average moment discrepancy `δ̄_α`. -/
noncomputable def deltaBar (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (α : Fin d → ℕ) : ℝ :=
  (∑ i, delta μ X Y α i) / n

/-- The absolute moment `β_{a,b,i}`. -/
noncomputable def beta (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (a : ℕ) (b : ℝ) (i : Fin n) : ℝ :=
  1 / √(a.factorial : ℝ) *
    ∫ ω, (norm2 (X i ω) ^ a * ‖X i ω‖ ^ b + norm2 (Y i ω) ^ a * ‖Y i ω‖ ^ b) ∂μ

/-- The average absolute moment `β̄_{a,b}`. -/
noncomputable def betaBar (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (a : ℕ) (b : ℝ) : ℝ :=
  (∑ i, beta μ X Y a b i) / n

/-- The moment discrepancy term `Δ(s)`. -/
noncomputable def Delta (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (k : ℕ) (s : ℝ) : ℝ :=
  n / 2 * √(∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ multiIndices d ℓ,
    deltaBar μ X Y α ^ 2 * s ^ (2 * ℓ) / multiFactorial α)

/-- The homogenization term `Γ_η(s)`; here `κ ℓ` is the paper's `k_ℓ`. -/
noncomputable def Gamma (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (k : ℕ) (γ : ℝ) (m : ℕ) (κ : ℕ → ℕ) (η s : ℝ) : ℝ :=
  ∑ i, ∑ ℓ ∈ Finset.Icc (m + 1) k,
    (2 * s) ^ (ℓ + κ ℓ) / (2 * η ^ γ) *
      (betaBar μ X Y (κ ℓ) γ + beta μ X Y (κ ℓ) γ i) *
      √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α)

/-- The standing assumption (`ass:data`). The condition `p ∈ [1, ∞]` is `Fact (1 ≤ p)`. -/
structure DataAssumption (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (k : ℕ) (γ : ℝ) (m : ℕ) (κ : ℕ → ℕ) : Prop where
  n_pos : 0 < n
  d_pos : 0 < d
  measurable_X : ∀ i, Measurable (X i)
  measurable_Y : ∀ i, Measurable (Y i)
  indep_X : iIndepFun X μ
  indep_Y : iIndepFun Y μ
  gamma_pos : 0 < γ
  gamma_le_one : γ ≤ 1
  integrable_X : ∀ i, Integrable (fun ω => norm2 (X i ω) ^ ((k : ℝ) + γ)) μ
  integrable_Y : ∀ i, Integrable (fun ω => norm2 (Y i ω) ^ ((k : ℝ) + γ)) μ
  m_le : m ≤ k
  moment_X : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m →
    ∃ c : ℝ, ∀ i, ∫ ω, monomial α (X i ω) ∂μ = c
  moment_Y : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m →
    ∃ c : ℝ, ∀ i, ∫ ω, monomial α (Y i ω) ∂μ = c
  kappa_le : ∀ ℓ ∈ Finset.Icc (m + 1) k, κ ℓ ≤ m

end

end HigherOrderYurinskii
