import HigherOrderYurinskii.Setup
import HigherOrderYurinskii.Smoothing

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

/-- Orthogonality of univariate Hermite polynomials. -/
lemma integral_He_mul_He (m n : ℕ) :
    ∫ x, He m x * He n x ∂(gaussianReal 0 1) = if m = n then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [He]
    | succ m =>
      have h := integral_mul_hermite_succ 1 m
      simpa [He] using h
  | succ n ih =>
    have h := integral_mul_hermite_succ (Polynomial.hermite m) n
    simp only [map_mul] at h
    change ∫ x, He m x * He (n + 1) x ∂(gaussianReal 0 1) = _ at h
    rw [h]
    cases m with
    | zero => simp
    | succ m =>
      rw [derivative_hermite_succ]
      calc _ = ∫ x : ℝ, ((m : ℝ) + 1) * (He m x * He n x) ∂(gaussianReal 0 1) := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            simp [He]; ring
        _ = _ := by
            rw [integral_const_mul, ih]
            by_cases hmn : m = n
            · subst hmn; simp [Nat.factorial_succ]
            · simp [hmn]

/-- Orthogonality of multivariate Hermite polynomials: `E{H_α(Z) H_α'(Z)} = α! 𝟙{α = α'}`.
Cited in the paper from Samworth and Shah (2026), Exercise 4.1. -/
theorem hermite_orthogonality {d : ℕ} (α α' : Fin d → ℕ) :
    ∫ z, (∏ j, He (α j) (z j)) * (∏ j, He (α' j) (z j)) ∂(stdG d) =
      if α = α' then (multiFactorial α : ℝ) else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (f := fun j x => He (α j) x * He (α' j) x)]
  simp_rw [integral_He_mul_He]
  by_cases h : α = α'
  · subst h; simp [multiFactorial]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

end HigherOrderYurinskii
