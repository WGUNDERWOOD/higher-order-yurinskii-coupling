import HigherOrderYurinskii.CutoffModulus
import HigherOrderYurinskii.Interpolation

/-! Proof of the higher-order Lindeberg interpolation bound (`lem:lindeberg`). -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

lemma sum_centered {n : ℕ} (hn : 0 < n) (δ M : Fin n → ℝ) :
    ∑ i, (δ i - (∑ j, δ j) / n) * M i = (∑ i, ∑ j, δ i * (M i - M j)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ i, ∑ j, δ i * (M i - M j) = n * (δ i * M i) - δ i * ∑ j, M j := fun i => by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp; ring
  simp_rw [h1, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul]
  field_simp

section
variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "V" => PiLp p (fun _ : Fin d => ℝ)

/-- The mixed absolute moment `∫ ‖y‖₂^a ‖y‖_p^γ dM`. -/
noncomputable def mixedMoment (γ : ℝ) (a : ℕ) (M : Measure V) : ℝ :=
  ∫ y, norm2 y ^ a * ‖y‖ ^ γ ∂M

lemma mixedMoment_nonneg (γ : ℝ) (a : ℕ) (M : Measure V) : 0 ≤ mixedMoment γ a M :=
  integral_nonneg fun _ => beta_integrand_nonneg ..

/-- The moment discrepancy in terms of the marginal laws. -/
noncomputable def lawDelta (P Q : Fin n → Measure V) (α : Fin d → ℕ) (i : Fin n) : ℝ :=
  ∫ y, monomial α y ∂(P i) - ∫ y, monomial α y ∂(Q i)

/-- One half of the homogenization term, for one of the two families of laws. -/
noncomputable def lawGamma (P Q : Fin n → Measure V) (γ : ℝ) (k m : ℕ) (κ : ℕ → ℕ) (σ η : ℝ)
    (M : Fin n → Measure V) : ℝ :=
  ∑ i, ∑ ℓ ∈ Finset.Icc (m + 1) k, (2 / σ) ^ (ℓ + κ ℓ) / η ^ γ *
    √(∑ α ∈ multiIndices d ℓ, lawDelta P Q α i ^ 2 / multiFactorial α) *
    ((∑ j, (mixedMoment γ (κ ℓ) (M j) + mixedMoment γ (κ ℓ) (M i))) / n / √((κ ℓ).factorial : ℝ))

variable {σ η γ θ : ℝ} {k m : ℕ} {κ : ℕ → ℕ}

lemma measurable_hermiteAvg {g : V → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (hσ : 0 < σ)
    (α : Fin d → ℕ) : Measurable (hermiteAvg g σ α) :=
  (differentiable_hermiteAvg hg hb hσ α).continuous.measurable

/-- The contribution of a single swap. -/
lemma single_swap_le (P Q : Fin n → Measure V) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {g : V → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ)
    (hP : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (P i))
    (hQ : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (Q i))
    (ρ : Measure (Fin n → V)) [IsProbabilityMeasure ρ] (i : Fin n) :
    ∫ z, ∫ x, hermiteAvg g σ 0 (rest i z + x) ∂(P i) ∂ρ -
        ∫ z, ∫ x, hermiteAvg g σ 0 (rest i z + x) ∂(Q i) ∂ρ ≤
      ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
        lawDelta P Q α i / multiFactorial α * ∫ z, hermiteAvg g σ α (rest i z) ∂ρ +
      (mixedMoment γ k (P i) + mixedMoment γ k (Q i)) / (√(k.factorial : ℝ) * σ ^ k * η ^ γ) := by
  have hm := measurable_hermiteAvg (g := g) hg hb hσ
  have hhi : ∀ α, Integrable (fun z => hermiteAvg g σ α (rest i z)) ρ := fun α =>
    integrable_of_bdd ((hm α).comp (measurable_rest i)) fun z => abs_hermiteAvg_le hb α _
  have hi : ∀ (l : Measure V) [IsProbabilityMeasure l],
      Integrable (fun z => ∫ x, hermiteAvg g σ 0 (rest i z + x) ∂l) ρ := fun l _ =>
    (integrable_of_bdd (F := fun q : (Fin n → V) × V => hermiteAvg g σ 0 (rest i q.1 + q.2))
      ((hm 0).comp (((measurable_rest i).comp measurable_fst).add measurable_snd))
        fun q => abs_hermiteAvg_le hb 0 _).integral_prod_left
  set N := √(k.factorial : ℝ) * σ ^ k * η ^ γ with hN
  have hinner : ∀ ℓ, Integrable (fun z => ∑ α ∈ multiIndices d ℓ,
      lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α (rest i z)) ρ := fun ℓ =>
    integrable_finset_sum _ fun α _ => (hhi α).const_mul _
  have hpoly : Integrable (fun z => ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
      lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α (rest i z)) ρ :=
    integrable_finset_sum _ fun ℓ _ => (hinner ℓ).const_mul _
  have hpt : ∀ w : V, ∫ x, hermiteAvg g σ 0 (w + x) ∂(P i) - ∫ x, hermiteAvg g σ 0 (w + x) ∂(Q i) ≤
      ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
        lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α w +
      (mixedMoment γ k (P i) + mixedMoment γ k (Q i)) / N := fun w => by
    have ht : ∀ y, |hermiteAvg g σ 0 (w + y) - ∑ j ∈ Finset.range (k + 1), (σ ^ j)⁻¹ *
        ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * hermiteAvg g σ ν w| ≤
          N⁻¹ * (norm2 y ^ k * ‖y‖ ^ γ) := fun y =>
      (taylor_smoothing hg hb hσ hη hγ hmod k w y).trans_eq (by rw [div_eq_inv_mul])
    have a1 := (abs_le.1 (integrated_taylor (P i) hγ le_rfl (hP i) (hm 0)
      (abs_hermiteAvg_le hb 0) w (fun ν => hermiteAvg g σ ν w) (fun j => (σ ^ j)⁻¹) ht)).2
    have a2 := (abs_le.1 (integrated_taylor (Q i) hγ le_rfl (hQ i) (hm 0)
      (abs_hermiteAvg_le hb 0) w (fun ν => hermiteAvg g σ ν w) (fun j => (σ ^ j)⁻¹) ht)).1
    have a3 : ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
        lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α w =
        ∑ j ∈ Finset.range (k + 1), (σ ^ j)⁻¹ * ∑ ν ∈ multiIndices d j,
          (∫ y, monomial ν y ∂(P i)) / multiFactorial ν * hermiteAvg g σ ν w -
        ∑ j ∈ Finset.range (k + 1), (σ ^ j)⁻¹ * ∑ ν ∈ multiIndices d j,
          (∫ y, monomial ν y ∂(Q i)) / multiFactorial ν * hermiteAvg g σ ν w := by
      rw [← Finset.sum_sub_distrib]
      calc _ = ∑ ℓ ∈ Finset.range (k + 1), (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
            lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α w := by
            refine Finset.sum_subset (fun ℓ hℓ => ?_) fun ℓ hℓ hn => ?_
            · simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
            · have : ℓ = 0 := by simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
              subst this
              simp [multiIndices, lawDelta, monomial]
        _ = _ := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
            rw [lawDelta]; ring
    rw [a3, add_div, div_eq_inv_mul, div_eq_inv_mul, mixedMoment, mixedMoment]
    linarith
  rw [← integral_sub (hi (P i)) (hi (Q i))]
  calc _ ≤ ∫ z, (∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
          lawDelta P Q α i / multiFactorial α * hermiteAvg g σ α (rest i z) +
        (mixedMoment γ k (P i) + mixedMoment γ k (Q i)) / N) ∂ρ :=
        integral_mono ((hi (P i)).sub (hi (Q i))) (hpoly.add (integrable_const _))
          fun z => hpt _
    _ = _ := by
        rw [integral_add hpoly (integrable_const _),
          integral_finset_sum _ fun ℓ _ => (hinner ℓ).const_mul _]
        congr 1
        · refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [integral_const_mul, integral_finset_sum _ fun α _ => (hhi α).const_mul _]
          exact congrArg _ (Finset.sum_congr rfl fun α _ => integral_const_mul _ _)
        · simp

/-- The averaged discrepancies give `Δ(1/σ) / n`. -/
lemma averaged_le {g : V → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) (hσ : 0 < σ)
    (ρ : Measure (Fin n → V)) [IsProbabilityMeasure ρ] (i : Fin n) (D : (Fin d → ℕ) → ℝ) :
    ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
        D α / multiFactorial α * ∫ z, hermiteAvg g σ α (rest i z) ∂ρ ≤
      1 / 2 * √(∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ multiIndices d ℓ,
        D α ^ 2 * (1 / σ) ^ (2 * ℓ) / multiFactorial α) := by
  classical
  have hb : ∀ x, |g x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  let A := (Finset.Icc 1 k).biUnion (multiIndices d)
  let c : (Fin d → ℕ) → ℝ := fun α => (σ ^ ∑ j, α j)⁻¹ * (D α / multiFactorial α)
  have hdisj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (multiIndices d) :=
    fun a _ b _ hab => Finset.disjoint_left.2 fun α ha hb' =>
      hab ((mem_multiIndices.1 ha).symm.trans (mem_multiIndices.1 hb'))
  have hA : (0 : Fin d → ℕ) ∉ A := fun h => by
    obtain ⟨ℓ, hℓ, h⟩ := Finset.mem_biUnion.1 h
    have := mem_multiIndices.1 h
    simp only [Finset.mem_Icc] at hℓ
    simp at this
    omega
  have hhi : ∀ α, Integrable (fun z => hermiteAvg g σ α (rest i z)) ρ := fun α =>
    integrable_of_bdd ((measurable_hermiteAvg hg hb hσ α).comp (measurable_rest i))
      fun z => abs_hermiteAvg_le hb α _
  have e1 : ∑ ℓ ∈ Finset.Icc 1 k, (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ,
      D α / multiFactorial α * ∫ z, hermiteAvg g σ α (rest i z) ∂ρ =
      ∫ z, ∑ α ∈ A, c α * hermiteAvg g σ α (rest i z) ∂ρ := by
    rw [integral_finset_sum _ fun α _ => (hhi α).const_mul _, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_const_mul]
    simp only [c, mem_multiIndices.1 hα]; ring
  have e2 : ∑ α ∈ A, c α ^ 2 * multiFactorial α = ∑ ℓ ∈ Finset.Icc 1 k,
      ∑ α ∈ multiIndices d ℓ, D α ^ 2 * (1 / σ) ^ (2 * ℓ) / multiFactorial α := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun α hα => ?_
    have := multiFactorial_pos α
    simp only [c, mem_multiIndices.1 hα, one_div, inv_pow, pow_mul']
    field_simp
  rw [e1, ← e2]
  calc _ ≤ ∫ _z, 1 / 2 * √(∑ α ∈ A, c α ^ 2 * multiFactorial α) ∂ρ :=
        integral_mono (integrable_finset_sum _ fun α _ => (hhi α).const_mul _)
          (integrable_const _) fun z => sum_hermiteAvg_le_half hg h0 h1 A hA c _
    _ = _ := by simp

/-- The homogenization step for a fixed order `ℓ` and a pair `(i, j)`. -/
lemma pair_swap_le (P Q : Fin n → Measure V) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {g : V → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (P i))
    (hQ : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (Q i)) (hmk : m ≤ k)
    (hmP : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m → ∀ i j,
      ∫ y, monomial α y ∂(P i) = ∫ y, monomial α y ∂(P j))
    (hmQ : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m → ∀ i j,
      ∫ y, monomial α y ∂(Q i) = ∫ y, monomial α y ∂(Q j))
    (ℓ : ℕ) {K : ℕ} (hK : K ≤ m) (a : (Fin d → ℕ) → ℝ) (i j : Fin n) :
    (σ ^ ℓ)⁻¹ * ∑ α ∈ multiIndices d ℓ, a α / multiFactorial α *
      (∫ z, hermiteAvg g σ α (rest i z) ∂(Measure.pi fun i => mix θ (P i) (Q i)) -
        ∫ z, hermiteAvg g σ α (rest j z) ∂(Measure.pi fun i => mix θ (P i) (Q i))) ≤
      (2 / σ) ^ (ℓ + K) / η ^ γ * √(∑ α ∈ multiIndices d ℓ, a α ^ 2 / multiFactorial α) *
        ((θ * (mixedMoment γ K (P j) + mixedMoment γ K (P i)) +
          (1 - θ) * (mixedMoment γ K (Q j) + mixedMoment γ K (Q i))) / √(K.factorial : ℝ)) := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have hθ0 := hθ.1
  have hw := fun (M : Measure V) => mixedMoment_nonneg γ K M
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, mul_zero, Finset.sum_const_zero]
    have h1 := hw (P i)
    have h2 := hw (Q i)
    positivity
  have := fun i => isProbabilityMeasure_mix hθ (P i) (Q i)
  have hm := measurable_hermiteAvg (g := g) hg hb hσ
  have hKk : (K : ℝ) + γ ≤ k + γ := by
    have : (K : ℝ) ≤ k := by exact_mod_cast hK.trans hmk
    linarith
  have hhi : ∀ α (i : Fin n), Integrable (fun z => hermiteAvg g σ α (rest i z))
      (Measure.pi fun i => mix θ (P i) (Q i)) := fun α i =>
    integrable_of_bdd ((hm α).comp (measurable_rest i)) fun z => abs_hermiteAvg_le hb α _
  set S := √(∑ α ∈ multiIndices d ℓ, a α ^ 2 / multiFactorial α) with hS
  let F : V → ℝ := fun x => ∑ α ∈ multiIndices d ℓ, a α / multiFactorial α * hermiteAvg g σ α x
  have hF : Measurable F := Finset.measurable_sum _ fun α _ => (hm α).const_mul _
  have hFb : ∀ x, |F x| ≤ ∑ α ∈ multiIndices d ℓ, |a α / multiFactorial α| *
      √((∏ j, (α j).factorial : ℕ) : ℝ) := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_hermiteAvg_le hb α x) (abs_nonneg _)
  have hmom : ∀ q ∈ Finset.range (K + 1), ∀ b ∈ multiIndices d q,
      ∫ y, monomial b y ∂(mix θ (P i) (Q i)) = ∫ y, monomial b y ∂(mix θ (P j) (Q j)) := by
    intro q hq b hb'
    have hq' : q ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    have hqk : (q : ℝ) ≤ k + γ := by
      have : (q : ℝ) ≤ K := by exact_mod_cast hq'
      linarith
    rw [integral_mix hθ (integrable_monomial _ (hP i) hqk hb')
      (integrable_monomial _ (hQ i) hqk hb'), integral_mix hθ
      (integrable_monomial _ (hP j) hqk hb') (integrable_monomial _ (hQ j) hqk hb')]
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have : b = 0 := by simpa [multiIndices] using hb'
      subst this
      simp [monomial]
    · have hbm : ∑ l, b l ∈ Finset.Icc 1 m := by
        rw [mem_multiIndices.1 hb', Finset.mem_Icc]; omega
      rw [hmP b hbm i j, hmQ b hbm i j]
  have hswap := swap_bound (fun i => mix θ (P i) (Q i)) hγ hKk
    (fun i => integrable_mix θ (hP i) (hQ i)) hF hFb
    (fun w ν => ∑ α ∈ multiIndices d ℓ, a α / multiFactorial α * hermiteAvg g σ (α + ν) w)
    (fun q => (σ ^ q)⁻¹)
    (B := 2 ^ (ℓ + K) / (σ ^ K * η ^ γ) / √(K.factorial : ℝ) * S)
    (fun w y => (taylor_derivatives hg hb hσ hη hγ hmod ℓ K a w y).trans_eq (by ring)) hij hmom
  have hmixw : ∀ i, ∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(mix θ (P i) (Q i)) =
      θ * mixedMoment γ K (P i) + (1 - θ) * mixedMoment γ K (Q i) := fun i =>
    integral_mix hθ (integrable_mixed measurable_id (hP i) hγ.le hKk)
      (integrable_mixed measurable_id (hQ i) hγ.le hKk)
  rw [hmixw, hmixw] at hswap
  have hlin : ∀ i, ∫ z, F (rest i z) ∂(Measure.pi fun i => mix θ (P i) (Q i)) =
      ∑ α ∈ multiIndices d ℓ, a α / multiFactorial α *
        ∫ z, hermiteAvg g σ α (rest i z) ∂(Measure.pi fun i => mix θ (P i) (Q i)) := fun i => by
    rw [integral_finset_sum _ fun α _ => (hhi α i).const_mul _]
    exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _
  rw [hlin, hlin, ← Finset.sum_sub_distrib] at hswap
  simp_rw [← mul_sub] at hswap
  refine (mul_le_mul_of_nonneg_left hswap (by positivity : 0 ≤ (σ ^ ℓ)⁻¹)).trans_eq ?_
  rw [div_pow, pow_add σ]
  field_simp
  ring

/-- Bound on the derivative of the interpolation. -/
lemma deriv_interp_le (P Q : Fin n → Measure V) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hn : 0 < n)
    {g : V → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ)
    (hmod : ∀ x v, |g (x + v) - g x| ≤ (‖v‖ / η) ^ γ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (P i))
    (hQ : ∀ i, Integrable (fun x : V => norm2 x ^ ((k : ℝ) + γ)) (Q i)) (hmk : m ≤ k)
    (hmP : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m → ∀ i j,
      ∫ y, monomial α y ∂(P i) = ∫ y, monomial α y ∂(P j))
    (hmQ : ∀ α : Fin d → ℕ, ∑ j, α j ∈ Finset.Icc 1 m → ∀ i j,
      ∫ y, monomial α y ∂(Q i) = ∫ y, monomial α y ∂(Q j))
    (hκ : ∀ ℓ ∈ Finset.Icc (m + 1) k, κ ℓ ≤ m) :
    ∑ i, (∫ z, ∫ x, hermiteAvg g σ 0 (rest i z + x) ∂(P i)
          ∂(Measure.pi fun i => mix θ (P i) (Q i)) -
        ∫ z, ∫ x, hermiteAvg g σ 0 (rest i z + x) ∂(Q i)
          ∂(Measure.pi fun i => mix θ (P i) (Q i))) ≤
      ((∑ i, (mixedMoment γ k (P i) + mixedMoment γ k (Q i))) /
          (√(k.factorial : ℝ) * σ ^ k * η ^ γ) +
        n / 2 * √(∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ multiIndices d ℓ,
          ((∑ i, lawDelta P Q α i) / n) ^ 2 * (1 / σ) ^ (2 * ℓ) / multiFactorial α)) +
      θ * lawGamma P Q γ k m κ σ η P + (1 - θ) * lawGamma P Q γ k m κ σ η Q := by
  have hb : ∀ x, |g x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := fun i => isProbabilityMeasure_mix hθ (P i) (Q i)
  set ρ := Measure.pi fun i => mix θ (P i) (Q i) with hρ
  let M : (Fin d → ℕ) → Fin n → ℝ := fun α i => ∫ z, hermiteAvg g σ α (rest i z) ∂ρ
  let D : (Fin d → ℕ) → ℝ := fun α => (∑ i, lawDelta P Q α i) / n
  let s : ℕ → ℝ := fun ℓ => (σ ^ ℓ)⁻¹
  let Z : ℕ → ℝ := fun ℓ => ∑ i, s ℓ * ∑ α ∈ multiIndices d ℓ,
    (lawDelta P Q α i - D α) / multiFactorial α * M α i
  set SΔ := √(∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ multiIndices d ℓ,
    D α ^ 2 * (1 / σ) ^ (2 * ℓ) / multiFactorial α) with hSΔ
  -- split each discrepancy into its average and a centred part
  have hsplit : ∀ i, ∑ ℓ ∈ Finset.Icc 1 k, s ℓ * ∑ α ∈ multiIndices d ℓ,
      lawDelta P Q α i / multiFactorial α * M α i =
      ∑ ℓ ∈ Finset.Icc 1 k, s ℓ * ∑ α ∈ multiIndices d ℓ, D α / multiFactorial α * M α i +
      ∑ ℓ ∈ Finset.Icc 1 k, s ℓ * ∑ α ∈ multiIndices d ℓ,
        (lawDelta P Q α i - D α) / multiFactorial α * M α i := fun i => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun α _ => by ring)
  have hZlow : ∀ ℓ ∈ Finset.Icc 1 k, ℓ ∉ Finset.Icc (m + 1) k → Z ℓ = 0 := by
    intro ℓ hℓ hℓ'
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_zero fun α hα => ?_, mul_zero]
    have hαm : ∑ j, α j ∈ Finset.Icc 1 m := by
      rw [mem_multiIndices.1 hα]
      simp only [Finset.mem_Icc] at *; omega
    have hc : ∀ j, lawDelta P Q α j = lawDelta P Q α i := fun j => by
      rw [lawDelta, lawDelta, hmP α hαm j i, hmQ α hαm j i]
    have : D α = lawDelta P Q α i := by
      simp only [D, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]; simp
  let L : ℕ → Fin n → ℝ := fun ℓ i => (2 / σ) ^ (ℓ + κ ℓ) / η ^ γ *
    √(∑ α ∈ multiIndices d ℓ, lawDelta P Q α i ^ 2 / multiFactorial α)
  have hZhigh : ∀ ℓ ∈ Finset.Icc (m + 1) k, Z ℓ ≤ (∑ i, ∑ j, L ℓ i *
      ((θ * (mixedMoment γ (κ ℓ) (P j) + mixedMoment γ (κ ℓ) (P i)) +
        (1 - θ) * (mixedMoment γ (κ ℓ) (Q j) + mixedMoment γ (κ ℓ) (Q i))) /
          √((κ ℓ).factorial : ℝ))) / n := by
    intro ℓ hℓ
    have hZ : Z ℓ = (∑ i, ∑ j, s ℓ * ∑ α ∈ multiIndices d ℓ,
        lawDelta P Q α i / multiFactorial α * (M α i - M α j)) / n := by
      have e1 : Z ℓ = s ℓ * ∑ α ∈ multiIndices d ℓ, (multiFactorial α : ℝ)⁻¹ *
          ∑ i, (lawDelta P Q α i - (∑ j, lawDelta P Q α j) / n) * M α i := by
        simp only [Z, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [D]; ring
      have e2 : ∑ i, ∑ j, s ℓ * ∑ α ∈ multiIndices d ℓ,
          lawDelta P Q α i / multiFactorial α * (M α i - M α j) =
          s ℓ * ∑ α ∈ multiIndices d ℓ, (multiFactorial α : ℝ)⁻¹ *
            ∑ i, ∑ j, lawDelta P Q α i * (M α i - M α j) := by
        simp only [← Finset.mul_sum]
        congr 1
        calc _ = ∑ i, ∑ α ∈ multiIndices d ℓ, ∑ j,
              lawDelta P Q α i / multiFactorial α * (M α i - M α j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ α ∈ multiIndices d ℓ, ∑ i, ∑ j,
              lawDelta P Q α i / multiFactorial α * (M α i - M α j) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2]
      simp_rw [sum_centered hn]
      rw [mul_div_assoc, Finset.sum_div]
      exact congrArg _ (Finset.sum_congr rfl fun α _ => by ring)
    rw [hZ]
    refine div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) hn'.le
    exact pair_swap_le P Q hg hb hσ hη hγ hmod hθ hP hQ hmk hmP hmQ ℓ (hκ ℓ hℓ)
      (fun α => lawDelta P Q α i) i j
  have hΓ : ∑ ℓ ∈ Finset.Icc (m + 1) k, (∑ i, ∑ j, L ℓ i *
      ((θ * (mixedMoment γ (κ ℓ) (P j) + mixedMoment γ (κ ℓ) (P i)) +
        (1 - θ) * (mixedMoment γ (κ ℓ) (Q j) + mixedMoment γ (κ ℓ) (Q i))) /
          √((κ ℓ).factorial : ℝ))) / n =
      θ * lawGamma P Q γ k m κ σ η P + (1 - θ) * lawGamma P Q γ k m κ σ η Q := by
    rw [lawGamma, lawGamma, Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [L]; ring
  calc _ ≤ ∑ i, (∑ ℓ ∈ Finset.Icc 1 k, s ℓ * ∑ α ∈ multiIndices d ℓ,
          lawDelta P Q α i / multiFactorial α * M α i +
        (mixedMoment γ k (P i) + mixedMoment γ k (Q i)) / (√(k.factorial : ℝ) * σ ^ k * η ^ γ)) :=
        Finset.sum_le_sum fun i _ => single_swap_le P Q hg hb hσ hη hγ hmod hP hQ ρ i
    _ = ∑ i, ∑ ℓ ∈ Finset.Icc 1 k, s ℓ * ∑ α ∈ multiIndices d ℓ,
          D α / multiFactorial α * M α i + ∑ ℓ ∈ Finset.Icc 1 k, Z ℓ +
        (∑ i, (mixedMoment γ k (P i) + mixedMoment γ k (Q i))) /
          (√(k.factorial : ℝ) * σ ^ k * η ^ γ) := by
        rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hsplit i,
          Finset.sum_add_distrib, Finset.sum_div]
        congr 2
        exact Finset.sum_comm
    _ ≤ ∑ _i : Fin n, 1 / 2 * SΔ +
        (θ * lawGamma P Q γ k m κ σ η P + (1 - θ) * lawGamma P Q γ k m κ σ η Q) +
        (∑ i, (mixedMoment γ k (P i) + mixedMoment γ k (Q i))) /
          (√(k.factorial : ℝ) * σ ^ k * η ^ γ) := by
        gcongr with i _
        · exact averaged_le hg h0 h1 hσ ρ i D
        · rw [← hΓ, ← Finset.sum_subset (s₁ := Finset.Icc (m + 1) k)
            (Finset.Icc_subset_Icc_left (by omega)) hZlow]
          exact Finset.sum_le_sum hZhigh
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end

/-- Higher-order Lindeberg interpolation (`lem:lindeberg`). -/
theorem lindeberg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}
    {k : ℕ} {γ : ℝ} {m : ℕ} {κ : ℕ → ℕ} (h : DataAssumption μ X Y k γ m κ)
    {A : Set (PiLp p (fun _ : Fin d => ℝ))} (hA : MeasurableSet A)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    ∫ ω, (gaussianSmoothing A η σ (partialSum X ω) -
        gaussianSmoothing A η σ (partialSum Y ω)) ∂μ ≤
      n * betaBar μ X Y k γ / (σ ^ k * η ^ γ) +
        Delta μ X Y k (1 / σ) + Gamma μ X Y k γ m κ η (1 / σ) := by
  have hγ := h.gamma_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hg := measurable_cutoff A (η := η)
  have h0 := cutoff_nonneg A (η := η)
  have h1 := cutoff_le_one A (η := η)
  have hb : ∀ x, |smoothingCutoff A η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have hmod := cutoff_modulus A hη hγ h.gamma_le_one
  let f := hermiteAvg (smoothingCutoff A η) σ 0
  have hf : Measurable f := measurable_hermiteAvg hg hb hσ 0
  have hfb := abs_hermiteAvg_le (σ := σ) hb 0
  let P : Fin n → Measure (PiLp p (fun _ : Fin d => ℝ)) := fun i => μ.map (X i)
  let Q : Fin n → Measure (PiLp p (fun _ : Fin d => ℝ)) := fun i => μ.map (Y i)
  have hPp : ∀ i, IsProbabilityMeasure (P i) := fun i =>
    Measure.isProbabilityMeasure_map (h.measurable_X i).aemeasurable
  have hQp : ∀ i, IsProbabilityMeasure (Q i) := fun i =>
    Measure.isProbabilityMeasure_map (h.measurable_Y i).aemeasurable
  have hrm : Measurable fun x : PiLp p (fun _ : Fin d => ℝ) => norm2 x ^ ((k : ℝ) + γ) :=
    continuous_norm2.measurable.pow_const _
  have hPi : ∀ i, Integrable (fun x => norm2 x ^ ((k : ℝ) + γ)) (P i) := fun i =>
    (integrable_map_measure hrm.aestronglyMeasurable (h.measurable_X i).aemeasurable).2
      (h.integrable_X i)
  have hQi : ∀ i, Integrable (fun x => norm2 x ^ ((k : ℝ) + γ)) (Q i) := fun i =>
    (integrable_map_measure hrm.aestronglyMeasurable (h.measurable_Y i).aemeasurable).2
      (h.integrable_Y i)
  have hmonm : ∀ α : Fin d → ℕ, Measurable (monomial (p := p) α) := fun α =>
    (continuous_finset_prod _ fun l _ => (PiLp.continuous_apply p _ l).pow _).measurable
  have hmonX : ∀ α i, ∫ y, monomial α y ∂(P i) = ∫ ω, monomial α (X i ω) ∂μ := fun α i =>
    integral_map (h.measurable_X i).aemeasurable (hmonm α).aestronglyMeasurable
  have hmonY : ∀ α i, ∫ y, monomial α y ∂(Q i) = ∫ ω, monomial α (Y i ω) ∂μ := fun α i =>
    integral_map (h.measurable_Y i).aemeasurable (hmonm α).aestronglyMeasurable
  have hδ : ∀ α i, lawDelta P Q α i = delta μ X Y α i := fun α i => by
    rw [lawDelta, delta, hmonX, hmonY]
  -- the endpoints of the interpolation
  have hsum : Measurable fun z : Fin n → PiLp p (fun _ : Fin d => ℝ) => f (∑ i, z i) :=
    hf.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  have hend : ∀ (W : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)), (∀ i, Measurable (W i)) →
      iIndepFun W μ → ∫ ω, f (partialSum W ω) ∂μ =
        ∫ z, f (∑ i, z i) ∂(Measure.pi fun i => μ.map (W i)) := fun W hW hind => by
    rw [← (iIndepFun_iff_map_fun_eq_pi_map fun i => (hW i).aemeasurable).1 hind,
      integral_map (measurable_pi_lambda _ hW).aemeasurable hsum.aestronglyMeasurable]
    rfl
  have hX1 : ∫ ω, f (partialSum X ω) ∂μ = interp P Q f fun _ => 1 := by
    rw [hend X h.measurable_X h.indep_X, interp]; simp only [mix_one, P]
  have hY0 : ∫ ω, f (partialSum Y ω) ∂μ = interp P Q f fun _ => 0 := by
    rw [hend Y h.measurable_Y h.indep_Y, interp]; simp only [mix_zero, Q]
  have hfi : ∀ W : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ), (∀ i, Measurable (W i)) →
      Integrable (fun ω => f (partialSum W ω)) μ := fun W hW =>
    integrable_of_bdd (hf.comp (measurable_partialSum hW)) fun ω => hfb _
  have hmain := sub_le_of_deriv_le
    (fun θ hθ => hasDerivWithinAt_interp P Q hf hfb hθ)
    (fun θ hθ => deriv_interp_le P Q h.n_pos hg h0 h1 hσ hη hγ hmod hθ hPi hQi h.m_le
      (fun α hα i j => by
        obtain ⟨c, hc⟩ := h.moment_X α hα
        rw [hmonX, hmonX, hc, hc])
      (fun α hα i j => by
        obtain ⟨c, hc⟩ := h.moment_Y α hα
        rw [hmonY, hmonY, hc, hc]) h.kappa_le)
  simp_rw [gaussianSmoothing_eq_hermiteAvg]
  rw [integral_sub (hfi X h.measurable_X) (hfi Y h.measurable_Y), hX1, hY0]
  refine hmain.trans_eq ?_
  -- identify the constants
  have hβ : ∀ a i, a ≤ k → beta μ X Y a γ i =
      (mixedMoment γ a (P i) + mixedMoment γ a (Q i)) / √(a.factorial : ℝ) := fun a i ha => by
    have hak : (a : ℝ) + γ ≤ k + γ := by
      have : (a : ℝ) ≤ k := by exact_mod_cast ha
      linarith
    have hwm : Measurable fun y : PiLp p (fun _ : Fin d => ℝ) => norm2 y ^ a * ‖y‖ ^ γ :=
      (continuous_norm2.measurable.pow_const a).mul (measurable_norm.pow_const γ)
    rw [beta, integral_add (integrable_mixed (h.measurable_X i) (h.integrable_X i) hγ.le hak)
      (integrable_mixed (h.measurable_Y i) (h.integrable_Y i) hγ.le hak), mixedMoment, mixedMoment,
      integral_map (h.measurable_X i).aemeasurable hwm.aestronglyMeasurable,
      integral_map (h.measurable_Y i).aemeasurable hwm.aestronglyMeasurable]
    ring
  have hB : (∑ i, (mixedMoment γ k (P i) + mixedMoment γ k (Q i))) /
      (√(k.factorial : ℝ) * σ ^ k * η ^ γ) = n * betaBar μ X Y k γ / (σ ^ k * η ^ γ) := by
    rw [betaBar, Finset.sum_congr rfl fun i _ => hβ k i le_rfl, ← Finset.sum_div]
    field_simp
  have hΔ : (n : ℝ) / 2 * √(∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ multiIndices d ℓ,
      ((∑ i, lawDelta P Q α i) / n) ^ 2 * (1 / σ) ^ (2 * ℓ) / multiFactorial α) =
      Delta μ X Y k (1 / σ) := by
    simp only [hδ, Delta, deltaBar]
  have hΓ : (lawGamma P Q γ k m κ σ η P + lawGamma P Q γ k m κ σ η Q) / 2 =
      Gamma μ X Y k γ m κ η (1 / σ) := by
    rw [lawGamma, lawGamma, Gamma, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hκk := (h.kappa_le ℓ hℓ).trans h.m_le
    rw [betaBar, Finset.sum_congr rfl fun j _ => hβ (κ ℓ) j hκk, hβ (κ ℓ) i hκk]
    simp only [hδ, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    field_simp
    ring
  rw [hB, hΔ, hΓ]

end HigherOrderYurinskii
