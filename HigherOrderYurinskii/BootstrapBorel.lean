import HigherOrderYurinskii.BorelApproximation
import HigherOrderYurinskii.Feature

/-! Borel set approximation for centred summands with finite fourth moments, with the error
bounded linearly in the fourth moments. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

lemma prod_pow_le {u v w γ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {κ ℓ : ℕ} (h : κ + ℓ ≤ 3) :
    u ^ κ * v ^ γ * w ^ ℓ ≤ 1 + u ^ 4 + v ^ 4 + w ^ 4 := by
  set M := max 1 (max u (max v w)) with hM
  have h1 : 1 ≤ M := le_max_left _ _
  have hu' : u ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hv' : v ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hw' : w ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM0 : 0 ≤ M := by linarith
  have h2 : v ^ γ ≤ M := (Real.rpow_le_rpow hv hv' hγ0).trans
    ((Real.rpow_le_rpow_of_exponent_le h1 hγ1).trans_eq (Real.rpow_one M))
  have h3 : u ^ κ * v ^ γ * w ^ ℓ ≤ M ^ κ * M * M ^ ℓ := by
    have := Real.rpow_nonneg hv γ
    gcongr
  have h4 : M ^ κ * M * M ^ ℓ ≤ M ^ 4 := by
    have : M ^ κ * M * M ^ ℓ = M ^ (κ + ℓ + 1) := by ring
    rw [this]
    exact pow_le_pow_right₀ h1 (by omega)
  have h5 : M ^ 4 ≤ 1 + u ^ 4 + v ^ 4 + w ^ 4 := by
    have a1 : 0 ≤ u ^ 4 := by positivity
    have a2 : 0 ≤ v ^ 4 := by positivity
    have a3 : 0 ≤ w ^ 4 := by positivity
    rcases max_choice 1 (max u (max v w)) with h | h
    · rw [hM, h]; norm_num; linarith
    rcases max_choice u (max v w) with h' | h'
    · rw [hM, h, h']; linarith
    rcases max_choice v w with h'' | h'' <;> rw [hM, h, h', h''] <;> linarith
  exact h3.trans (h4.trans h5)

lemma sqrt_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    √(∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i :=
  Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg hf, Finset.sum_sq_le_sq_sum_of_nonneg hf⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma integral_const_add_fun {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ∫ ω, (c + f ω) ∂μ = c + ∫ ω, f ω ∂μ := by
  rw [integral_add (integrable_const c) hf]; simp

section moments
variable {U W : Ω → PiLp p (fun _ : Fin d => ℝ)}

omit [Fact (1 ≤ p)] in
lemma integrable_pow_of_four (hU : Measurable U) (h4 : Integrable (fun ω => norm2 (U ω) ^ 4) μ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 4) : Integrable (fun ω => norm2 (U ω) ^ r) μ := by
  refine ((integrable_const (1 : ℝ)).add h4).mono'
    ((continuous_norm2.measurable.comp hU).pow_const r).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have h := norm2_nonneg (U ω)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h _), Pi.add_apply]
  have h' : 0 ≤ norm2 (U ω) ^ 4 := by positivity
  rcases le_total (norm2 (U ω)) 1 with h1 | h1
  · have := Real.rpow_le_one h h1 hr0; linarith
  · have h2 := Real.rpow_le_rpow_of_exponent_le h1 hr
    have h3 : norm2 (U ω) ^ (4 : ℝ) = norm2 (U ω) ^ 4 := by exact_mod_cast Real.rpow_natCast _ 4
    rw [h3] at h2; linarith

omit [Fact (1 ≤ p)] in
lemma integrable_npow_of_four (hU : Measurable U)
    (h4 : Integrable (fun ω => norm2 (U ω) ^ 4) μ) {ℓ : ℕ} (hℓ : ℓ ≤ 4) :
    Integrable (fun ω => norm2 (U ω) ^ ℓ) μ := by
  simpa only [Real.rpow_natCast] using
    integrable_pow_of_four hU h4 (r := ℓ) (by positivity) (by exact_mod_cast hℓ)

omit [IsProbabilityMeasure μ] in
lemma integrable_norm_four (hU : Measurable U) (h4 : Integrable (fun ω => norm2 (U ω) ^ 4) μ) :
    Integrable (fun ω => ‖U ω‖ ^ 4) μ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_norm2 (d := d) (p := p)
  refine (h4.const_mul (C ^ 4)).mono' (hU.norm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 4

lemma integrable_mixed_of_four (hU : Measurable U)
    (h4 : Integrable (fun ω => norm2 (U ω) ^ 4) μ) {κ : ℕ} (hκ : κ ≤ 3) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : Integrable (fun ω => norm2 (U ω) ^ κ * ‖U ω‖ ^ γ) μ := by
  have hκ' : (κ : ℝ) ≤ 3 := by exact_mod_cast hκ
  exact integrable_mixed hU (integrable_pow_of_four hU h4 (r := 4) (by norm_num) le_rfl) hγ0
    (by linarith)

/-- Products of low-order moments are bounded linearly by fourth moments. -/
lemma mixed_prod_le (hU : Measurable U) (hW : Measurable W)
    (hU4 : Integrable (fun ω => norm2 (U ω) ^ 4) μ) (hW4 : Integrable (fun ω => norm2 (W ω) ^ 4) μ)
    {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {κ ℓ : ℕ}
    (h : κ + ℓ ≤ 3) :
    (∫ ω, norm2 (U ω) ^ κ * ‖U ω‖ ^ γ ∂μ) * ∫ ω, norm2 (W ω) ^ ℓ ∂μ ≤
      a ^ (κ + ℓ) * b ^ γ * (1 + (∫ ω, norm2 (U ω) ^ 4 ∂μ) / a ^ 4 +
        (∫ ω, ‖U ω‖ ^ 4 ∂μ) / b ^ 4 + (∫ ω, norm2 (W ω) ^ 4 ∂μ) / a ^ 4) := by
  set C := a ^ (κ + ℓ) * b ^ γ with hC
  have hC0 : 0 < C := by have := Real.rpow_pos_of_pos hb γ; positivity
  have hUn := integrable_norm_four hU hU4
  have hpt : ∀ ω ω', norm2 (U ω) ^ κ * ‖U ω‖ ^ γ * norm2 (W ω') ^ ℓ ≤
      C * (1 + norm2 (U ω) ^ 4 / a ^ 4 + ‖U ω‖ ^ 4 / b ^ 4 + norm2 (W ω') ^ 4 / a ^ 4) :=
    fun ω ω' => by
      have h1 := norm2_nonneg (U ω)
      have h2 := norm2_nonneg (W ω')
      have h3 := prod_pow_le (div_nonneg h1 ha.le) (div_nonneg (norm_nonneg (U ω)) hb.le)
        (div_nonneg h2 ha.le) hγ0 hγ1 h
      rw [Real.div_rpow (norm_nonneg _) hb.le, div_pow, div_pow, div_pow, div_pow, div_pow] at h3
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hC0.le)
      have := Real.rpow_pos_of_pos hb γ
      rw [hC, pow_add]; field_simp
  have iF : Integrable (fun ω => norm2 (U ω) ^ 4 / a ^ 4 + ‖U ω‖ ^ 4 / b ^ 4) μ :=
    (hU4.div_const _).add (hUn.div_const _)
  have iW : Integrable (fun ω => norm2 (W ω) ^ 4 / a ^ 4) μ := hW4.div_const _
  have eF : ∫ ω, (norm2 (U ω) ^ 4 / a ^ 4 + ‖U ω‖ ^ 4 / b ^ 4) ∂μ =
      (∫ ω, norm2 (U ω) ^ 4 ∂μ) / a ^ 4 + (∫ ω, ‖U ω‖ ^ 4 ∂μ) / b ^ 4 := by
    rw [integral_add (hU4.div_const _) (hUn.div_const _), integral_div, integral_div]
  have hin : ∀ ω', (∫ ω, norm2 (U ω) ^ κ * ‖U ω‖ ^ γ ∂μ) * norm2 (W ω') ^ ℓ ≤
      C * ((1 + (∫ ω, norm2 (U ω) ^ 4 ∂μ) / a ^ 4 + (∫ ω, ‖U ω‖ ^ 4 ∂μ) / b ^ 4) +
        norm2 (W ω') ^ 4 / a ^ 4) := fun ω' => by
    rw [← integral_mul_const]
    have h5 := integral_mono ((integrable_mixed_of_four hU hU4 (by omega) hγ0 hγ1).mul_const
      (norm2 (W ω') ^ ℓ)) (((integrable_const (1 + norm2 (W ω') ^ 4 / a ^ 4)).add iF).const_mul C)
      fun ω => (hpt ω ω').trans_eq (by simp only [Pi.add_apply]; ring)
    refine h5.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_add_fun iF, eF]; ring
  rw [← integral_const_mul]
  have h6 := integral_mono ((integrable_npow_of_four hW hW4 (by omega : ℓ ≤ 4)).const_mul
    (∫ ω, norm2 (U ω) ^ κ * ‖U ω‖ ^ γ ∂μ)) (((integrable_const _).add iW).const_mul C) hin
  refine h6.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_const_add_fun iW, integral_div]

end moments

omit [Fact (1 ≤ p)] in
lemma monomial_smul (c : ℝ) (α : Fin d → ℕ) (x : PiLp p (fun _ : Fin d => ℝ)) :
    monomial α (c • x) = c ^ (∑ j, α j) * monomial α x := by
  simp only [monomial, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

omit [Fact (1 ≤ p)] in
lemma norm2_smul (c : ℝ) (x : PiLp p (fun _ : Fin d => ℝ)) : norm2 (c • x) = |c| * norm2 x := by
  rw [norm2, WithLp.ofLp_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; rfl

omit [Fact (1 ≤ p)] in
lemma monomial_of_sum_eq_one {α : Fin d → ℕ} (h : ∑ j, α j = 1) :
    ∃ j, ∀ x : PiLp p (fun _ : Fin d => ℝ), monomial α x = x j := by
  classical
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, α j ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h; omega
  have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
  have h2 : ∑ l ∈ Finset.univ.erase j, α l = 0 := by omega
  have h3 := Finset.sum_eq_zero_iff.1 h2
  refine ⟨j, fun x => ?_⟩
  rw [monomial, Finset.prod_eq_single j]
  · have : α j = 1 := by omega
    rw [this, pow_one]
  · intro l hl hlj
    rw [h3 l (Finset.mem_erase.2 ⟨hlj, hl⟩), pow_zero]
  · simp

variable {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}

/-- The normalized fourth moments of the `i`th pair of summands. -/
noncomputable def fourth (μ : Measure Ω) (X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (a b : ℝ) (i : Fin n) : ℝ :=
  1 + (∫ ω, norm2 (X i ω) ^ 4 ∂μ + ∫ ω, norm2 (Y i ω) ^ 4 ∂μ) / a ^ 4 +
    (∫ ω, ‖X i ω‖ ^ 4 ∂μ + ∫ ω, ‖Y i ω‖ ^ 4 ∂μ) / b ^ 4

section bounds
variable (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
  (hX4 : ∀ i, Integrable (fun ω => norm2 (X i ω) ^ 4) μ)
  (hY4 : ∀ i, Integrable (fun ω => norm2 (Y i ω) ^ 4) μ)
include hX hY hX4 hY4

/-- The discrepancy of the scaled monomials is the norm of the difference of `feat`. -/
lemma sqrt_delta_eq {ℓ : ℕ} (hℓ : ℓ ≤ 4) (i : Fin n) :
    √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α) =
      ‖∫ ω, feat ℓ (X i ω) ∂μ - ∫ ω, feat ℓ (Y i ω) ∂μ‖ := by
  have iX := integrable_feat (hX i) (integrable_npow_of_four (hX i) (hX4 i) hℓ)
  have iY := integrable_feat (hY i) (integrable_npow_of_four (hY i) (hY4 i) hℓ)
  rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort (multiIndices d ℓ)]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [PiLp.sub_apply, integral_feat_apply iX, integral_feat_apply iY, ← sub_div,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (multiFactorial_pos _).le, delta]

lemma sqrt_delta_le {ℓ : ℕ} (hℓ : ℓ ≤ 4) (i : Fin n) :
    √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α) ≤
      ∫ ω, norm2 (X i ω) ^ ℓ ∂μ + ∫ ω, norm2 (Y i ω) ^ ℓ ∂μ := by
  rw [sqrt_delta_eq hX hY hX4 hY4 hℓ]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_integral_le_of_norm_le (integrable_npow_of_four (hX i) (hX4 i) hℓ)
      (ae_of_all _ fun ω => norm_feat_le ℓ _)
  · exact norm_integral_le_of_norm_le (integrable_npow_of_four (hY i) (hY4 i) hℓ)
      (ae_of_all _ fun ω => norm_feat_le ℓ _)

lemma beta_le {κ : ℕ} (hκ : κ ≤ 3) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Fin n) :
    beta μ X Y κ γ i ≤ ∫ ω, norm2 (X i ω) ^ κ * ‖X i ω‖ ^ γ ∂μ +
      ∫ ω, norm2 (Y i ω) ^ κ * ‖Y i ω‖ ^ γ ∂μ := by
  rw [beta, integral_add (integrable_mixed_of_four (hX i) (hX4 i) hκ hγ0 hγ1)
    (integrable_mixed_of_four (hY i) (hY4 i) hκ hγ0 hγ1)]
  refine mul_le_of_le_one_left (add_nonneg (integral_nonneg fun _ => beta_integrand_nonneg ..)
    (integral_nonneg fun _ => beta_integrand_nonneg ..)) ?_
  have : 1 ≤ √(κ.factorial : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast κ.factorial_pos)
  rw [div_le_one (by linarith)]; exact this

lemma beta_le_fourth {k : ℕ} (hk : k ≤ 3) {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (i : Fin n) :
    beta μ X Y k γ i ≤ a ^ k * b ^ γ * (2 * fourth μ X Y a b i) := by
  have h1 := mixed_prod_le (hX i) (hX i) (hX4 i) (hX4 i) ha hb hγ0 hγ1 (κ := k) (ℓ := 0) hk
  have h2 := mixed_prod_le (hY i) (hY i) (hY4 i) (hY4 i) ha hb hγ0 hγ1 (κ := k) (ℓ := 0) hk
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, add_zero] at h1 h2
  refine (beta_le hX hY hX4 hY4 hk hγ0 hγ1 i).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by have := Real.rpow_nonneg hb.le γ; positivity)
  have e1 : 0 ≤ (∫ ω, ‖X i ω‖ ^ 4 ∂μ) / b ^ 4 :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  have e2 : 0 ≤ (∫ ω, ‖Y i ω‖ ^ 4 ∂μ) / b ^ 4 :=
    div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
  rw [fourth, add_div, add_div]
  linarith

lemma beta_mul_le {κ ℓ : ℕ} (h : κ + ℓ ≤ 3) {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (i j : Fin n) :
    beta μ X Y κ γ j * √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α) ≤
      a ^ (κ + ℓ) * b ^ γ * (4 * (fourth μ X Y a b i + fourth μ X Y a b j)) := by
  have hn : ∀ Z : Ω → PiLp p (fun _ : Fin d => ℝ), 0 ≤ ∫ ω, norm2 (Z ω) ^ ℓ ∂μ := fun Z =>
    integral_nonneg fun ω => pow_nonneg (norm2_nonneg _) _
  refine (mul_le_mul (beta_le hX hY hX4 hY4 (by omega) hγ0 hγ1 j)
    (sqrt_delta_le hX hY hX4 hY4 (by omega) i) (Real.sqrt_nonneg _)
    (add_nonneg (integral_nonneg fun _ => beta_integrand_nonneg ..)
      (integral_nonneg fun _ => beta_integrand_nonneg ..))).trans ?_
  have h1 := mixed_prod_le (hX j) (hX i) (hX4 j) (hX4 i) ha hb hγ0 hγ1 h
  have h2 := mixed_prod_le (hX j) (hY i) (hX4 j) (hY4 i) ha hb hγ0 hγ1 h
  have h3 := mixed_prod_le (hY j) (hX i) (hY4 j) (hX4 i) ha hb hγ0 hγ1 h
  have h4 := mixed_prod_le (hY j) (hY i) (hY4 j) (hY4 i) ha hb hγ0 hγ1 h
  have p4 : ∀ Z : Ω → PiLp p (fun _ : Fin d => ℝ), 0 ≤ (∫ ω, norm2 (Z ω) ^ 4 ∂μ) / a ^ 4 :=
    fun Z => div_nonneg (integral_nonneg fun ω => pow_nonneg (norm2_nonneg _) _) (by positivity)
  have q4 : ∀ Z : Ω → PiLp p (fun _ : Fin d => ℝ), 0 ≤ (∫ ω, ‖Z ω‖ ^ 4 ∂μ) / b ^ 4 :=
    fun Z => div_nonneg (integral_nonneg fun ω => by positivity) (by positivity)
  rw [add_mul, mul_add, mul_add]
  refine (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans ?_
  rw [← mul_add, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by have := Real.rpow_nonneg hb.le γ; positivity)
  simp only [fourth, add_div]
  linarith [p4 (X i), p4 (Y i), p4 (X j), p4 (Y j), q4 (X i), q4 (Y i), q4 (X j), q4 (Y j)]

end bounds

/-- Borel set approximation with explicit fourth moment dependence. -/
theorem borel_fourth (hn : 0 < n) (hd : 0 < d) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hXi : iIndepFun X μ) (hYi : iIndepFun Y μ)
    (hX4 : ∀ i, Integrable (fun ω => norm2 (X i ω) ^ 4) μ)
    (hY4 : ∀ i, Integrable (fun ω => norm2 (Y i ω) ^ 4) μ)
    (hX0 : ∀ i j, ∫ ω, X i ω j ∂μ = 0) (hY0 : ∀ i j, ∫ ω, Y i ω j ∂μ = 0)
    {k : ℕ} (hk : k = 2 ∨ k = 3) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {A : Set (PiLp p (fun _ : Fin d => ℝ))} (hA : MeasurableSet A) :
    μ.real {ω | partialSum X ω ∈ A} -
        μ.real {ω | partialSum Y ω ∈ Metric.thickening (3 * η) A} ≤
      2 * Real.exp (-t ^ 2 / 2) +
        130 * ((phi p d t / η) ^ k * a ^ k * b ^ γ / η ^ γ) * ∑ i, fourth μ X Y a b i +
        1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k, ‖∑ i, (∫ ω, feat ℓ ((phi p d t / η) • X i ω) ∂μ -
          ∫ ω, feat ℓ ((phi p d t / η) • Y i ω) ∂μ)‖ := by
  have hk3 : k ≤ 3 := by omega
  have hk2 : 2 ≤ k := by omega
  have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := phi_pos (p := p) hd ht.le
  have hkγ : (k : ℝ) + γ ≤ 4 := by linarith
  have hD : DataAssumption μ X Y k γ 1 (fun ℓ => k - ℓ) :=
    { n_pos := hn, d_pos := hd, measurable_X := hX, measurable_Y := hY, indep_X := hXi
      indep_Y := hYi, gamma_pos := hγ0, gamma_le_one := hγ1
      integrable_X := fun i => integrable_pow_of_four (hX i) (hX4 i) (by positivity) hkγ
      integrable_Y := fun i => integrable_pow_of_four (hY i) (hY4 i) (by positivity) hkγ
      m_le := by omega
      moment_X := fun α hα => by
        obtain ⟨j, hj⟩ := monomial_of_sum_eq_one (p := p)
          (le_antisymm (Finset.mem_Icc.1 hα).2 (Finset.mem_Icc.1 hα).1)
        exact ⟨0, fun i => by simp_rw [hj]; exact hX0 i j⟩
      moment_Y := fun α hα => by
        obtain ⟨j, hj⟩ := monomial_of_sum_eq_one (p := p)
          (le_antisymm (Finset.mem_Icc.1 hα).2 (Finset.mem_Icc.1 hα).1)
        exact ⟨0, fun i => by simp_rw [hj]; exact hY0 i j⟩
      kappa_le := fun ℓ hℓ => by rw [Finset.mem_Icc] at hℓ; omega }
  have main := borel_approximation hD ht hη hA
  set s := phi p d t / η with hs
  have hs0 : 0 < s := div_pos hφ hη
  have hηγ := Real.rpow_pos_of_pos hη γ
  have hbγ := Real.rpow_pos_of_pos hb γ
  set H := fourth μ X Y a b
  set C := a ^ k * b ^ γ with hC
  have hC0 : 0 < C := by positivity
  -- the Taylor remainder
  have h1 : n * betaBar μ X Y k γ * phi p d t ^ k / η ^ ((k : ℝ) + γ) ≤
      2 * (s ^ k * C / η ^ γ) * ∑ i, H i := by
    have e1 : n * betaBar μ X Y k γ * phi p d t ^ k / η ^ ((k : ℝ) + γ) =
        s ^ k / η ^ γ * ∑ i, beta μ X Y k γ i := by
      rw [betaBar, Real.rpow_add hη, Real.rpow_natCast, hs, div_pow]; field_simp
    have e2 : ∑ i, beta μ X Y k γ i ≤ C * (2 * ∑ i, H i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => beta_le_fourth hX hY hX4 hY4 hk3 ha hb hγ0.le hγ1 i
    rw [e1]
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq (by ring)
  -- the homogenization term
  have h2 : Gamma μ X Y k γ 1 (fun ℓ => k - ℓ) η s ≤ 128 * (s ^ k * C / η ^ γ) * ∑ i, H i := by
    have hH0 : ∀ i, 0 ≤ H i := fun i => by
      have a1 : 0 ≤ ∫ ω, norm2 (X i ω) ^ 4 ∂μ :=
        integral_nonneg fun ω => pow_nonneg (norm2_nonneg _) _
      have a2 : 0 ≤ ∫ ω, norm2 (Y i ω) ^ 4 ∂μ :=
        integral_nonneg fun ω => pow_nonneg (norm2_nonneg _) _
      have a3 : 0 ≤ ∫ ω, ‖X i ω‖ ^ 4 ∂μ := integral_nonneg fun ω => by positivity
      have a4 : 0 ≤ ∫ ω, ‖Y i ω‖ ^ 4 ∂μ := integral_nonneg fun ω => by positivity
      simp only [H, fourth]; positivity
    set T := ∑ i, H i with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => hH0 i
    have g1 : ∀ ℓ ∈ Finset.Icc (1 + 1) k, ∀ i,
        (2 * s) ^ (ℓ + (k - ℓ)) / (2 * η ^ γ) *
          (betaBar μ X Y (k - ℓ) γ + beta μ X Y (k - ℓ) γ i) *
            √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α) ≤
        (2 * s) ^ k / (2 * η ^ γ) * (C * (12 * H i + 4 * T / n)) := fun ℓ hℓ i => by
      rw [Finset.mem_Icc] at hℓ
      have hkl : k - ℓ + ℓ = k := by omega
      have b1 : ∀ j, _ := fun j =>
        beta_mul_le hX hY hX4 hY4 (κ := k - ℓ) (ℓ := ℓ) (by omega) ha hb hγ0.le hγ1 i j
      rw [hkl] at b1
      set R := √(∑ α ∈ multiIndices d ℓ, delta μ X Y α i ^ 2 / multiFactorial α)
      have b2 : betaBar μ X Y (k - ℓ) γ * R ≤ C * (4 * H i + 4 * T / n) := by
        rw [betaBar, div_mul_eq_mul_div, div_le_iff₀ hn', Finset.sum_mul]
        refine (Finset.sum_le_sum fun j _ => b1 j).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← hT]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      have hkl' : ℓ + (k - ℓ) = k := by omega
      rw [hkl', mul_assoc, add_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have b3 := b1 i
      calc _ ≤ C * (4 * H i + 4 * T / n) + C * (4 * (H i + H i)) := add_le_add b2 b3
        _ = _ := by ring
    have g2 : (2 * s) ^ k ≤ 8 * s ^ k := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases hk with rfl | rfl <;> norm_num
    calc Gamma μ X Y k γ 1 (fun ℓ => k - ℓ) η s ≤ ∑ i, ∑ _ℓ ∈ Finset.Icc (1 + 1) k,
          (2 * s) ^ k / (2 * η ^ γ) * (C * (12 * H i + 4 * T / n)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ℓ hℓ => g1 ℓ hℓ i
      _ = ((k - 1 : ℕ) : ℝ) * ((2 * s) ^ k / (2 * η ^ γ) * (C * (16 * T))) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← hT]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : k + 1 - (1 + 1) = k - 1 := by omega
          rw [this]
          congr 3
          field_simp
          ring
      _ ≤ 2 * (8 * s ^ k / (2 * η ^ γ) * (C * (16 * T))) := by
          have : ((k - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : k - 1 ≤ 2)
          gcongr
      _ = _ := by field_simp; ring
  -- the moment discrepancy
  have h3 : Delta μ X Y k s ≤ 1 / 2 * ∑ ℓ ∈ Finset.Icc 2 k,
      ‖∑ i, (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ)‖ := by
    have hsm : ∀ Z : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ), (∀ i, Measurable (Z i)) →
        (∀ i, Integrable (fun ω => norm2 (Z i ω) ^ 4) μ) → ∀ ℓ ≤ 4, ∀ i,
        Integrable (fun ω => feat ℓ (s • Z i ω)) μ := fun Z hZ hZ4 ℓ hℓ i => by
      refine integrable_feat ((hZ i).const_smul s) ?_
      simp_rw [norm2_smul, mul_pow]
      exact (integrable_npow_of_four (hZ i) (hZ4 i) hℓ).const_mul _
    have g1 : ∀ ℓ ≤ 4, ‖∑ i, (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ)‖ ^ 2 =
        n ^ 2 * ∑ α ∈ multiIndices d ℓ,
          deltaBar μ X Y α ^ 2 * s ^ (2 * ℓ) / multiFactorial α := fun ℓ hℓ => by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_coe_sort (multiIndices d ℓ)]
      refine Finset.sum_congr rfl fun α _ => ?_
      have e1 : (∑ i, (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ)) α =
          s ^ ℓ * (∑ i, delta μ X Y α.1 i) / √(multiFactorial α.1) := by
        refine (map_sum (EuclideanSpace.proj (𝕜 := ℝ) α) _ _).trans ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ) α = _
        rw [PiLp.sub_apply, integral_feat_apply (hsm X hX hX4 ℓ hℓ i),
          integral_feat_apply (hsm Y hY hY4 ℓ hℓ i), delta]
        simp_rw [monomial_smul, mem_multiIndices.1 α.2]
        rw [integral_const_mul, integral_const_mul]; ring
      rw [e1, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (multiFactorial_pos _).le, deltaBar]
      field_simp
      ring
    have g0 : ∑ α ∈ multiIndices d 1, deltaBar μ X Y α ^ 2 * s ^ (2 * 1) / multiFactorial α = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      obtain ⟨j, hj⟩ := monomial_of_sum_eq_one (p := p) (mem_multiIndices.1 hα)
      have : ∀ i, delta μ X Y α i = 0 := fun i => by
        rw [delta]; simp_rw [hj]; rw [hX0, hY0, sub_zero]
      simp [deltaBar, this]
    have g2 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Delta, g2, Finset.sum_insert (by simp), g0, zero_add]
    have g3 : (n : ℝ) / 2 * √(∑ ℓ ∈ Finset.Icc 2 k, ∑ α ∈ multiIndices d ℓ,
        deltaBar μ X Y α ^ 2 * s ^ (2 * ℓ) / multiFactorial α) =
        1 / 2 * √(∑ ℓ ∈ Finset.Icc 2 k,
          ‖∑ i, (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ)‖ ^ 2) := by
      have : ∑ ℓ ∈ Finset.Icc 2 k,
          ‖∑ i, (∫ ω, feat ℓ (s • X i ω) ∂μ - ∫ ω, feat ℓ (s • Y i ω) ∂μ)‖ ^ 2 =
          n ^ 2 * ∑ ℓ ∈ Finset.Icc 2 k, ∑ α ∈ multiIndices d ℓ,
            deltaBar μ X Y α ^ 2 * s ^ (2 * ℓ) / multiFactorial α := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ hℓ => g1 ℓ (by rw [Finset.mem_Icc] at hℓ; omega)
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]; ring
    rw [g3]
    exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_le _ _ fun _ _ => norm_nonneg _) (by norm_num)
  refine main.trans ?_
  have e3 : s ^ k * a ^ k * b ^ γ / η ^ γ = s ^ k * C / η ^ γ := by rw [hC]; ring
  rw [e3]
  linarith

end HigherOrderYurinskii
