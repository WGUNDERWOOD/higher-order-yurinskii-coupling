import HigherOrderYurinskii.Taylor

/-! Interpolation between two product measures by independent mixtures. Replacing `X_i` by `Y_i`
independently with probability `1 - θ` and differentiating in `θ` gives a sum of single swaps. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

section mix
variable {E : Type*} [MeasurableSpace E]

/-- The mixture `t P + (1 - t) Q`. -/
noncomputable def mix (t : ℝ) (P Q : Measure E) : Measure E :=
  ENNReal.ofReal t • P + ENNReal.ofReal (1 - t) • Q

lemma mix_one (P Q : Measure E) : mix 1 P Q = P := by simp [mix]

lemma mix_zero (P Q : Measure E) : mix 0 P Q = Q := by simp [mix]

lemma mix_update {n : ℕ} (P Q : Fin n → Measure E) (t : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    (fun j => mix (Function.update t i s j) (P j) (Q j)) =
      Function.update (fun j => mix (t j) (P j) (Q j)) i (mix s (P i) (Q i)) := by
  ext1 j
  by_cases hj : j = i
  · rw [hj]; simp
  · simp [hj]

lemma isProbabilityMeasure_mix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : IsProbabilityMeasure (mix t P Q) :=
  ⟨by
    simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2)]; simp⟩

lemma integrable_mix (t : ℝ) {P Q : Measure E} {h : E → ℝ} (hP : Integrable h P)
    (hQ : Integrable h Q) : Integrable h (mix t P Q) :=
  (hP.smul_measure ENNReal.ofReal_ne_top).add_measure (hQ.smul_measure ENNReal.ofReal_ne_top)

lemma integral_mix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {P Q : Measure E} {h : E → ℝ}
    (hP : Integrable h P) (hQ : Integrable h Q) :
    ∫ x, h x ∂(mix t P Q) = t * ∫ x, h x ∂P + (1 - t) * ∫ x, h x ∂Q := by
  rw [mix, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]
  rfl

end mix

section update
variable {E : Type*} [MeasurableSpace E] {n : ℕ}

lemma isProbabilityMeasure_update (ν : Fin n → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin n) (l : Measure E) [IsProbabilityMeasure l] (j : Fin n) :
    IsProbabilityMeasure (Function.update ν i l j) := by
  by_cases h : j = i
  · subst h; simpa
  · simp only [Function.update_of_ne h]; infer_instance

/-- Resampling one coordinate of a product measure. -/
lemma map_update_pi (ν : Fin n → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin n)
    (l : Measure E) [IsProbabilityMeasure l] :
    ((Measure.pi ν).prod l).map (fun q => Function.update q.1 i q.2) =
      Measure.pi (Function.update ν i l) := by
  have := isProbabilityMeasure_update ν i l
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have h1 : (fun q : (Fin n → E) × E => Function.update q.1 i q.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext ⟨z, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h, hx⟩ j
      by_cases hj : j = i
      · subst hj; simpa using hx
      · simpa [hj] using h j
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => Function.update ν i l j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma integrable_of_bdd {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {F : Z → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) : Integrable F ρ :=
  (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)

lemma integral_update_pi (ν : Fin n → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin n)
    (l : Measure E) [IsProbabilityMeasure l] {F : (Fin n → E) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, |F z| ≤ C) :
    ∫ z, F z ∂(Measure.pi (Function.update ν i l)) =
      ∫ z, ∫ x, F (Function.update z i x) ∂l ∂(Measure.pi ν) := by
  rw [← map_update_pi, integral_map measurable_update'.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod (fun q : (Fin n → E) × E => F (Function.update q.1 i q.2))
    (integrable_of_bdd (hF.comp measurable_update') fun q => hC _)

end update

/-- Derivative of a multi-affine function along the diagonal of the cube. -/
lemma hasDerivWithinAt_diag {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ)
    (h : ∀ t : Fin n → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Ψ (Function.update t i s) =
        s * Ψ (Function.update t i 1) + (1 - s) * Ψ (Function.update t i 0))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun θ => Ψ fun _ => θ)
      (∑ i, (Ψ (Function.update (fun _ => θ) i 1) - Ψ (Function.update (fun _ => θ) i 0)))
      (Set.Icc 0 1) θ := by
  induction n with
  | zero =>
    have : (fun θ : ℝ => Ψ fun _ => θ) = fun _ => Ψ 0 := by
      ext s; exact congrArg Ψ (Subsingleton.elim _ _)
    rw [this]
    simpa using hasDerivWithinAt_const θ (Set.Icc (0 : ℝ) 1) (Ψ 0)
  | succ n ih =>
    have hc : ∀ s : ℝ, (fun _ : Fin (n + 1) => s) = Fin.cons s (fun _ : Fin n => s) := fun s => by
      ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
    have hcube : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t : Fin n → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
        ∀ j, (Fin.cons a t : Fin (n + 1) → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := fun a ha t ht j => by
      refine Fin.cases ?_ (fun _ => ?_) j
      · simpa using ha
      · simpa using ht _
    have hsub : ∀ a ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun θ => Ψ (Fin.cons a fun _ : Fin n => θ))
        (∑ i, (Ψ (Fin.cons a (Function.update (fun _ => θ) i 1)) -
          Ψ (Fin.cons a (Function.update (fun _ => θ) i 0)))) (Set.Icc 0 1) θ := fun a ha =>
      ih (fun t => Ψ (Fin.cons a t)) fun t ht i s hs => by
        have := h (Fin.cons a t) (hcube a ha t ht) i.succ s hs
        simpa only [← Fin.cons_update] using this
    have h0 : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t : Fin n → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
        Ψ (Fin.cons a t) = a * Ψ (Fin.cons 1 t) + (1 - a) * Ψ (Fin.cons 0 t) := fun a ha t ht => by
      have := h (Fin.cons a t) (hcube a ha t ht) 0 a ha
      simpa only [Fin.update_cons_zero] using this
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hd := (((hasDerivWithinAt_id θ (Set.Icc (0 : ℝ) 1)).mul (hsub 1 h11)).add
      (((hasDerivWithinAt_id θ (Set.Icc (0 : ℝ) 1)).const_sub 1).mul (hsub 0 h01)))
    refine (hd.congr_deriv ?_).congr (fun s hs => ?_) ?_
    · rw [Fin.sum_univ_succ]
      simp only [hc θ, Fin.update_cons_zero, ← Fin.cons_update, id]
      have hupd : ∀ i : Fin n, ∀ b ∈ Set.Icc (0 : ℝ) 1,
          Ψ (Fin.cons θ (Function.update (fun _ => θ) i b)) =
            θ * Ψ (Fin.cons 1 (Function.update (fun _ => θ) i b)) +
              (1 - θ) * Ψ (Fin.cons 0 (Function.update (fun _ => θ) i b)) := fun i b hb =>
        h0 θ hθ _ fun j => by
          by_cases hj : j = i
          · subst hj; simpa using hb
          · simpa [hj] using hθ
      have hS : ∑ i : Fin n, (Ψ (Fin.cons θ (Function.update (fun _ => θ) i 1)) -
          Ψ (Fin.cons θ (Function.update (fun _ => θ) i 0))) =
          θ * ∑ i : Fin n, (Ψ (Fin.cons 1 (Function.update (fun _ => θ) i 1)) -
            Ψ (Fin.cons 1 (Function.update (fun _ => θ) i 0))) +
          (1 - θ) * ∑ i : Fin n, (Ψ (Fin.cons 0 (Function.update (fun _ => θ) i 1)) -
            Ψ (Fin.cons 0 (Function.update (fun _ => θ) i 0))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hupd i 1 h11, hupd i 0 h01]; ring
      rw [hS]; ring
    · change Ψ (fun _ => s) = _
      rw [hc s, h0 s hs _ fun _ => hs]; rfl
    · change Ψ (fun _ => θ) = _
      rw [hc θ, h0 θ hθ _ fun _ => hθ]; rfl

section swap
variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "V" => PiLp p (fun _ : Fin d => ℝ)

/-- The sum of all coordinates except the `i`th. -/
noncomputable def rest (i : Fin n) (z : Fin n → V) : V := ∑ j ∈ Finset.univ.erase i, z j

lemma sum_update (i : Fin n) (z : Fin n → V) (x : V) :
    ∑ j, Function.update z i x j = rest i z + x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, rest]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma rest_update {i j : Fin n} (hij : j ≠ i) (z : Fin n → V) (x : V) :
    rest i (Function.update z j x) = ∑ l ∈ (Finset.univ.erase i).erase j, z l + x := by
  rw [rest, ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩),
    Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]

lemma measurable_rest (i : Fin n) : Measurable (rest i : (Fin n → V) → V) :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply j

lemma integrable_monomial (P : Measure V) [IsProbabilityMeasure P] {r : ℝ}
    (hP : Integrable (fun x : V => norm2 x ^ r) P) {j : ℕ} (hj : (j : ℝ) ≤ r)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndices d j) : Integrable (fun y : V => monomial ν y) P := by
  have h1 := integrable_mixed measurable_id hP (a := j) (b := 0) le_rfl (by linarith)
  refine h1.mono' ?_ (ae_of_all _ fun y => ?_)
  · refine (Continuous.measurable ?_).aestronglyMeasurable
    exact continuous_finset_prod _ fun l _ => (PiLp.continuous_apply p _ l).pow _
  · simp only [id, Real.rpow_zero, mul_one]
    rw [Real.norm_eq_abs, monomial, Finset.abs_prod, ← mem_multiIndices.1 hν,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    exact PiLp.norm_apply_le (WithLp.toLp 2 (WithLp.ofLp y)) l

/-- Integrate a multi-index Taylor bound against a law with enough moments. -/
lemma integrated_taylor (P : Measure V) [IsProbabilityMeasure P] {r γ : ℝ} (hγ : 0 < γ) {K : ℕ}
    (hK : K + γ ≤ r) (hP : Integrable (fun x : V => norm2 x ^ r) P) {F : V → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (w : V) (c : (Fin d → ℕ) → ℝ)
    (s : ℕ → ℝ) {B : ℝ}
    (h : ∀ y, |F (w + y) - ∑ j ∈ Finset.range (K + 1), s j *
      ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * c ν| ≤
        B * (norm2 y ^ K * ‖y‖ ^ γ)) :
    |∫ y, F (w + y) ∂P - ∑ j ∈ Finset.range (K + 1), s j *
      ∑ ν ∈ multiIndices d j, (∫ y, monomial ν y ∂P) / multiFactorial ν * c ν| ≤
        B * ∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂P := by
  have hmon : ∀ j ∈ Finset.range (K + 1), ∀ ν ∈ multiIndices d j,
      Integrable (fun y : V => monomial ν y) P := fun j hj ν hν => by
    have hj' : (j : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact integrable_monomial P hP (by linarith) hν
  have hterm : ∀ j ∈ Finset.range (K + 1), Integrable (fun y : V => s j *
      ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * c ν) P := fun j hj =>
    (integrable_finset_sum _ fun ν hν => ((hmon j hj ν hν).div_const _).mul_const _).const_mul _
  have hpoly : Integrable (fun y : V => ∑ j ∈ Finset.range (K + 1), s j *
      ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * c ν) P :=
    integrable_finset_sum _ hterm
  have hFi : Integrable (fun y => F (w + y)) P :=
    integrable_of_bdd (hF.comp (measurable_const_add w)) fun y => hC _
  have he : ∑ j ∈ Finset.range (K + 1), s j *
      ∑ ν ∈ multiIndices d j, (∫ y, monomial ν y ∂P) / multiFactorial ν * c ν =
      ∫ y, ∑ j ∈ Finset.range (K + 1), s j *
        ∑ ν ∈ multiIndices d j, monomial ν y / multiFactorial ν * c ν ∂P := by
    rw [integral_finset_sum _ hterm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, integral_finset_sum _ fun ν hν =>
      ((hmon j hj ν hν).div_const _).mul_const _]
    refine congrArg _ (Finset.sum_congr rfl fun ν _ => ?_)
    rw [integral_mul_const, integral_div]
  rw [he, ← integral_sub hFi hpoly, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (hFi.sub hpoly).abs
    ((integrable_mixed measurable_id hP hγ.le hK).const_mul B) h

/-- Compare `E F(W_{-i})` and `E F(W_{-j})` when the relevant moments of the two summands agree. -/
lemma swap_bound (ν : Fin n → Measure V) [∀ i, IsProbabilityMeasure (ν i)] {r γ : ℝ}
    (hγ : 0 < γ) {K : ℕ} (hK : K + γ ≤ r)
    (hν : ∀ i, Integrable (fun x : V => norm2 x ^ r) (ν i)) {F : V → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) (c : V → (Fin d → ℕ) → ℝ) (s : ℕ → ℝ) {B : ℝ}
    (h : ∀ w y, |F (w + y) - ∑ q ∈ Finset.range (K + 1), s q *
      ∑ a ∈ multiIndices d q, monomial a y / multiFactorial a * c w a| ≤
        B * (norm2 y ^ K * ‖y‖ ^ γ))
    {i j : Fin n} (hij : i ≠ j)
    (hm : ∀ q ∈ Finset.range (K + 1), ∀ a ∈ multiIndices d q,
      ∫ y, monomial a y ∂(ν i) = ∫ y, monomial a y ∂(ν j)) :
    ∫ z, F (rest i z) ∂(Measure.pi ν) - ∫ z, F (rest j z) ∂(Measure.pi ν) ≤
      B * (∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν j) + ∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν i)) := by
  let R : (Fin n → V) → V := fun z => ∑ l ∈ (Finset.univ.erase i).erase j, z l
  have hR : Measurable R := Finset.measurable_sum _ fun l _ => measurable_pi_apply l
  have h1 : ∫ z, F (rest i z) ∂(Measure.pi ν) =
      ∫ z, ∫ x, F (R z + x) ∂(ν j) ∂(Measure.pi ν) := by
    have := integral_update_pi ν j (ν j) (hF.comp (measurable_rest i)) fun z => hC _
    rw [Function.update_eq_self] at this
    simpa only [Function.comp, rest_update hij.symm] using this
  have h2 : ∫ z, F (rest j z) ∂(Measure.pi ν) =
      ∫ z, ∫ x, F (R z + x) ∂(ν i) ∂(Measure.pi ν) := by
    have := integral_update_pi ν i (ν i) (hF.comp (measurable_rest j)) fun z => hC _
    rw [Function.update_eq_self] at this
    simpa only [Function.comp, rest_update hij, R, Finset.erase_right_comm (a := i)] using this
  have hi : ∀ l, Integrable (fun z => ∫ x, F (R z + x) ∂(ν l)) (Measure.pi ν) := fun l =>
    (integrable_of_bdd (ρ := (Measure.pi ν).prod (ν l))
      (F := fun q : (Fin n → V) × V => F (R q.1 + q.2))
      (hF.comp ((hR.comp measurable_fst).add measurable_snd)) fun q => hC _).integral_prod_left
  rw [h1, h2, ← integral_sub (hi j) (hi i)]
  have hpt : ∀ z, ∫ x, F (R z + x) ∂(ν j) - ∫ x, F (R z + x) ∂(ν i) ≤
      B * (∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν j) + ∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν i)) := fun z => by
    have a1 := (abs_le.1 (integrated_taylor (ν j) hγ hK (hν j) hF hC (R z) (c (R z)) s
      (h (R z)))).2
    have a2 := (abs_le.1 (integrated_taylor (ν i) hγ hK (hν i) hF hC (R z) (c (R z)) s
      (h (R z)))).1
    have a3 : ∑ q ∈ Finset.range (K + 1), s q * ∑ a ∈ multiIndices d q,
        (∫ y, monomial a y ∂(ν i)) / multiFactorial a * c (R z) a =
        ∑ q ∈ Finset.range (K + 1), s q * ∑ a ∈ multiIndices d q,
        (∫ y, monomial a y ∂(ν j)) / multiFactorial a * c (R z) a :=
      Finset.sum_congr rfl fun q hq => congrArg _ (Finset.sum_congr rfl fun a ha => by
        rw [hm q hq a ha])
    rw [a3] at a2
    linarith
  calc _ ≤ ∫ _z, B * (∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν j) + ∫ y, norm2 y ^ K * ‖y‖ ^ γ ∂(ν i))
        ∂(Measure.pi ν) := integral_mono ((hi j).sub (hi i)) (integrable_const _) hpt
    _ = _ := by simp

/-- The interpolating expectation. -/
noncomputable def interp (P Q : Fin n → Measure V) (f : V → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ z, f (∑ i, z i) ∂(Measure.pi fun i => mix (t i) (P i) (Q i))

lemma integrable_inner {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (ρ : Measure (Fin n → V)) [IsProbabilityMeasure ρ] (l : Measure V) [IsProbabilityMeasure l]
    (i : Fin n) : Integrable (fun z => ∫ x, f (rest i z + x) ∂l) ρ := by
  have hm : Measurable fun q : (Fin n → V) × V => f (rest i q.1 + q.2) :=
    hf.comp (((measurable_rest i).comp measurable_fst).add measurable_snd)
  exact (integrable_of_bdd (ρ := ρ.prod l) hm fun q => hC _).integral_prod_left

lemma measurable_comp_sum {f : V → ℝ} (hf : Measurable f) :
    Measurable fun z : Fin n → V => f (∑ i, z i) :=
  hf.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)

/-- Resample one summand from a mixture. -/
lemma integral_resample_mix {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (ν : Fin n → Measure V) [∀ i, IsProbabilityMeasure (ν i)] (P Q : Measure V)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (i : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z, f (∑ i, z i) ∂(Measure.pi (Function.update ν i (mix s P Q))) =
      s * ∫ z, ∫ x, f (rest i z + x) ∂P ∂(Measure.pi ν) +
      (1 - s) * ∫ z, ∫ x, f (rest i z + x) ∂Q ∂(Measure.pi ν) := by
  haveI hmix := isProbabilityMeasure_mix hs P Q
  have hup := integral_update_pi ν i (mix s P Q) (measurable_comp_sum hf) fun z => hC _
  rw [hup]
  have hin : ∀ z : Fin n → V, ∫ x, f (∑ j, Function.update z i x j) ∂(mix s P Q) =
      s * ∫ x, f (rest i z + x) ∂P + (1 - s) * ∫ x, f (rest i z + x) ∂Q := fun z => by
    simp_rw [sum_update]
    exact integral_mix hs
      (integrable_of_bdd (hf.comp (measurable_const_add (rest i z))) fun x => hC _)
      (integrable_of_bdd (hf.comp (measurable_const_add (rest i z))) fun x => hC _)
  rw [integral_congr_ae (ae_of_all _ hin),
    integral_add ((integrable_inner hf hC _ P i).const_mul s)
      ((integrable_inner hf hC _ Q i).const_mul (1 - s)), integral_const_mul, integral_const_mul]

lemma interp_update (P Q : Fin n → Measure V) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {f : V → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {t : Fin n → ℝ}
    (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    interp P Q f (Function.update t i s) =
      s * ∫ z, ∫ x, f (rest i z + x) ∂(P i) ∂(Measure.pi fun i => mix (t i) (P i) (Q i)) +
      (1 - s) * ∫ z, ∫ x, f (rest i z + x) ∂(Q i)
        ∂(Measure.pi fun i => mix (t i) (P i) (Q i)) := by
  haveI hν : ∀ i, IsProbabilityMeasure (mix (t i) (P i) (Q i)) := fun i =>
    isProbabilityMeasure_mix (ht i) (P i) (Q i)
  unfold interp
  rw [mix_update]
  exact integral_resample_mix hf hC (fun i => mix (t i) (P i) (Q i)) (P i) (Q i) i hs

/-- The derivative of the interpolation is a sum of single swaps. -/
lemma hasDerivWithinAt_interp (P Q : Fin n → Measure V) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {f : V → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun θ => interp P Q f fun _ => θ)
      (∑ i, (∫ z, ∫ x, f (rest i z + x) ∂(P i) ∂(Measure.pi fun i => mix θ (P i) (Q i)) -
        ∫ z, ∫ x, f (rest i z + x) ∂(Q i) ∂(Measure.pi fun i => mix θ (P i) (Q i))))
      (Set.Icc 0 1) θ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine (hasDerivWithinAt_diag (interp P Q f) (fun t ht i s hs => ?_) hθ).congr_deriv ?_
  · rw [interp_update P Q hf hC ht i hs, interp_update P Q hf hC ht i h11,
      interp_update P Q hf hC ht i h01]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [interp_update P Q hf hC (fun _ => hθ) i h11, interp_update P Q hf hC (fun _ => hθ) i h01]
    ring

end swap

/-- Integrate an affine bound on the derivative over `[0, 1]`. -/
lemma sub_le_of_deriv_le {Φ Φ' : ℝ → ℝ} {a b c : ℝ}
    (hΦ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (Φ' θ) (Set.Icc 0 1) θ)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Φ' θ ≤ a + θ * b + (1 - θ) * c) :
    Φ 1 - Φ 0 ≤ a + (b + c) / 2 := by
  let q : ℝ → ℝ := fun θ => a * θ + b * (θ ^ 2 / 2) + c * (θ - θ ^ 2 / 2)
  have hq : ∀ θ, HasDerivAt q (a + θ * b + (1 - θ) * c) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => θ ^ 2 / 2) θ θ := by
      convert (hasDerivAt_pow 2 θ).div_const 2 using 1; simp
    convert ((((hasDerivAt_id θ).const_mul a).add (h1.const_mul b)).add
      (((hasDerivAt_id θ).sub h1).const_mul c)) using 1
    ring
  have hd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun θ => Φ θ - q θ)
      (Φ' θ - (a + θ * b + (1 - θ) * c)) (Set.Icc 0 1) θ := fun θ hθ =>
    (hΦ θ hθ).sub (hq θ).hasDerivWithinAt
  have hanti : AntitoneOn (fun θ => Φ θ - q θ) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun θ hθ => (hd θ hθ).continuousWithinAt)
      (fun θ hθ => (hd θ (interior_subset hθ)).mono interior_subset) fun θ hθ => ?_
    exact sub_nonpos.2 (h θ (interior_subset hθ))
  have := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [q] at this
  linarith

end HigherOrderYurinskii
