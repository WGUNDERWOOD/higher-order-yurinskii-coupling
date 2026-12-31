import HigherOrderYurinskii.BootstrapSchemes
import HigherOrderYurinskii.StrassenConditional

/-! The bootstrap coupling (`thm:bootstrap`). -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace HigherOrderYurinskii

lemma fourthMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {p : ℝ≥0∞} (μ : Measure Ω)
    (X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)) (m : PiLp p (fun _ : Fin d => ℝ)) (q : ℝ≥0∞) :
    0 ≤ fourthMoment μ X m q :=
  Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity)
    (by positivity)) _

/-- The defining property of `M_q`. -/
lemma fourthMoment_pow {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {p : ℝ≥0∞} (hn : 0 < n)
    (μ : Measure Ω) (X : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ))
    (m : PiLp p (fun _ : Fin d => ℝ)) (q : ℝ≥0∞) :
    n * fourthMoment μ X m q ^ 4 =
      ∑ i, ∫ ω, ‖WithLp.toLp q (WithLp.ofLp (X i ω - m))‖ ^ 4 ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : 0 ≤ (∑ i, ∫ ω, ‖WithLp.toLp q (WithLp.ofLp (X i ω - m))‖ ^ 4 ∂μ) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity) (by positivity)
  have h1 : fourthMoment μ X m q ^ 4 =
      (∑ i, ∫ ω, ‖WithLp.toLp q (WithLp.ofLp (X i ω - m))‖ ^ 4 ∂μ) / n := by
    rw [fourthMoment, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  rw [h1]; field_simp

/-- Bootstrap coupling (`thm:bootstrap`). The constant `C` is universal. Here `m` is the paper's
mean `μ`, and `Y i` is `Y_i*`. -/
theorem bootstrap : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Fin n → Ω → PiLp p (fun _ : Fin d => ℝ)}
      {m : PiLp p (fun _ : Fin d => ℝ)} {k : ℕ} {γ : ℝ},
      0 < n → 0 < d → (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∫ ω, X i ω ∂μ = m) → (∀ i, Integrable (fun ω => norm2 (X i ω - m) ^ 4) μ) →
      (k = 2 ∨ k = 3) → 0 < γ → γ ≤ 1 → IsBootstrap μ k X Y →
      ∀ {t η : ℝ}, 0 < t → 0 < η →
        ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω')
          (X' : Ω' → Fin n → PiLp p (fun _ : Fin d => ℝ))
          (S' T' : Ω' → PiLp p (fun _ : Fin d => ℝ)),
          IsProbabilityMeasure ν ∧
          IdentDistrib S' (partialSum fun i ω => X i ω - m) ν μ ∧
          IndepFun S' X' ν ∧
          IdentDistrib (fun ω => (X' ω, T' ω)) (fun ω => (fun i => X i ω, partialSum Y ω)) ν μ ∧
          ν.real {ω | η < ‖S' ω - T' ω‖} ≤
            2 * Real.exp (-t ^ 2 / 2) +
              C * √n * phi p d t ^ 2 * fourthMoment μ X m 2 ^ 2 / η ^ 2 +
              C * n * phi p d t ^ k * fourthMoment μ X m 2 ^ k * fourthMoment μ X m p ^ γ /
                η ^ ((k : ℝ) + γ) := by
  refine ⟨6000000, by norm_num, ?_⟩
  intro Ω _ μ _ n d p _ X Y m k γ hn hd hX hXi hm hX4 hk hγ0 hγ1 hY t η ht hη
  obtain ⟨hYm, E, _, θ, h, hS, hlaw⟩ := exists_scheme hn hX hY
  have := hS.prob
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := phi_pos (p := p) hd ht.le
  set φ := phi p d t
  set M2 := fourthMoment μ X m 2
  set Mp := fourthMoment μ X m p
  have hM2 : 0 ≤ M2 := fourthMoment_nonneg μ X m 2
  have hMp : 0 ≤ Mp := fourthMoment_nonneg μ X m p
  have hDm : Measurable fun ω i => X i ω := measurable_pi_lambda _ hX
  have hSm : Measurable (partialSum fun i ω => X i ω - m) :=
    measurable_partialSum fun i => (hX i).sub_const m
  have hTm : Measurable (partialSum Y) := measurable_partialSum hYm
  set D := μ.map fun ω i => X i ω with hD
  set L := μ.map (partialSum fun i ω => X i ω - m) with hL
  have pD : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hDm.aemeasurable
  have pL : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hSm.aemeasurable
  set Q := μ.map fun ω => ((fun i => X i ω), partialSum Y ω) with hQ
  have pQ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map (hDm.prodMk hTm).aemeasurable
  have hmsum : Measurable fun q : (Fin n → PiLp p (fun _ : Fin d => ℝ)) × (Fin n → E) =>
      (q.1, ∑ i, h i q.1 (q.2 i)) :=
    measurable_fst.prodMk (Finset.measurable_sum _ fun i _ =>
      (hS.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hη3 : 0 < η / 3 := by positivity
  have hηγ := Real.rpow_pos_of_pos hη γ
  have hηk := Real.rpow_pos_of_pos hη ((k : ℝ) + γ)
  set R := 2 * Real.exp (-t ^ 2 / 2) + 6000000 * √n * φ ^ 2 * M2 ^ 2 / η ^ 2 +
    6000000 * n * φ ^ k * M2 ^ k * Mp ^ γ / η ^ ((k : ℝ) + γ) with hR
  have hRpos : 0 < R := by
    have := Real.rpow_nonneg hMp γ
    have := Real.exp_pos (-t ^ 2 / 2)
    positivity
  -- the averaged approximation, with the constants `M_q` obtained as limits
  have hAB : ∀ A B : Set ((Fin n → PiLp p (fun _ : Fin d => ℝ)) × PiLp p (fun _ : Fin d => ℝ)),
      MeasurableSet A → MeasurableSet B → (∀ x s u, (x, s) ∈ A → dist s u < η → (x, u) ∈ B) →
      (D.prod L).real A ≤ Q.real B + R := by
    intro A B hA hB hAB
    have hQB : Q.real B = (D.prod (Measure.pi θ)).real {q | (q.1, ∑ i, h i q.1 (q.2 i)) ∈ B} := by
      rw [hlaw, map_measureReal_apply hmsum hB]; rfl
    let r : ℝ → ℝ := fun e => 2 * Real.exp (-t ^ 2 / 2) +
      66950 * n * ((φ / (η / 3)) ^ k * (M2 + e) ^ k * (Mp + e) ^ γ / (η / 3) ^ γ) +
      150 * (√n * (φ / (η / 3) * (M2 + e)) ^ 2)
    have hr : ∀ e, 0 < e → (D.prod L).real A - Q.real B ≤ r e := fun e he => by
      rw [hQB]
      have p1 : ∑ i, ∫ ω, norm2 (X i ω - m) ^ 4 ∂μ ≤ n * (M2 + e) ^ 4 := by
        refine (fourthMoment_pow hn μ X m 2).symm.le.trans ?_
        have : M2 ≤ M2 + e := by linarith
        gcongr
      have p2 : ∑ i, ∫ ω, ‖X i ω - m‖ ^ 4 ∂μ ≤ n * (Mp + e) ^ 4 := by
        refine (fourthMoment_pow hn μ X m p).symm.le.trans ?_
        have : Mp ≤ Mp + e := by linarith
        gcongr
      refine scheme_borel hn hd hX hXi hm hX4 hk hγ0 hγ1 hS (by linarith) (by linarith) p1 p2 ht
        hη3 hA hB fun x s u hx hsu => hAB x s u hx (by linarith)
    have hrc : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := by
      have : Continuous r := by
        have c1 : Continuous fun e : ℝ => (Mp + e) ^ γ :=
          (Real.continuous_rpow_const hγ0.le).comp (continuous_const.add continuous_id)
        fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : (D.prod L).real A - Q.real B ≤ r 0 :=
      ge_of_tendsto hrc (by filter_upwards [self_mem_nhdsWithin] with e he using hr e he)
    have h1 : r 0 ≤ R := by
      have e1 : (φ / (η / 3)) ^ k * (M2 + 0) ^ k * (Mp + 0) ^ γ / (η / 3) ^ γ =
          3 ^ k * 3 ^ γ * (φ ^ k * M2 ^ k * Mp ^ γ / η ^ ((k : ℝ) + γ)) := by
        rw [Real.div_rpow hη.le (by norm_num), Real.rpow_add hη, Real.rpow_natCast, add_zero,
          add_zero, div_pow φ, div_pow η]
        have : (0 : ℝ) < 3 ^ γ := by positivity
        field_simp
      have e2 : (3 : ℝ) ^ k * 3 ^ γ ≤ 81 := by
        have a1 : (3 : ℝ) ^ k ≤ 27 := by rcases hk with rfl | rfl <;> norm_num
        have a2 : (3 : ℝ) ^ γ ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1).trans_eq (Real.rpow_one 3)
        have a3 : (0 : ℝ) < 3 ^ γ := by positivity
        nlinarith
      have hW : 0 ≤ φ ^ k * M2 ^ k * Mp ^ γ / η ^ ((k : ℝ) + γ) := by
        have := Real.rpow_nonneg hMp γ
        positivity
      set W := φ ^ k * M2 ^ k * Mp ^ γ / η ^ ((k : ℝ) + γ) with hWd
      have e3 : 6000000 * n * φ ^ k * M2 ^ k * Mp ^ γ / η ^ ((k : ℝ) + γ) = 6000000 * (n * W) := by
        rw [hWd]; ring
      have e4 : 6000000 * √n * φ ^ 2 * M2 ^ 2 / η ^ 2 =
          6000000 * (√n * φ ^ 2 * M2 ^ 2 / η ^ 2) := by ring
      have e5 : 150 * (√n * (φ / (η / 3) * (M2 + 0)) ^ 2) =
          1350 * (√n * φ ^ 2 * M2 ^ 2 / η ^ 2) := by field_simp; ring
      have e6 : 66950 * n * (3 ^ k * 3 ^ γ * W) ≤ 66950 * 81 * (n * W) := by
        have : (3 : ℝ) ^ k * 3 ^ γ * W ≤ 81 * W := mul_le_mul_of_nonneg_right e2 hW
        calc _ ≤ 66950 * n * (81 * W) := by gcongr
          _ = _ := by ring
      have e7 : 0 ≤ n * W := by positivity
      have e8 : 0 ≤ √n * φ ^ 2 * M2 ^ 2 / η ^ 2 := by positivity
      simp only [r]
      rw [hR, e1, e3, e4, e5]
      linarith
    linarith
  have hfst : (D.prod L).fst = Q.fst := by
    rw [Measure.fst_prod, hQ, Measure.fst_map_prodMk hTm]
  obtain ⟨ν, hν, n1, n2, n3⟩ := strassen_conditional (D.prod L) Q hfst hη hRpos hAB
  have m1 : Measurable fun z : (Fin n → PiLp p (fun _ : Fin d => ℝ)) ×
    PiLp p (fun _ : Fin d => ℝ) × PiLp p (fun _ : Fin d => ℝ) => (z.1, z.2.1) := by fun_prop
  have m2 : Measurable fun z : (Fin n → PiLp p (fun _ : Fin d => ℝ)) ×
    PiLp p (fun _ : Fin d => ℝ) × PiLp p (fun _ : Fin d => ℝ) => (z.1, z.2.2) := by fun_prop
  have l1 : ν.map (fun z => z.1) = D := by
    have := congrArg Measure.fst n1
    rwa [Measure.fst_prod, Measure.fst_map_prodMk (by fun_prop)] at this
  have l2 : ν.map (fun z => z.2.1) = L := by
    have := congrArg Measure.snd n1
    rwa [Measure.snd_prod, Measure.snd_map_prodMk (by fun_prop)] at this
  refine ⟨_, _, ν, fun z => z.1, fun z => z.2.1, fun z => z.2.2, hν,
    ⟨by fun_prop, hSm.aemeasurable, l2⟩, ?_, ⟨m2.aemeasurable, (hDm.prodMk hTm).aemeasurable, n2⟩, ?_⟩
  · refine IndepFun.symm ((indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_)
    rw [l1, l2]; exact n1
  · simpa only [dist_eq_norm] using n3

end HigherOrderYurinskii
