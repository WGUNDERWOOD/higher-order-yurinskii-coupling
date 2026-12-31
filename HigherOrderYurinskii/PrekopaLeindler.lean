import Mathlib

/-! The Prékopa--Leindler inequality, used to prove Gaussian concentration. -/

open MeasureTheory
open scoped ENNReal Pointwise

namespace HigherOrderYurinskii

lemma volume_affine_image {c : ℝ} (hc : 0 < c) (e : ℝ) (K : Set ℝ) :
    volume ((fun x => c * x + e) '' K) = ENNReal.ofReal c * volume K := by
  have : (fun x => c * x + e) '' K = (fun y => y + e) '' (c • K) := by
    rw [← Set.image_smul, Set.image_image]; rfl
  rw [this, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_smul]
  simp [abs_of_pos hc]

lemma brunn_minkowski_compact {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K L C : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hKn : K.Nonempty) (hLn : L.Nonempty)
    (hC : ∀ x ∈ K, ∀ y ∈ L, (1 - s) * x + s * y ∈ C) :
    ENNReal.ofReal (1 - s) * volume K + ENNReal.ofReal s * volume L ≤ volume C := by
  obtain ⟨haK, ha⟩ := hK.isGreatest_sSup hKn
  obtain ⟨hbL, hb⟩ := hL.isLeast_sInf hLn
  set a := sSup K
  set b := sInf L
  have hs1' : 0 < 1 - s := by linarith
  rw [← volume_affine_image hs1' (s * b) K, ← volume_affine_image hs0 ((1 - s) * a) L]
  have hQ : MeasurableSet ((fun y => s * y + (1 - s) * a) '' L) :=
    (hL.image (by fun_prop)).measurableSet
  rw [← measure_union₀ hQ.nullMeasurableSet]
  · refine measure_mono (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩; exact hC x hx b hbL
    · rintro _ ⟨y, hy, rfl⟩
      have := hC a haK y hy
      rwa [add_comm] at this
  · refine measure_mono_null (t := {(1 - s) * a + s * b}) ?_ Real.volume_singleton
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 := mul_le_mul_of_nonneg_left (ha hx) hs1'.le
    have h2 := mul_le_mul_of_nonneg_left (hb hy) hs0.le
    simp only [Set.mem_singleton_iff] at hxy ⊢
    linarith

/-- One-dimensional Brunn--Minkowski inequality. -/
lemma brunn_minkowski {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, (1 - s) * x + s * y ∈ C) :
    ENNReal.ofReal (1 - s) * volume A + ENNReal.ofReal s * volume B ≤ volume C := by
  have hsup : ∀ {D : Set ℝ}, MeasurableSet D →
      volume D = ⨆ K : {K : Set ℝ // K ⊆ D ∧ IsCompact K}, volume K.1 := fun {D} hD => by
    rw [hD.measure_eq_iSup_isCompact, iSup_subtype]
    simp_rw [iSup_and]
  have hne : ∀ D : Set ℝ, Nonempty {K : Set ℝ // K ⊆ D ∧ IsCompact K} :=
    fun D => ⟨⟨∅, Set.empty_subset _, isCompact_empty⟩⟩
  have := hne A
  have := hne B
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  rw [hsup hA, hsup hB, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun ⟨K, hKA, hK⟩ ⟨L, hLB, hL⟩ => ?_
  refine le_trans ?_ (brunn_minkowski_compact hs0 hs1 (hK.insert a) (hL.insert b)
    (Set.insert_nonempty _ _) (Set.insert_nonempty _ _) fun x hx y hy =>
      hC x (Set.insert_subset ha hKA hx) y (Set.insert_subset hb hLB hy))
  gcongr <;> exact Set.subset_insert _ _

lemma prekopa_leindler_normalized {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {U V H : ℝ → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hH : Measurable H)
    (hU0 : ∀ x, 0 ≤ U x) (hV0 : ∀ x, 0 ≤ V x) (hH0 : ∀ x, 0 ≤ H x)
    (hU1 : ∀ x, U x ≤ 1) (hV1 : ∀ x, V x ≤ 1)
    (hUs : ∀ t < 1, ∃ x, t < U x) (hVs : ∀ t < 1, ∃ x, t < V x)
    (h : ∀ x y, U x ^ (1 - s) * V y ^ s ≤ H ((1 - s) * x + s * y)) :
    ENNReal.ofReal (1 - s) * (∫⁻ x, ENNReal.ofReal (U x)) +
      ENNReal.ofReal s * (∫⁻ x, ENNReal.ofReal (V x)) ≤ ∫⁻ x, ENNReal.ofReal (H x) := by
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hU0) hU.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hV0) hV.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hH0) hH.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hanti : Antitone fun t : ℝ => volume {x | t < U x} := fun t t' htt =>
    measure_mono fun x hx => lt_of_le_of_lt htt hx
  rw [← lintegral_add_left (hanti.measurable.const_mul _)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine brunn_minkowski hs0 hs1 (measurableSet_lt measurable_const hU)
      (measurableSet_lt measurable_const hV) (hUs t ht1) (hVs t ht1) fun x hx y hy => ?_
    have ht0 : (0 : ℝ) < t := ht
    refine lt_of_lt_of_le ?_ (h x y)
    calc t = t ^ (1 - s) * t ^ s := by rw [← Real.rpow_add ht0]; simp
      _ < _ := mul_lt_mul'' (Real.rpow_lt_rpow ht0.le hx (by linarith))
          (Real.rpow_lt_rpow ht0.le hy hs0) (by positivity) (by positivity)
  · have h1 : {x | t < U x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_le_of_lt ht1 hx) (not_lt.2 (hU1 x))
    have h2 : {x | t < V x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_le_of_lt ht1 hx) (not_lt.2 (hV1 x))
    simp [h1, h2]

lemma ennreal_geom_mean_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (a b : ℝ≥0∞) :
    a ^ (1 - s) * b ^ s ≤ ENNReal.ofReal (1 - s) * a + ENNReal.ofReal s * b := by
  have h1 : 0 < 1 - s := by linarith
  have h := ENNReal.young_inequality (a ^ (1 - s)) (b ^ s) (p := (1 - s)⁻¹) (q := s⁻¹)
    (Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ h1).2 (by linarith), by simp⟩)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ hs0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.ofReal_inv_of_pos h1,
    ENNReal.ofReal_inv_of_pos hs0, div_eq_mul_inv, div_eq_mul_inv, inv_inv, inv_inv] at h
  rwa [mul_comm a, mul_comm b] at h

lemma prekopa_leindler_bounded {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {u v h : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hh : Measurable h)
    (hub : ⨆ x, u x ≠ ∞) (hvb : ⨆ x, v x ≠ ∞)
    (H : ∀ x y, u x ^ (1 - s) * v y ^ s ≤ h ((1 - s) * x + s * y)) :
    (∫⁻ x, u x) ^ (1 - s) * (∫⁻ x, v x) ^ s ≤ ∫⁻ x, h x := by
  have hs1' : 0 < 1 - s := by linarith
  set M := ⨆ x, u x with hM
  set N := ⨆ x, v x with hN
  by_cases hM0 : M = 0
  · have : ∀ x, u x = 0 := fun x => le_antisymm (hM0 ▸ le_iSup u x) (zero_le _)
    simp [this, ENNReal.zero_rpow_of_pos hs1']
  by_cases hN0 : N = 0
  · have : ∀ x, v x = 0 := fun x => le_antisymm (hN0 ▸ le_iSup v x) (zero_le _)
    simp [this, ENNReal.zero_rpow_of_pos hs0]
  set D := M ^ (1 - s) * N ^ s with hD
  have hD0 : D ≠ 0 := mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hub).ne'
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hvb).ne'
  have hDt : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs1'.le hub)
    (ENNReal.rpow_ne_top_of_nonneg hs0.le hvb)
  have key : ∀ {w : ℝ → ℝ≥0∞} {R : ℝ≥0∞}, R = ⨆ x, w x → R ≠ 0 → R ≠ ∞ →
      (∀ x, w x / R ≤ 1) ∧ (∀ x, ENNReal.ofReal (w x / R).toReal = w x / R) ∧
      (∀ x, w x = R * (w x / R)) ∧ (∀ x, (w x / R).toReal ≤ 1) ∧
      ∀ t < (1 : ℝ), ∃ x, t < (w x / R).toReal := by
    intro w R hR hR0 hRt
    have h1 : ∀ x, w x / R ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by
      rw [one_mul, hR]; exact le_iSup w x)
    have h2 : ∀ x, w x / R ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
    refine ⟨h1, fun x => ENNReal.ofReal_toReal (h2 x),
      fun x => (ENNReal.mul_div_cancel hR0 hRt).symm,
      fun x => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h1 x), fun t ht => ?_⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · exact ⟨0, ht0.trans_le ENNReal.toReal_nonneg⟩
    · have h3 : ENNReal.ofReal t * R < R := by
        conv_rhs => rw [← one_mul R]
        exact ENNReal.mul_lt_mul_left hR0 hRt (by simpa using ht)
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 (hR ▸ h3 : ENNReal.ofReal t * R < ⨆ x, w x)
      refine ⟨x, (ENNReal.ofReal_lt_iff_lt_toReal ht0 (h2 x)).1 ?_⟩
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hR0) (Or.inl hRt)).2 hx
  obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := key hM hM0 hub
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := key hN hN0 hvb
  have hH1 : ∀ z, min (h z / D) 1 ≠ ∞ := fun z =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hn := prekopa_leindler_normalized hs0 hs1 (U := fun x => (u x / M).toReal)
    (V := fun x => (v x / N).toReal) (H := fun z => (min (h z / D) 1).toReal)
    (hu.div_const _).ennreal_toReal (hv.div_const _).ennreal_toReal
    ((hh.div_const _).min measurable_const).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) hu4 hv4 hu5 hv5 fun x y => by
      rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (hH1 _) (le_min ?_ ?_)
      · rw [ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDt)]
        refine le_trans (le_of_eq ?_) (H x y)
        conv_rhs => rw [hu3 x, hv3 y]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs1'.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, hD]
        ring
      · exact mul_le_one' (ENNReal.rpow_le_one (hu1 x) hs1'.le) (ENNReal.rpow_le_one (hv1 y) hs0.le)
  simp_rw [hu2, hv2, ENNReal.ofReal_toReal (hH1 _)] at hn
  have hiu : ∫⁻ x, u x = M * ∫⁻ x, u x / M := by
    rw [← lintegral_const_mul' _ _ hub]; exact lintegral_congr hu3
  have hiv : ∫⁻ x, v x = N * ∫⁻ x, v x / N := by
    rw [← lintegral_const_mul' _ _ hvb]; exact lintegral_congr hv3
  rw [hiu, hiv, ENNReal.mul_rpow_of_nonneg _ _ hs1'.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
  calc _ = D * ((∫⁻ x, u x / M) ^ (1 - s) * (∫⁻ x, v x / N) ^ s) := by rw [hD]; ring
    _ ≤ D * ∫⁻ x, min (h x / D) 1 := by
        gcongr
        exact (ennreal_geom_mean_le hs0 hs1 _ _).trans hn
    _ = ∫⁻ x, D * min (h x / D) 1 := (lintegral_const_mul' _ _ hDt).symm
    _ ≤ _ := lintegral_mono fun x => by
        calc D * min (h x / D) 1 ≤ D * (h x / D) := by gcongr; exact min_le_left _ _
          _ = h x := ENNReal.mul_div_cancel hD0 hDt

/-- One-dimensional Prékopa--Leindler inequality. -/
lemma prekopa_leindler_real {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {u v h : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hh : Measurable h)
    (H : ∀ x y, u x ^ (1 - s) * v y ^ s ≤ h ((1 - s) * x + s * y)) :
    (∫⁻ x, u x) ^ (1 - s) * (∫⁻ x, v x) ^ s ≤ ∫⁻ x, h x := by
  have hs1' : 0 < 1 - s := by linarith
  have htr : ∀ {w : ℝ → ℝ≥0∞}, Measurable w →
      ∫⁻ x, w x = ⨆ n : ℕ, ∫⁻ x, min (w x) n := fun {w} hw => by
    rw [← lintegral_iSup (fun n => hw.min measurable_const)
      fun n m hnm x => min_le_min le_rfl (by exact_mod_cast hnm)]
    refine lintegral_congr fun x => ?_
    change w x = ⨆ n : ℕ, w x ⊓ (n : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hpow : ∀ {r : ℝ}, 0 < r → ∀ f : ℕ → ℝ≥0∞, (⨆ n, f n) ^ r = ⨆ n, f n ^ r :=
    fun {r} hr f => (ENNReal.orderIsoRpow r hr).map_iSup f
  rw [htr hu, htr hv, hpow hs1', hpow hs0, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine prekopa_leindler_bounded hs0 hs1 (hu.min measurable_const) (hv.min measurable_const) hh
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun x => min_le_right _ _))
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (iSup_le fun x => min_le_right _ _))
    fun x y => le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

/-- Prékopa--Leindler inequality on `ℝ^d`. -/
theorem prekopa_leindler {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {d : ℕ}
    {u v h : (Fin d → ℝ) → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (hh : Measurable h)
    (H : ∀ x y, u x ^ (1 - s) * v y ^ s ≤ h ((1 - s) • x + s • y)) :
    (∫⁻ x, u x) ^ (1 - s) * (∫⁻ x, v x) ^ s ≤ ∫⁻ x, h x := by
  induction d with
  | zero =>
    have : ∀ w : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, w x = w 0 := fun w => by
      rw [volume_pi, Measure.pi_of_empty _ 0, lintegral_dirac]
    rw [this, this, this]
    exact (H 0 0).trans_eq (congrArg h (Subsingleton.elim _ _))
  | succ d ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have hem : Measurable e := e.measurable
    have hsplit : ∀ {w : (Fin (d + 1) → ℝ) → ℝ≥0∞}, Measurable w →
        ∫⁻ x, w x = ∫⁻ a, ∫⁻ y, w (e (a, y)) := fun {w} hw => by
      rw [← he.lintegral_comp hw, Measure.volume_eq_prod]
      exact lintegral_prod (fun z => w (e z)) (hw.comp hem).aemeasurable
    have hmarg : ∀ {w : (Fin (d + 1) → ℝ) → ℝ≥0∞}, Measurable w →
        Measurable fun a => ∫⁻ y, w (e (a, y)) := fun {w} hw =>
      (hw.comp hem).lintegral_prod_right'
    have hlin : ∀ a b x y, (1 - s) • e (a, x) + s • e (b, y) =
        e ((1 - s) * a + s * b, (1 - s) • x + s • y) := fun a b x y => by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [hsplit hu, hsplit hv, hsplit hh]
    refine prekopa_leindler_real hs0 hs1 (hmarg hu) (hmarg hv) (hmarg hh) fun a b => ?_
    refine ih (hu.comp (hem.comp measurable_prodMk_left))
      (hv.comp (hem.comp measurable_prodMk_left)) (hh.comp (hem.comp measurable_prodMk_left))
      fun x y => ?_
    rw [← hlin]
    exact H _ _

end HigherOrderYurinskii
