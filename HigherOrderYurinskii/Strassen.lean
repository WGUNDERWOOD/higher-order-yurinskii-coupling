import HigherOrderYurinskii.StrassenFinite

/-! Strassen's theorem, by discretization and Prokhorov's theorem. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HigherOrderYurinskii

section glue
variable {S ι : Type*} [MeasurableSpace S] [Fintype ι]

lemma ofReal_weight {w p q : ℝ} (hq : 0 ≤ q) (h : q = 0 → w = 0) :
    ENNReal.ofReal (w / (p * q)) * ENNReal.ofReal q = ENNReal.ofReal (w / p) := by
  rw [← ENNReal.ofReal_mul' hq]
  congr 1
  by_cases h0 : q = 0
  · simp [h0, h h0]
  · field_simp

lemma sum_measure_inter (P : Measure S) {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hU : ⋃ i, B i = Set.univ)
    {s : Set S} (hs : MeasurableSet s) : ∑ i, P (s ∩ B i) = P s := by
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion
    (fun i j hij => (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
    (fun i => hs.inter (hB i)), ← Set.inter_iUnion, hU, Set.inter_univ]

/-- Glue a coupling of the cell probabilities to a coupling of the measures. -/
lemma glue_coupling (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hU : ⋃ i, B i = Set.univ)
    {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = P.real (B i))
    (hw2 : ∀ j, ∑ i, w i j = Q.real (B j)) (R : ι → ι → Prop) [DecidableRel R]
    {E : Set (S × S)} (hE : MeasurableSet E) (hR : ∀ i j, R i j → E ∩ (B i ×ˢ B j) = ∅) :
    ∃ π : Measure (S × S), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      π.real E ≤ ∑ i, ∑ j, if R i j then 0 else w i j := by
  have hp0 : ∀ i, P.real (B i) = 0 → ∀ j, w i j = 0 := fun i h j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw i j).1 ((hw1 i).trans h) j (Finset.mem_univ j)
  have hq0 : ∀ j, Q.real (B j) = 0 → ∀ i, w i j = 0 := fun j h i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i j).1 ((hw2 j).trans h) i (Finset.mem_univ i)
  have hP : ∀ i, P (B i) = ENNReal.ofReal (P.real (B i)) := fun i =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  have hQ : ∀ i, Q (B i) = ENNReal.ofReal (Q.real (B i)) := fun i =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  let π : Measure (S × S) := ∑ i, ∑ j, ENNReal.ofReal (w i j / (P.real (B i) * Q.real (B j))) •
    (P.prod Q).restrict (B i ×ˢ B j)
  have hπ : ∀ {F : Set (S × S)}, MeasurableSet F → π F = ∑ i, ∑ j,
      ENNReal.ofReal (w i j / (P.real (B i) * Q.real (B j))) *
        (P.prod Q) (F ∩ (B i ×ˢ B j)) := fun {F} hF => by
    simp only [π, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hF]
  have hcancel : ∀ (M : Measure S) (i : ι) (s : Set S) (v : ι → ℝ), (∀ j, 0 ≤ v j) →
      ∑ j, v j = M.real (B i) → IsProbabilityMeasure M →
      ∑ j, ENNReal.ofReal (v j / M.real (B i)) * M (s ∩ B i) = M (s ∩ B i) := by
    intro M i s v hv hs hM
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      fun j _ => div_nonneg (hv j) measureReal_nonneg, ← Finset.sum_div, hs]
    by_cases h0 : M.real (B i) = 0
    · have : M (s ∩ B i) = 0 := measure_mono_null Set.inter_subset_right
        ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0)
      simp [this]
    · simp [div_self h0]
  have h1 : π.map Prod.fst = P := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, hπ (measurable_fst hs),
      ← sum_measure_inter P hB hd hU hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hcancel P i s (w i) (hw i) (hw1 i) inferInstance]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Prod.fst ⁻¹' s ∩ (B i ×ˢ B j) = (s ∩ B i) ×ˢ B j := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [this, Measure.prod_prod, hQ j, mul_comm (P _), ← mul_assoc,
      ofReal_weight measureReal_nonneg fun h => hq0 j h i]
  have h2 : π.map Prod.snd = Q := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, hπ (measurable_snd hs),
      ← sum_measure_inter Q hB hd hU hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcancel Q j s (fun i => w i j) (fun i => hw i j) (hw2 j) inferInstance]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Prod.snd ⁻¹' s ∩ (B i ×ˢ B j) = B i ×ˢ (s ∩ B j) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [this, Measure.prod_prod, hP i, ← mul_assoc, mul_comm (P.real (B i)),
      ofReal_weight measureReal_nonneg fun h => hp0 i h j]
  have hprob : IsProbabilityMeasure π := ⟨by
    have := congrArg (fun M : Measure S => M Set.univ) h1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this⟩
  refine ⟨π, hprob, h1, h2, ?_⟩
  have hnn : ∀ i j, 0 ≤ if R i j then 0 else w i j := fun i j => by
    split_ifs; exacts [le_rfl, hw i j]
  refine ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j) ?_
  rw [hπ hE, ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn i j]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · simp [hR i j hij]
  · calc _ ≤ ENNReal.ofReal (w i j / (P.real (B i) * Q.real (B j))) *
          (P.prod Q) (B i ×ˢ B j) := by gcongr; exact Set.inter_subset_right
      _ = ENNReal.ofReal (w i j / 1) := by
          rw [Measure.prod_prod, hP i, hQ j, mul_comm (ENNReal.ofReal (P.real (B i))),
            ← mul_assoc, ofReal_weight measureReal_nonneg fun h => hq0 j h i]
          have := ofReal_weight (p := 1) (measureReal_nonneg (μ := P) (s := B i))
            fun h => hp0 i h j
          rwa [one_mul] at this
      _ = _ := by rw [div_one]

end glue

section
variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
  [BorelSpace S]

/-- Approximate version of Strassen's theorem. -/
lemma strassen_approx (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε ε' δ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ) (hε : 0 < ε)
    (hPQ : ∀ A : Set S, MeasurableSet A → P.real A ≤ Q.real (Metric.cthickening ε A) + ε') :
    ∃ π : Measure (S × S), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      π.real {z | ε + δ < dist z.1 z.2} ≤ ε' + δ := by
  classical
  obtain ⟨As, hAm, hAb, hAd, hAU, hAdisj⟩ :=
    SeparableSpace.exists_measurable_partition_diam_le S (ε := δ / 3) (by positivity)
  let T : ℕ → Set S := fun N => (⋃ n < N, As n)ᶜ
  have hTm : ∀ N, MeasurableSet (T N) := fun N =>
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hAm n).compl
  obtain ⟨N, hN⟩ : ∃ N, P.real (T N) + Q.real (T N) ≤ δ / 2 := by
    have hanti : Antitone T := fun a b hab => Set.compl_subset_compl.2
      (Set.iUnion₂_subset fun n hn => Set.subset_iUnion₂_of_subset n (hn.trans_le hab) subset_rfl)
    have hempty : ⋂ N, T N = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hAU ▸ Set.mem_univ x : x ∈ ⋃ n, As n)
      exact Set.mem_iInter.1 hx (n + 1) (Set.mem_iUnion₂.2 ⟨n, n.lt_succ_self, hn⟩)
    have ht := tendsto_measure_iInter_atTop (μ := P + Q)
      (fun N => (hTm N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at ht
    obtain ⟨N, hN⟩ := (ht.eventually_lt_const
      (ENNReal.ofReal_pos.2 (by positivity : 0 < δ / 2))).exists
    refine ⟨N, ?_⟩
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN.le
    change ((P + Q) (T N)).toReal ≤ _ at h1
    rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by positivity)] at h1
  let B : Option (Fin N) → Set S := fun o => o.elim (T N) fun i => As i
  have hBm : ∀ i, MeasurableSet (B i) := by
    rintro (_ | i); exacts [hTm N, hAm i]
  have hTd : ∀ i : Fin N, Disjoint (T N) (As i) := fun i =>
    Set.disjoint_left.2 fun x hx hxi => hx (Set.mem_iUnion₂.2 ⟨i, i.2, hxi⟩)
  have hBd : Pairwise fun i j => Disjoint (B i) (B j) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact hTd j
    · exact (hTd i).symm
    · exact hAdisj fun h => hij (congrArg some (Fin.ext h))
  have hBU : ⋃ i, B i = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ T N
    · exact Set.mem_iUnion.2 ⟨none, hx⟩
    · obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 (not_not.1 hx)
      exact Set.mem_iUnion.2 ⟨some ⟨n, hn⟩, hxn⟩
  have hsum : ∀ (M : Measure S) [IsProbabilityMeasure M] (I : Finset (Option (Fin N))),
      M.real (⋃ i ∈ I, B i) = ∑ i ∈ I, M.real (B i) := fun M _ I =>
    measureReal_biUnion_finset (fun i _ j _ hij => hBd hij) fun i _ => hBm i
  have hone : ∀ (M : Measure S) [IsProbabilityMeasure M], ∑ i, M.real (B i) = 1 := fun M _ => by
    rw [← hsum]; simp [hBU]
  let R : Option (Fin N) → Option (Fin N) → Prop := fun i j =>
    ∀ x ∈ B i, ∀ y ∈ B j, dist x y ≤ ε + δ
  have hall : ∀ I : Finset (Option (Fin N)), ∑ i ∈ I, P.real (B i) ≤
      (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R i j), Q.real (B j)) + (ε' + δ / 2) := by
    intro I
    set J := Finset.univ.filter (fun j => ∃ i ∈ I, R i j) with hJ
    set A := ⋃ i ∈ I.erase none, B i with hA
    have h1 : ∑ i ∈ I, P.real (B i) ≤ P.real (T N) + P.real A := by
      rw [hA, hsum]
      calc _ ≤ ∑ i ∈ insert none (I.erase none), P.real (B i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset _ _)
              fun _ _ _ => measureReal_nonneg
        _ = _ := by rw [Finset.sum_insert (Finset.notMem_erase _ _)]; rfl
    have hsub : Metric.cthickening ε A ⊆ (⋃ j ∈ J, B j) ∪ T N := by
      intro y hy
      obtain ⟨x, hxA, hxy⟩ := Metric.mem_thickening_iff.1
        (Metric.cthickening_subset_thickening' (by positivity : 0 < ε + δ / 3)
          (by linarith) A hy)
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxA
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.1 (hBU ▸ Set.mem_univ y : y ∈ ⋃ j, B j)
      rcases j with _ | j
      · exact Or.inr hyj
      · refine Or.inl (Set.mem_iUnion₂.2 ⟨some j, ?_, hyj⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, i, Finset.mem_of_mem_erase hi, ?_⟩
        obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase hi)
        intro x' hx' y' hy'
        have h2 := (Metric.dist_le_diam_of_mem (hAb i) hx' hxi).trans (hAd i)
        have h3 := (Metric.dist_le_diam_of_mem (hAb j) hyj hy').trans (hAd j)
        have h4 := dist_triangle4 x' x y y'
        rw [dist_comm x y] at h4
        linarith
    have h5 : Q.real (Metric.cthickening ε A) ≤ ∑ j ∈ J, Q.real (B j) + Q.real (T N) := by
      rw [← hsum]
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have h6 := hPQ A (Finset.measurableSet_biUnion _ fun i _ => hBm i)
    linarith
  obtain ⟨w, hw0, hw1, hw2, hw3⟩ := finite_strassen (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) (hone P) (hone Q) R (by positivity : 0 ≤ ε' + δ / 2)
    (by positivity : 0 < δ / 2) hall
  obtain ⟨π, h1, h2, h3, h4⟩ := glue_coupling P Q hBm hBd hBU hw0 hw1 hw2 R
    (E := {z | ε + δ < dist z.1 z.2}) (measurableSet_lt measurable_const measurable_dist)
    fun i j hij => Set.eq_empty_of_forall_notMem fun z hz =>
      absurd (hij _ hz.2.1 _ hz.2.2) (not_le.2 hz.1)
  exact ⟨π, h1, h2, h3, by linarith⟩

/-- Strassen's theorem, in the direction used in the paper. The closed enlargement
`{x | d(x, A) ≤ ε}` is `Metric.cthickening ε A`.
Cited in the paper from Pollard (2002), Section 10.3, Theorem 8. -/
theorem strassen {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (P Q : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hPQ : ∀ A : Set S, MeasurableSet A → P.real A ≤ Q.real (Metric.cthickening ε A) + ε') :
    ∃ π : Measure (S × S), IsProbabilityMeasure π ∧
      π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧ π.real {z | ε < dist z.1 z.2} ≤ ε' := by
  choose π hπ h1 h2 h3 using fun n : ℕ =>
    strassen_approx P Q hε' (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) hε hPQ
  let μs : ℕ → ProbabilityMeasure (S × S) := fun n => ⟨π n, hπ n⟩
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (S × S)) : Measure (S × S)) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro e he
    have he2 : 0 < e / 2 := ENNReal.half_pos he.ne'
    obtain ⟨K, hK, hKP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P)) _ he2
    obtain ⟨K', hK', hKQ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := Q)) _ he2
    refine ⟨K ×ˢ K', hK.prod hK', ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change π n (K ×ˢ K')ᶜ ≤ e
    have hsub : (K ×ˢ K')ᶜ ⊆ Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' K'ᶜ := fun z hz => by
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at h
      exact hz h
    calc _ ≤ π n (Prod.fst ⁻¹' Kᶜ) + π n (Prod.snd ⁻¹' K'ᶜ) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = P Kᶜ + Q K'ᶜ := by
          rw [← Measure.map_apply measurable_fst hK.measurableSet.compl,
            ← Measure.map_apply measurable_snd hK'.measurableSet.compl, h1, h2]
      _ ≤ e / 2 + e / 2 := add_le_add (hKP P rfl) (hKQ Q rfl)
      _ = e := ENNReal.add_halves e
  obtain ⟨ν, -, hν⟩ := (isCompact_closure_of_isTightMeasureSet htight).ultrafilter_le_nhds
    (Ultrafilter.map μs (hyperfilter ℕ))
    (le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun n =>
      subset_closure (Set.mem_range_self n))))
  have hlim : Tendsto μs (hyperfilter ℕ : Filter ℕ) (𝓝 ν) := hν
  have hmarg : ∀ {f : S × S → S} (hf : Continuous f) (M : Measure S) (_ : IsProbabilityMeasure M),
      (∀ n, (π n).map f = M) → (ν : Measure (S × S)).map f = M := by
    intro f hf M hM h
    have h4 := ((ProbabilityMeasure.continuous_map hf).tendsto ν).comp hlim
    have h5 : ((fun ρ : ProbabilityMeasure (S × S) => ρ.map hf.measurable.aemeasurable) ∘ μs) =
        fun _ => (⟨M, hM⟩ : ProbabilityMeasure S) := by
      ext1 n; exact Subtype.ext (h n)
    rw [h5] at h4
    have h6 := tendsto_nhds_unique (X := ProbabilityMeasure S) h4 tendsto_const_nhds
    exact congrArg (fun ρ : ProbabilityMeasure S => (ρ : Measure S)) h6
  refine ⟨ν, inferInstance, hmarg continuous_fst P inferInstance h1,
    hmarg continuous_snd Q inferInstance h2, ?_⟩
  have hopen : ∀ η : ℝ, 0 < η →
      (ν : Measure (S × S)) {z | ε + η < dist z.1 z.2} ≤ ENNReal.ofReal ε' := by
    intro η hη
    have hG : IsOpen {z : S × S | ε + η < dist z.1 z.2} :=
      isOpen_lt continuous_const continuous_dist
    refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ => ?_
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    have h6 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < min η θ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (lt_min hη (by exact_mod_cast hθ))
    filter_upwards [Nat.hyperfilter_le_atTop h6] with n hn
    have h7 : π n {z | ε + η < dist z.1 z.2} ≤ ENNReal.ofReal (ε' + θ) := by
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      refine le_trans (measureReal_mono fun z hz => ?_) ((h3 n).trans ?_)
      · simp only [Set.mem_setOf_eq] at hz ⊢
        linarith [min_le_left η (θ : ℝ)]
      · linarith [min_le_right η (θ : ℝ)]
    rwa [ENNReal.ofReal_add hε'.le θ.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h7
  have hU : {z : S × S | ε < dist z.1 z.2} =
      ⋃ n : ℕ, {z | ε + 1 / ((n : ℝ) + 1) < dist z.1 z.2} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
      linarith
  have hmono : Monotone fun n : ℕ => {z : S × S | ε + 1 / ((n : ℝ) + 1) < dist z.1 z.2} :=
    fun a b hab z hz => by
      have h8 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
      simp only [Set.mem_setOf_eq] at hz ⊢
      linarith
  refine ENNReal.toReal_le_of_le_ofReal hε'.le ?_
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun n => hopen _ Nat.one_div_pos_of_nat

end

end HigherOrderYurinskii
