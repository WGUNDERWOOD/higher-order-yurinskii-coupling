import HigherOrderYurinskii.Strassen

/-! A conditional version of Strassen's theorem: couple two laws on `E × V` with the same first
marginal, keeping the first coordinate equal. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HigherOrderYurinskii

section limit
variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Couplings with fixed marginals have a limit point, which retains lower bounds on the
probabilities of closed sets. -/
lemma coupling_limit (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (π : ℕ → Measure (S × S)) (hπ : ∀ n, IsProbabilityMeasure (π n))
    (h1 : ∀ n, (π n).map Prod.fst = P) (h2 : ∀ n, (π n).map Prod.snd = Q) :
    ∃ ν : Measure (S × S), IsProbabilityMeasure ν ∧ ν.map Prod.fst = P ∧ ν.map Prod.snd = Q ∧
      ∀ F : Set (S × S), IsClosed F → ∀ c : ℝ, (∀ᶠ n in atTop, c ≤ (π n).real F) →
        c ≤ ν.real F := by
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
    hmarg continuous_snd Q inferInstance h2, fun F hF c hc => ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF)
  refine le_limsup_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [Nat.hyperfilter_le_atTop hc] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hn

end limit

section repair
variable {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]

/-- Two finite measures on `E × V` with the same first marginal have a conditionally independent
coupling given the first coordinate. -/
lemma exists_condIndep_coupling [StandardBorelSpace V] [Nonempty V] (α β : Measure (E × V))
    [IsFiniteMeasure α] [IsFiniteMeasure β] (h : α.fst = β.fst) :
    ∃ τ : Measure (E × V × V), τ.map (fun z => (z.1, z.2.1)) = α ∧
      τ.map (fun z => (z.1, z.2.2)) = β ∧ τ Set.univ = α Set.univ := by
  have m1 : Measurable fun z : E × V × V => (z.1, z.2.1) := by fun_prop
  have m2 : Measurable fun z : E × V × V => (z.1, z.2.2) := by fun_prop
  let τ : Measure (E × V × V) := α.fst ⊗ₘ (α.condKernel ×ₖ β.condKernel)
  have e1 : τ.map (fun z => (z.1, z.2.1)) = α := by
    conv_rhs => rw [← α.disintegrate α.condKernel]
    ext A hA
    rw [Measure.map_apply m1 hA, Measure.compProd_apply (m1 hA), Measure.compProd_apply hA]
    refine lintegral_congr fun x => ?_
    rw [Kernel.prod_apply]
    have : Prod.mk x ⁻¹' ((fun z : E × V × V => (z.1, z.2.1)) ⁻¹' A) =
        (Prod.mk x ⁻¹' A) ×ˢ (Set.univ : Set V) := by ext z; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  have e2 : τ.map (fun z => (z.1, z.2.2)) = β := by
    conv_rhs => rw [← β.disintegrate β.condKernel]
    ext A hA
    rw [Measure.map_apply m2 hA, Measure.compProd_apply (m2 hA), Measure.compProd_apply hA, h]
    refine lintegral_congr fun x => ?_
    rw [Kernel.prod_apply]
    have : Prod.mk x ⁻¹' ((fun z : E × V × V => (z.1, z.2.2)) ⁻¹' A) =
        (Set.univ : Set V) ×ˢ (Prod.mk x ⁻¹' A) := by ext z; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  refine ⟨τ, e1, e2, ?_⟩
  conv_rhs => rw [← e1]
  rw [Measure.map_apply m1 MeasurableSet.univ, Set.preimage_univ]

/-- Replace a coupling on the event that the first coordinates differ. -/
lemma repair_coupling [StandardBorelSpace V] [Nonempty V] (P Q : Measure (E × V))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P.fst = Q.fst)
    (π : Measure ((E × V) × (E × V))) [IsProbabilityMeasure π] (h1 : π.map Prod.fst = P)
    (h2 : π.map Prod.snd = Q) {G : Set ((E × V) × (E × V))} (hG : MeasurableSet G)
    (hGe : ∀ z ∈ G, z.1.1 = z.2.1) {F : Set (E × V × V)} (hF : MeasurableSet F)
    (hGF : ∀ z ∈ G, (z.1.1, z.1.2, z.2.2) ∉ F) :
    ∃ ν : Measure (E × V × V), IsProbabilityMeasure ν ∧ ν.map (fun z => (z.1, z.2.1)) = P ∧
      ν.map (fun z => (z.1, z.2.2)) = Q ∧ ν F ≤ π Gᶜ := by
  have m1 : Measurable fun z : E × V × V => (z.1, z.2.1) := by fun_prop
  have m2 : Measurable fun z : E × V × V => (z.1, z.2.2) := by fun_prop
  let j : (E × V) × (E × V) → E × V × V := fun z => (z.1.1, z.1.2, z.2.2)
  have hj : Measurable j := by fun_prop
  let g := π.restrict G
  let b := π.restrict Gᶜ
  have hgb : g + b = π := Measure.restrict_add_restrict_compl hG
  have hP : g.map Prod.fst + b.map Prod.fst = P := by
    rw [← Measure.map_add _ _ measurable_fst, hgb, h1]
  have hQ : g.map Prod.snd + b.map Prod.snd = Q := by
    rw [← Measure.map_add _ _ measurable_snd, hgb, h2]
  have hg : (g.map Prod.fst).fst = (g.map Prod.snd).fst := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map measurable_fst measurable_snd]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hG] with z hz using hGe z hz
  have hb : (b.map Prod.fst).fst = (b.map Prod.snd).fst := by
    have h3 := hPQ
    rw [← hP, ← hQ, Measure.fst_add, Measure.fst_add, hg] at h3
    ext A hA
    have h4 := congrArg (fun M : Measure E => M A) h3
    simp only [Measure.add_apply] at h4
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 h4
  obtain ⟨τ, t1, t2, t3⟩ := exists_condIndep_coupling _ _ hb
  have k1 : (g.map j).map (fun z => (z.1, z.2.1)) = g.map Prod.fst := by
    rw [Measure.map_map m1 hj]; rfl
  have k2 : (g.map j).map (fun z => (z.1, z.2.2)) = g.map Prod.snd := by
    rw [Measure.map_map m2 hj]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hG] with z hz
    exact Prod.ext (hGe z hz) rfl
  have e1 : (g.map j + τ).map (fun z => (z.1, z.2.1)) = P := by
    rw [Measure.map_add _ _ m1, k1, t1, hP]
  refine ⟨g.map j + τ, ⟨?_⟩, e1, by rw [Measure.map_add _ _ m2, k2, t2, hQ], ?_⟩
  · have := congrArg (fun M : Measure (E × V) => M Set.univ) e1
    simpa [Measure.map_apply m1 MeasurableSet.univ] using this
  · have z1 : g.map j F = 0 := by
      rw [Measure.map_apply hj hF, Measure.restrict_apply (hj hF)]
      convert measure_empty (μ := π)
      exact Set.eq_empty_of_forall_notMem fun z hz => hGF z hz.2 hz.1
    calc _ = τ F := by rw [Measure.add_apply, z1, zero_add]
      _ ≤ τ Set.univ := measure_mono (Set.subset_univ _)
      _ = π Gᶜ := by
          rw [t3, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]

end repair

/-- Strassen's theorem for the metric pulled back by a homeomorphism. -/
lemma strassen_homeomorph {S T : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] (e : T ≃ₜ S) (P Q : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hPQ : ∀ A B : Set T, MeasurableSet A → MeasurableSet B →
      (∀ z w, z ∈ A → dist (e z) (e w) < ε → w ∈ B) → P.real A ≤ Q.real B + ε') :
    ∃ π : Measure (T × T), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      π.real {z | ε < dist (e z.1) (e z.2)} ≤ ε' := by
  have hf : Measurable e := e.continuous.measurable
  have hg : Measurable e.symm := e.symm.continuous.measurable
  have hmap : ∀ M : Measure T, (M.map e).map e.symm = M := fun M => by
    rw [Measure.map_map hg hf, Homeomorph.symm_comp_self, Measure.map_id]
  haveI : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (Q.map e) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hS : ∀ A : Set S, MeasurableSet A →
      (P.map e).real A ≤ (Q.map e).real (Metric.cthickening ε A) + ε' := fun A hA => by
    have hT : MeasurableSet (Metric.cthickening ε A) := Metric.isClosed_cthickening.measurableSet
    rw [map_measureReal_apply hf hA, map_measureReal_apply hf hT]
    refine hPQ _ _ (hf hA) (hf hT) fun z w hz hzw => ?_
    exact Metric.thickening_subset_cthickening _ _
      (Metric.mem_thickening_iff.2 ⟨e z, hz, by rwa [dist_comm]⟩)
  obtain ⟨π, hπ, h1, h2, h3⟩ := strassen (P.map e) (Q.map e) hε hε' hS
  have hgg : Measurable (Prod.map e.symm e.symm) := hg.prodMap hg
  refine ⟨π.map (Prod.map e.symm e.symm), Measure.isProbabilityMeasure_map hgg.aemeasurable,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hgg]
    exact (Measure.map_map hg measurable_fst).symm.trans (by rw [h1, hmap])
  · rw [Measure.map_map measurable_snd hgg]
    exact (Measure.map_map hg measurable_snd).symm.trans (by rw [h2, hmap])
  · refine le_trans (le_of_eq ?_) h3
    have hm : MeasurableSet {z : T × T | ε < dist (e z.1) (e z.2)} :=
      measurableSet_lt measurable_const ((hf.comp measurable_fst).dist (hf.comp measurable_snd))
    rw [map_measureReal_apply hgg hm]
    refine congrArg π.real ?_
    ext z
    change ε < dist (e (e.symm z.1)) (e (e.symm z.2)) ↔ _
    rw [e.apply_symm_apply, e.apply_symm_apply]; rfl

section conditional
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace V] [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V]
    [BorelSpace V]

/-- The event that the first coordinates are within `r` and the second within `ε`. -/
def closeSet (E V : Type*) [Dist E] [Dist V] (r ε : ℝ) : Set ((E × V) × (E × V)) :=
  {z | dist z.1.1 z.2.1 ≤ r ∧ dist z.1.2 z.2.2 ≤ ε}

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V]
  [BorelSpace V] in
lemma isClosed_closeSet (r ε : ℝ) : IsClosed (closeSet E V r ε) := by
  have h1 : Continuous fun z : (E × V) × (E × V) => dist z.1.1 z.2.1 := by fun_prop
  have h2 : Continuous fun z : (E × V) × (E × V) => dist z.1.2 z.2.2 := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- Strassen's theorem after stretching the first coordinate by a factor `c`. -/
lemma strassen_stretched (P Q : Measure (E × V)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hPQ : ∀ A B : Set (E × V), MeasurableSet A → MeasurableSet B →
      (∀ x s t, (x, s) ∈ A → dist s t < ε → (x, t) ∈ B) → P.real A ≤ Q.real B + ε')
    {c : ℝ} (hc : 0 < c) :
    ∃ π : Measure ((E × V) × (E × V)), IsProbabilityMeasure π ∧
      π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧ 1 - ε' ≤ π.real (closeSet E V (ε / c) ε) := by
  let e : (E × V) ≃ₜ (E × V) := (Homeomorph.smulOfNeZero c hc.ne').prodCongr (Homeomorph.refl V)
  have hd : ∀ z w, dist (e z) (e w) = max (c * dist z.1 w.1) (dist z.2 w.2) := fun z w => by
    rw [Prod.dist_eq]
    change max (dist (c • z.1) (c • w.1)) (dist z.2 w.2) = _
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
  obtain ⟨π, hπ, h1, h2, h3⟩ := strassen_homeomorph e P Q hε hε' fun A B hA hB h =>
    hPQ A B hA hB fun x s t hx hst => h _ _ hx (by
      rw [hd]; exact max_lt (by simpa using hε) hst)
  refine ⟨π, hπ, h1, h2, ?_⟩
  have h5 := probReal_compl_eq_one_sub (μ := π) (isClosed_closeSet (E := E) (V := V)
    (ε / c) ε).measurableSet
  have h6 : π.real (closeSet E V (ε / c) ε)ᶜ ≤ π.real {z | ε < dist (e z.1) (e z.2)} := by
    refine measureReal_mono fun z hz => ?_
    by_contra h
    rw [Set.mem_setOf_eq, not_lt, hd, max_le_iff] at h
    exact hz ⟨(le_div_iff₀' hc).2 h.1, h.2⟩
  linarith

/-- Conditional version of Strassen's theorem. The set `B` contains every fibrewise
`ε`-enlargement of `A`. -/
theorem strassen_conditional [Nonempty V] (P Q : Measure (E × V)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfst : P.fst = Q.fst) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hPQ : ∀ A B : Set (E × V), MeasurableSet A → MeasurableSet B →
      (∀ x s t, (x, s) ∈ A → dist s t < ε → (x, t) ∈ B) → P.real A ≤ Q.real B + ε') :
    ∃ ν : Measure (E × V × V), IsProbabilityMeasure ν ∧ ν.map (fun z => (z.1, z.2.1)) = P ∧
      ν.map (fun z => (z.1, z.2.2)) = Q ∧ ν.real {z | ε < dist z.2.1 z.2.2} ≤ ε' := by
  have hN : ∀ N : ℕ, (0 : ℝ) < (N : ℝ) + 1 := fun N => by positivity
  choose π hπ h1 h2 h3 using fun N : ℕ => strassen_stretched P Q hε hε' hPQ (hN N)
  obtain ⟨ν, hν, n1, n2, n3⟩ := coupling_limit P Q π hπ h1 h2
  let G : ℕ → Set ((E × V) × (E × V)) := fun j =>
    closeSet E V (ε / ((j : ℝ) + 1)) ε
  have hGc : ∀ j, IsClosed (G j) := fun j => isClosed_closeSet _ _
  have hGa : Antitone G := fun i j hij z hz => by
    refine ⟨hz.1.trans ?_, hz.2⟩
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have := hN i
    gcongr
  have hGν : ∀ j, 1 - ε' ≤ ν.real (G j) := fun j => n3 _ (hGc j) _ <| by
    filter_upwards [eventually_ge_atTop j] with N hNj
    exact (h3 N).trans (measureReal_mono (hGa hNj))
  have hGm : MeasurableSet (⋂ j, G j) := MeasurableSet.iInter fun j => (hGc j).measurableSet
  have hGi : 1 - ε' ≤ ν.real (⋂ j, G j) := by
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (fun j => (hGc j).measurableSet.nullMeasurableSet) hGa ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht) hGν
  have hGe : ∀ z ∈ ⋂ j, G j, z.1.1 = z.2.1 := fun z hz => by
    refine dist_le_zero.1 (ge_of_tendsto' (x := atTop) (f := fun j : ℕ => ε / ((j : ℝ) + 1)) ?_
      fun j => (Set.mem_iInter.1 hz j).1)
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  have hF : MeasurableSet {z : E × V × V | ε < dist z.2.1 z.2.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  obtain ⟨ν', p, r1, r2, r3⟩ := repair_coupling P Q hfst ν n1 n2 hGm hGe hF
    fun z hz => not_lt.2 (Set.mem_iInter.1 hz 0).2
  refine ⟨ν', p, r1, r2, ?_⟩
  have h5 := probReal_compl_eq_one_sub (μ := ν) hGm
  have h6 : ν'.real {z | ε < dist z.2.1 z.2.2} ≤ ν.real (⋂ j, G j)ᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) r3
  linarith

end conditional

end HigherOrderYurinskii
