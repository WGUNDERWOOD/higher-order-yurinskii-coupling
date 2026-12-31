import Mathlib

/-! A finite version of Strassen's theorem, deduced from Hall's marriage theorem. -/

open scoped BigOperators

namespace HigherOrderYurinskii

section
variable {ι : Type*} [Fintype ι]

/-- Integer version: `a i` units at each source, `b j` at each sink, and `D` spare sinks. -/
lemma integer_transport (a b : ι → ℕ) (D : ℕ) (R : ι → ι → Prop) [DecidableRel R]
    (h : ∀ I : Finset ι, ∑ i ∈ I, a i ≤ (∑ j with ∃ i ∈ I, R i j, b j) + D) :
    ∃ c : ι → ι → ℕ, (∀ i, ∑ j, c i j ≤ a i) ∧ (∀ j, ∑ i, c i j ≤ b j) ∧
      (∀ i j, c i j ≠ 0 → R i j) ∧ ∑ i, a i ≤ (∑ i, ∑ j, c i j) + D := by
  classical
  let r : (Σ i, Fin (a i)) → (Σ j, Fin (b j)) ⊕ Fin D → Prop := fun u v => Sum.elim (fun w => R u.1 w.1) (fun _ => True) v
  have hall : ∀ A : Finset (Σ i, Fin (a i)), A.card ≤ (Finset.univ.filter fun v => ∃ u ∈ A, r u v).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · simp
    set I := A.image Sigma.fst with hI
    have h1 : A.card ≤ ∑ i ∈ I, a i := by
      calc A.card ≤ (I.sigma fun i => (Finset.univ : Finset (Fin (a i)))).card :=
            Finset.card_le_card fun u hu => by
              simp only [Finset.mem_sigma, Finset.mem_univ, and_true]
              exact Finset.mem_image_of_mem _ hu
        _ = _ := by simp
    refine h1.trans ((h I).trans ?_)
    have h2 : ((Finset.univ.filter fun j => ∃ i ∈ I, R i j).sigma
        fun j => (Finset.univ : Finset (Fin (b j)))).disjSum (Finset.univ : Finset (Fin D)) ⊆
        Finset.univ.filter fun v => ∃ u ∈ A, r u v := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases v with w | w
      · simp only [Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true] at hv
        obtain ⟨i, hi, hR⟩ := hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
        exact ⟨u, hu, hR⟩
      · exact ⟨u0, hu0, trivial⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card h2)
    rw [Finset.card_disjSum, Finset.card_sigma]
    simp
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).1 hall
  let g : (Σ i, Fin (a i)) → Option ι := fun u => Sum.elim (fun w => some w.1) (fun _ => none) (f u)
  let c : ι → ι → ℕ := fun i j => ∑ u : (Σ i, Fin (a i)), if u.1 = i ∧ g u = some j then 1 else 0
  have hcardU : ∀ i, (∑ u : (Σ i, Fin (a i)), if u.1 = i then 1 else 0) = a i := fun i => by
    rw [Fintype.sum_sigma]
    calc _ = ∑ x, if x = i then a x else 0 :=
          Finset.sum_congr rfl fun x _ => by by_cases hx : x = i <;> simp [hx]
      _ = a i := by simp
  have hrow : ∀ i, ∑ j, c i j = ∑ u : (Σ i, Fin (a i)), if u.1 = i ∧ g u ≠ none then 1 else 0 := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u.1 = i
    · cases hg : g u <;> simp [hu]
    · simp [hu]
  refine ⟨c, fun i => ?_, fun j => ?_, fun i j hc => ?_, ?_⟩
  · rw [hrow, ← hcardU i]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs <;> simp_all
  · rw [Finset.sum_comm]
    calc ∑ u : (Σ i, Fin (a i)), ∑ i, (if u.1 = i ∧ g u = some j then 1 else 0)
        = ∑ u : (Σ i, Fin (a i)), if g u = some j then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : g u = some j <;> simp [hu]
      _ = (Finset.univ.filter fun u => g u = some j).card := by simp
      _ ≤ ((Finset.univ : Finset (Fin (b j))).image
            fun w => (Sum.inl ⟨j, w⟩ : (Σ j, Fin (b j)) ⊕ Fin D)).card := by
          refine Finset.card_le_card_of_injOn f (fun u hu => ?_) hf.injOn
          have hu' : g u = some j := by simpa using hu
          simp only [g] at hu'
          rcases hfu : f u with ⟨j', w⟩ | w
          · rw [hfu] at hu'
            simp only [Sum.elim_inl, Option.some.injEq] at hu'
            subst hu'
            simp
          · rw [hfu] at hu'; simp at hu'
      _ ≤ b j := Finset.card_image_le.trans (by simp)
  · obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hu' : u.1 = i ∧ g u = some j := by by_contra h'; simp [h'] at hu
    obtain ⟨rfl, hg⟩ := hu'
    have h3 := hr u
    simp only [g] at hg
    rcases hfu : f u with ⟨j', w⟩ | w
    · rw [hfu] at hg h3
      simp only [Sum.elim_inl, Option.some.injEq] at hg
      subst hg
      exact h3
    · rw [hfu] at hg; simp at hg
  · simp_rw [hrow]
    rw [Finset.sum_comm]
    have h4 : ∀ u : (Σ i, Fin (a i)), (∑ i, if u.1 = i ∧ g u ≠ none then 1 else 0) =
        if g u ≠ none then 1 else 0 := fun u => by
      by_cases hu : g u = none <;> simp [hu]
    simp_rw [h4]
    have h5 : (∑ u : (Σ i, Fin (a i)), if g u ≠ none then 1 else 0) + (∑ u : (Σ i, Fin (a i)), if g u = none then 1 else 0) =
        ∑ i, a i := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ _u : (Σ i, Fin (a i)), 1 := Finset.sum_congr rfl fun u _ => by
            by_cases hu : g u = none <;> simp [hu]
        _ = _ := by simp
    have h6 : (∑ u : (Σ i, Fin (a i)), if g u = none then 1 else 0) ≤ D := by
      calc _ = (Finset.univ.filter fun u => g u = none).card := by simp
        _ ≤ ((Finset.univ : Finset (Fin D)).image fun w => (Sum.inr w : (Σ j, Fin (b j)) ⊕ Fin D)).card := by
            refine Finset.card_le_card_of_injOn f (fun u hu => ?_) hf.injOn
            have hu' : g u = none := by simpa using hu
            simp only [g] at hu'
            rcases hfu : f u with w | w
            · rw [hfu] at hu'; simp at hu'
            · simp
        _ ≤ D := Finset.card_image_le.trans (by simp)
    omega

/-- Finite Strassen theorem, up to an arbitrarily small error `δ`. -/
lemma finite_strassen {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) (R : ι → ι → Prop) [DecidableRel R] {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : ∀ I : Finset ι, ∑ i ∈ I, p i ≤
      (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R i j), q j) + ε) :
    ∃ π : ι → ι → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧ (∀ j, ∑ i, π i j = q j) ∧
      ∑ i, ∑ j, (if R i j then 0 else π i j) ≤ ε + δ := by
  classical
  set N := Fintype.card ι with hN
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * N + 1 : ℝ) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hnδ : (2 * N + 1 : ℝ) ≤ n * δ := by
    rw [div_lt_iff₀ hδ] at hn; exact hn.le
  let a : ι → ℕ := fun i => ⌊n * p i⌋₊
  let b : ι → ℕ := fun j => ⌊n * q j⌋₊
  let D : ℕ := ⌈n * ε⌉₊ + N
  have ha : ∀ i, (a i : ℝ) ≤ n * p i := fun i => Nat.floor_le (mul_nonneg hn0.le (hp i))
  have ha' : ∀ i, n * p i ≤ a i + 1 := fun i => (Nat.lt_floor_add_one _).le
  have hb : ∀ j, (b j : ℝ) ≤ n * q j := fun j => Nat.floor_le (mul_nonneg hn0.le (hq j))
  have hb' : ∀ j, n * q j ≤ b j + 1 := fun j => (Nat.lt_floor_add_one _).le
  have hD : (D : ℝ) ≤ n * ε + 1 + N := by
    have := (Nat.ceil_lt_add_one (mul_nonneg hn0.le hε)).le
    simp only [D]; push_cast; linarith
  have hcard : ∀ J : Finset ι, (J.card : ℝ) ≤ N := fun J => by
    exact_mod_cast Finset.card_le_univ J
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := integer_transport a b D R fun I => by
    set J := Finset.univ.filter (fun j => ∃ i ∈ I, R i j)
    have h1 : ∑ i ∈ I, (a i : ℝ) ≤ n * ∑ i ∈ I, p i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => ha i
    have h2 : n * ∑ j ∈ J, q j ≤ ∑ j ∈ J, (b j : ℝ) + N := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ j ∈ J, ((b j : ℝ) + 1) := Finset.sum_le_sum fun j _ => hb' j
        _ = ∑ j ∈ J, (b j : ℝ) + J.card := by simp [Finset.sum_add_distrib]
        _ ≤ _ := by gcongr; exact_mod_cast hcard J
    have h3 := mul_le_mul_of_nonneg_left (h I) hn0.le
    have h4 : n * ε ≤ ⌈n * ε⌉₊ := Nat.le_ceil _
    have h5 : (∑ i ∈ I, (a i : ℝ)) ≤ ∑ j ∈ J, (b j : ℝ) + D := by
      simp only [D]; push_cast; rw [mul_add] at h3; linarith
    exact_mod_cast h5
  let m : ι → ι → ℝ := fun i j => c i j / n
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j => by positivity
  let x : ι → ℝ := fun i => p i - ∑ j, m i j
  let y : ι → ℝ := fun j => q j - ∑ i, m i j
  have hx : ∀ i, 0 ≤ x i := fun i => by
    have h1 : (∑ j, (c i j : ℝ)) ≤ a i := by exact_mod_cast hc1 i
    have : ∑ j, m i j ≤ p i := by
      simp only [m]
      rw [← Finset.sum_div, div_le_iff₀' hn0]
      exact h1.trans (ha i)
    exact sub_nonneg.2 this
  have hy : ∀ j, 0 ≤ y j := fun j => by
    have h1 : (∑ i, (c i j : ℝ)) ≤ b j := by exact_mod_cast hc2 j
    have : ∑ i, m i j ≤ q j := by
      simp only [m]
      rw [← Finset.sum_div, div_le_iff₀' hn0]
      exact h1.trans (hb j)
    exact sub_nonneg.2 this
  set r := 1 - ∑ i, ∑ j, m i j with hr
  have hxr : ∑ i, x i = r := by simp only [x, Finset.sum_sub_distrib, hp1, hr]
  have hyr : ∑ j, y j = r := by
    simp only [y, Finset.sum_sub_distrib, hq1, hr]; rw [Finset.sum_comm]
  have hr0 : 0 ≤ r := hxr ▸ Finset.sum_nonneg fun i _ => hx i
  have hrδ : r ≤ ε + δ := by
    have h1 : (∑ i, (a i : ℝ)) ≤ (∑ i, ∑ j, (c i j : ℝ)) + D := by exact_mod_cast hc4
    have h2 : (n : ℝ) ≤ ∑ i, (a i : ℝ) + N := by
      calc (n : ℝ) = ∑ i, n * p i := by rw [← Finset.mul_sum, hp1, mul_one]
        _ ≤ ∑ i, ((a i : ℝ) + 1) := Finset.sum_le_sum fun i _ => ha' i
        _ = _ := by simp [Finset.sum_add_distrib, hN]
    have h3 : n * r = n - ∑ i, ∑ j, (c i j : ℝ) := by
      simp only [hr, m, ← Finset.sum_div]; field_simp
    refine le_of_mul_le_mul_left ?_ hn0
    rw [h3, mul_add]; linarith
  have hx0 : r = 0 → ∀ i, x i = 0 := fun h0 i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 (hxr.trans h0) i (Finset.mem_univ i)
  have hy0 : r = 0 → ∀ j, y j = 0 := fun h0 j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 (hyr.trans h0) j (Finset.mem_univ j)
  have hxs : ∀ i, ∑ j, x i * y j / r = x i := fun i => by
    rw [← Finset.sum_div, ← Finset.mul_sum, hyr]
    by_cases h0 : r = 0
    · simp [hx0 h0 i]
    · field_simp
  have hys : ∀ j, ∑ i, x i * y j / r = y j := fun j => by
    rw [← Finset.sum_div, ← Finset.sum_mul, hxr]
    by_cases h0 : r = 0
    · simp [hy0 h0 j]
    · field_simp
  have hxy : ∀ i j, 0 ≤ x i * y j / r := fun i j =>
    div_nonneg (mul_nonneg (hx i) (hy j)) hr0
  refine ⟨fun i j => m i j + x i * y j / r, fun i j => add_nonneg (hm0 i j) (hxy i j),
    fun i => ?_, fun j => ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hxs]; simp [x]
  · rw [Finset.sum_add_distrib, hys]; simp [y]
  · refine le_trans ?_ hrδ
    calc _ ≤ ∑ i, ∑ j, x i * y j / r := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with hR
          · exact hxy i j
          · have : c i j = 0 := by by_contra h0; exact hR (hc3 i j h0)
            simp [m, this]
      _ = r := by simp_rw [hxs]; exact hxr

end

end HigherOrderYurinskii
