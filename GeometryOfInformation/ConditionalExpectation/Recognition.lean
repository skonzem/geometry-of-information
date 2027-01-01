module
public import GeometryOfInformation.ConditionalExpectation.Positive

/-! # Recognizing conditional expectation from event prediction errors -/

public noncomputable section

namespace GeometryOfInformation.ConditionalExpectation

open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]

/-- The indicator of a measurable event as an element of L². -/
@[expose] def eventIndicator (s : Set Ω) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) 1

/-- The orthogonal projection of an event indicator onto `V`. -/
@[expose] def projectedIndicator (s : Set Ω) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  V.starProjection (eventIndicator μ s hs)

/-- The function `p - p²` for the projected indicator `p`. It may take negative values. -/
@[expose] def eventVariance (s : Set Ω) (hs : MeasurableSet s) (x : Ω) : ℝ :=
  projectedIndicator μ V s hs x - projectedIndicator μ V s hs x ^ 2

/-- Squared L² distance from the indicator to its projection. -/
@[expose] def squaredError (s : Set Ω) (hs : MeasurableSet s) : ℝ :=
  ‖eventIndicator μ s hs - projectedIndicator μ V s hs‖ ^ 2

/-- The subspace `V` consists of all L² functions measurable for some sub-σ-algebra. -/
@[expose] def IsConditional : Prop :=
  ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ V = @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ

private theorem error_pair (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : Disjoint s t) :
    squaredError μ V (s ∪ t) (hs.union ht) ≤ squaredError μ V s hs + squaredError μ V t ht ↔
      0 ≤ ⟪eventIndicator μ s hs, projectedIndicator μ V t ht⟫ := by
  have add : eventIndicator μ (s ∪ t) (hs.union ht) =
      eventIndicator μ s hs + eventIndicator μ t ht :=
    indicatorConstLp_disjoint_union hs ht (measure_ne_top μ s) (measure_ne_top μ t) h 1
  have orth : ⟪eventIndicator μ s hs, eventIndicator μ t ht⟫ = 0 := by
    unfold eventIndicator
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      Set.disjoint_iff_inter_eq_empty.mp h]
    simp
  unfold squaredError projectedIndicator
  rw [add, map_add, add_sub_add_comm, norm_add_sq_real, inner_sub_right,
    V.starProjection_inner_eq_zero _ _ (V.starProjection_apply_mem _), sub_zero,
    inner_sub_left, orth, inner_starProjection_left_eq_right]
  constructor <;> intro hle <;> linarith

private theorem event_split (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    eventIndicator μ s hs =
      eventIndicator μ (s \ t) (hs.diff ht) + eventIndicator μ (s ∩ t) (hs.inter ht) := by
  unfold eventIndicator
  rw [← indicatorConstLp_disjoint_union _ _ _ _ Set.disjoint_sdiff_inter]
  congr 1
  exact (Set.sdiff_union_inter s t).symm

/-- Squared prediction error is subadditive on disjoint events exactly when the
projection is conditional expectation. -/
theorem isConditional_iff_subadditive (one : Lp.const 2 μ 1 ∈ V) :
    IsConditional μ V ↔ ∀ s t hs ht, Disjoint s t →
      squaredError μ V (s ∪ t) (hs.union ht) ≤ squaredError μ V s hs + squaredError μ V t ht := by
  unfold IsConditional
  rw [exists_lpMeas_iff_nonneg_indicators V one]
  constructor
  · intro pos s t hs ht h
    apply (error_pair μ V s t hs ht h).mpr
    unfold eventIndicator
    rw [L2.inner_indicatorConstLp_one]
    exact integral_nonneg_of_ae (ae_restrict_of_ae ((Lp.coeFn_nonneg _).mpr (pos t ht)))
  · intro subadd t ht
    have disj : ∀ s t hs ht, Disjoint s t →
        0 ≤ ⟪eventIndicator μ s hs, projectedIndicator μ V t ht⟫ :=
      fun s t hs ht h => (error_pair μ V s t hs ht h).mp (subadd s t hs ht h)
    apply (Lp.coeFn_nonneg _).mp
    apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp _).integrable (by norm_num))
    intro s hs _
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s)]
    change 0 ≤ ⟪eventIndicator μ s hs, projectedIndicator μ V t ht⟫
    -- Split off two disjoint pairs. The common part contributes a squared norm.
    rw [event_split μ s t hs ht, inner_add_left]
    refine add_nonneg (disj _ _ _ _ Set.disjoint_sdiff_left) ?_
    unfold projectedIndicator
    rw [event_split μ t s ht hs, map_add, inner_add_right]
    refine add_nonneg (disj _ _ _ _ (Set.disjoint_sdiff_left.symm.mono_left
      Set.inter_subset_left)) ?_
    have e : eventIndicator μ (t ∩ s) (ht.inter hs) = eventIndicator μ (s ∩ t) (hs.inter ht) := by
      congr 1
      exact Set.inter_comm _ _
    rw [e, ← inner_starProjection_left_eq_right]
    let z := eventIndicator μ (s ∩ t) (hs.inter ht)
    have eq := V.starProjection_inner_eq_zero z _ (V.starProjection_apply_mem z)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at eq
    rw [real_inner_comm, sub_eq_zero.mp eq]
    exact sq_nonneg _

private theorem projected_split {s t u : Set Ω} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hu : MeasurableSet u) (hd : Disjoint s t) (he : s ∪ t = u) :
    ∀ᵐ x ∂μ, projectedIndicator μ V u hu x =
      projectedIndicator μ V s hs x + projectedIndicator μ V t ht x := by
  subst u
  unfold projectedIndicator eventIndicator
  rw [indicatorConstLp_disjoint_union hs ht (measure_ne_top μ s) (measure_ne_top μ t)
    hd (1 : ℝ), map_add]
  exact Lp.coeFn_add _ _

/-- Closure under event variances gives products even for overlapping events.
Twice the product is the sum of the squared projections of the union and
intersection minus the two squared projections of the differences. -/
theorem projected_mul_of_variance
    (hv : ∀ s hs, ∃ v : Lp ℝ 2 μ, v ∈ V ∧ (v : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∃ v : Lp ℝ 2 μ, v ∈ V ∧ (v : Ω → ℝ) =ᵐ[μ]
      fun x => projectedIndicator μ V s hs x * projectedIndicator μ V t ht x := by
  have sq (a : Set Ω) (ha : MeasurableSet a) :
      Represents V (fun x => projectedIndicator μ V a ha x ^ 2) := by
    have hp : Represents V (projectedIndicator μ V a ha) :=
      ⟨_, V.starProjection_apply_mem (eventIndicator μ a ha), Filter.EventuallyEq.rfl⟩
    apply (hp.sub (show Represents V (eventVariance μ V a ha) from hv a ha)).congr
    filter_upwards with x
    exact sub_sub_cancel _ _
  have h := ((sq _ (hs.union ht)).sub (sq _ (hs.diff ht))).sub
    ((sq _ (ht.diff hs)).sub (sq _ (hs.inter ht)))
  apply (h.scale (1 / 2)).congr
  filter_upwards [
    projected_split μ V (hs.diff ht) ht (hs.union ht) Set.disjoint_sdiff_left
      Set.sdiff_union_self,
    projected_split μ V (hs.diff ht) (hs.inter ht) hs
      (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right) (Set.sdiff_union_inter s t),
    projected_split μ V (ht.diff hs) (hs.inter ht) ht
      (Set.disjoint_sdiff_left.mono_right Set.inter_subset_left)
      (by rw [Set.inter_comm, Set.sdiff_union_inter])] with x hu ha hb
  rw [hu, ha, hb]
  ring

private def restricted {s : Set Ω} (hs : MeasurableSet s) (u : Lp ℝ 2 μ) :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp _

omit [IsProbabilityMeasure μ] in
private theorem restricted_inner {s : Set Ω} (hs : MeasurableSet s) (u v : Lp ℝ 2 μ) :
    ⟪restricted μ hs u, v⟫ = ∫ x in s, u x * v x ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp u).indicator hs.nullMeasurableSet).coeFn_toLp] with x h
  unfold restricted
  rw [h, Real.inner_apply]
  by_cases hx : x ∈ s <;> simp [hx]

private theorem transport {s : Set Ω} (hs : MeasurableSet s) (u v w : Lp ℝ 2 μ)
    (hw : w ∈ V) (h : ⇑w =ᵐ[μ] fun x => u x * v x) :
    ⟪restricted μ hs u, v⟫ = ⟪projectedIndicator μ V s hs, w⟫ := by
  unfold projectedIndicator eventIndicator
  rw [restricted_inner, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hw, L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae h.symm)

section ProjectedProducts

variable (hp : ∀ (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t),
    ∃ v : Lp ℝ 2 μ, v ∈ V ∧ (v : Ω → ℝ) =ᵐ[μ]
      fun x => projectedIndicator μ V s hs x * projectedIndicator μ V t ht x)
include hp

private theorem exchange (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    V.starProjection (restricted μ hs (projectedIndicator μ V t ht)) =
    V.starProjection (restricted μ ht (projectedIndicator μ V s hs)) := by
  apply Lp.ext
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable (by norm_num))
  intro c hc _
  obtain ⟨u, hu, eu⟩ := hp t c ht hc
  obtain ⟨v, hv, ev⟩ := hp s c hs hc
  rw [← L2.inner_indicatorConstLp_one hc (measure_ne_top μ c),
      ← L2.inner_indicatorConstLp_one hc (measure_ne_top μ c),
      ← inner_starProjection_left_eq_right, ← inner_starProjection_left_eq_right]
  change ⟪projectedIndicator μ V c hc, _⟫ = ⟪projectedIndicator μ V c hc, _⟫
  rw [real_inner_comm, real_inner_comm (restricted μ ht _) _,
    transport μ V hs _ _ u hu eu, transport μ V ht _ _ v hv ev, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eu, ev] with x h k
  simp [h, k, mul_comm, mul_left_comm]

/-- If products of projected indicators belong to the range, multiplication by each
projected indicator maps the range into itself and contracts the L² norm. -/
theorem projected_mul_range (s : Set Ω) (hs : MeasurableSet s) (U : Lp ℝ 2 μ) (hu : U ∈ V) :
    ∃ W : Lp ℝ 2 μ, W ∈ V ∧ ‖W‖ ≤ ‖U‖ ∧
      ⇑W =ᵐ[μ] fun x => projectedIndicator μ V s hs x * U x := by
  refine ⟨_, V.starProjection_apply_mem (restricted μ hs U), ?_, ?_⟩
  · refine (V.starProjection.le_of_opNorm_le V.starProjection_norm_le _).trans ?_
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((Lp.memLp U).indicator hs.nullMeasurableSet).coeFn_toLp] with x h
    unfold restricted
    rw [h]
    by_cases hx : x ∈ s <;> simp [hx]
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable_mul (Lp.memLp _))
  intro t ht _
  have e := congrArg (fun z => ⟪z, U⟫) (exchange μ V hp s t hs ht)
  simp only [inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hu,
    restricted_inner] at e
  rw [← L2.inner_indicatorConstLp_one ht (measure_ne_top μ t),
    ← inner_starProjection_left_eq_right, real_inner_comm, restricted_inner, ← e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

end ProjectedProducts

omit [V.HasOrthogonalProjection] in
/-- Contractive multiplication on a space containing one bounds the multiplier. -/
theorem multiplier_le_one (one : Lp.const 2 μ 1 ∈ V) (p : Lp ℝ 2 μ)
    (step : ∀ U : Lp ℝ 2 μ, U ∈ V → ∃ W : Lp ℝ 2 μ, W ∈ V ∧ ‖W‖ ≤ ‖U‖ ∧
      ⇑W =ᵐ[μ] fun x => p x * U x) : ∀ᵐ x ∂μ, p x ≤ 1 := by
  have powers (n : ℕ) : ∃ W : Lp ℝ 2 μ, W ∈ V ∧ ‖W‖ ≤ 1 ∧ ⇑W =ᵐ[μ] fun x => p x ^ n := by
    induction n with
    | zero =>
      refine ⟨_, one, ?_, ?_⟩
      · rw [Lp.norm_const _ _ _ (by norm_num)]
        simp
      · simpa [Function.const_def] using Lp.coeFn_const 2 μ (1 : ℝ)
    | succ n ih =>
      obtain ⟨U, hu, bd, e⟩ := ih
      obtain ⟨W, hw, le, f⟩ := step U hu
      refine ⟨W, hw, le.trans bd, ?_⟩
      filter_upwards [e, f] with x a b
      rw [b, a, pow_succ']
  choose W _ bd eq using powers
  -- A subsequence of p^n/n converges almost everywhere to zero.
  let Y (n : ℕ) := (n : ℝ)⁻¹ • W n
  have lim : Tendsto Y atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_nhds_zero_nat
    intro n
    unfold Y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (bd n)
  obtain ⟨ns, mono, ae⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have rep (n : ℕ) : ∀ᵐ x ∂μ, Y n x = (n : ℝ)⁻¹ * p x ^ n := by
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (W n), eq n] with x h e
    simp only [Y, h, Pi.smul_apply, smul_eq_mul, e]
  filter_upwards [ae, ae_all_iff.mpr rep, Lp.coeFn_zero ℝ 2 μ] with x t h z
  rw [z, Pi.zero_apply] at t
  by_contra! bad
  -- Bernoulli's inequality bounds every positive-index term below by p−1.
  have impossible : p x - 1 ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [mono.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
    rw [h, le_inv_mul_iff₀ (by exact_mod_cast hi : (0 : ℝ) < ns i)]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_sub_le_pow (by linarith : -1 ≤ p x) (ns i))
  linarith

private theorem residual_memLp {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (X : Lp ℝ 2 μ)
    (h : ∀ᵐ x ∂μ, X x = 0 ∨ X x = 1) :
    MemLp (((X : Ω → ℝ) - μ[X | m]) ^ 2) 2 μ := by
  have lo : 0 ≤ᵐ[μ] X := by
    filter_upwards [h] with x hx
    rcases hx with hx | hx <;> simp [hx]
  have hi : (X : Ω → ℝ) ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [h] with x hx
    rcases hx with hx | hx <;> simp [hx]
  have upper := condExp_mono (m := m) ((Lp.memLp X).integrable one_le_two)
    (integrable_const _) hi
  rw [condExp_const hm] at upper
  have sm := (Lp.memLp X).aestronglyMeasurable.sub
    (integrable_condExp (m := m) (f := (X : Ω → ℝ)) (μ := μ)).aestronglyMeasurable
  refine MemLp.of_bound (sm.pow 2) 1 ?_
  filter_upwards [lo, hi, condExp_nonneg (m := m) lo, upper] with x hx hy hp hq
  change 0 ≤ X x at hx
  change 0 ≤ (μ[X | m]) x at hp
  simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (show 0 ≤ 1 - (X x - (μ[X | m]) x) by linarith)
    (show 0 ≤ 1 + (X x - (μ[X | m]) x) by linarith)]

/-- The conditional projection of the squared residual of an event is its
conditional variance. The squared residual itself is square-integrable. -/
theorem project_squared_residual (hc : IsConditional μ V) :
    ∀ s hs, ∃ r : Lp ℝ 2 μ,
      (r : Ω → ℝ) =ᵐ[μ] (fun x => (eventIndicator μ s hs x - projectedIndicator μ V s hs x) ^ 2) ∧
      (V.starProjection r : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs := by
  obtain ⟨m, hm, rfl⟩ := hc
  intro s hs
  let X := eventIndicator (mΩ := mΩ) μ s hs
  have binary : ∀ᵐ x ∂μ, X x = 0 ∨ X x = 1 := by
    filter_upwards [show X =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from
      indicatorConstLp_coeFn] with x hx
    by_cases h : x ∈ s <;> simp [hx, h]
  have eq := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at eq
  have hr := residual_memLp (mΩ := mΩ) μ hm X binary
  refine ⟨hr.toLp _, hr.coeFn_toLp.trans ?_, ?_⟩
  · filter_upwards [eq] with x hx
    exact congrArg (fun p => (X x - p) ^ 2) hx.symm
  · refine (hr.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm).trans
      ((ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp hm (Lp.memLp X)).trans ?_)
    have sq : (X : Ω → ℝ) ^ 2 =ᵐ[μ] X := by
      filter_upwards [binary] with x hx
      rcases hx with hx | hx <;> simp [hx]
    filter_upwards [eq, condExp_congr_ae (m := m) sq] with x hx hxx
    exact congrArg₂ (fun p q : ℝ => p - q ^ 2) (hxx.trans hx.symm) hx.symm

/-- Five tests on event indicators characterize conditional expectation for an
orthogonal projection fixing constants. The final test requires a square-integrable
representative of the squared residual. -/
theorem recognition (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (one : Lp.const 2 μ 1 ∈ V) :
    (IsConditional μ V ↔ ∀ s hs, ∀ᵐ x ∂μ, 0 ≤ eventVariance μ V s hs x) ∧
    (IsConditional μ V ↔ ∀ s hs, ∀ᵐ x ∂μ,
      0 ≤ projectedIndicator μ V s hs x ∧ projectedIndicator μ V s hs x ≤ 1) ∧
    (IsConditional μ V ↔ ∀ s hs, ∃ v : Lp ℝ 2 μ,
      v ∈ V ∧ (v : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs) ∧
    (IsConditional μ V ↔ ∀ s t hs ht, Disjoint s t →
      squaredError μ V (s ∪ t) (hs.union ht) ≤ squaredError μ V s hs + squaredError μ V t ht) ∧
    (IsConditional μ V ↔ ∀ s hs, ∃ r : Lp ℝ 2 μ,
      (r : Ω → ℝ) =ᵐ[μ] (fun x => (eventIndicator μ s hs x - projectedIndicator μ V s hs x) ^ 2) ∧
      (V.starProjection r : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs) := by
  have comp (s : Set Ω) (hs : MeasurableSet s) :
      ∀ᵐ x ∂μ, projectedIndicator μ V sᶜ hs.compl x = 1 - projectedIndicator μ V s hs x := by
    have e : eventIndicator μ sᶜ hs.compl = Lp.const 2 μ 1 - eventIndicator μ s hs := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Lp.const 2 μ (1 : ℝ)) (eventIndicator μ s hs),
        Lp.coeFn_const 2 μ (1 : ℝ),
        show ⇑(eventIndicator μ s hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from
          indicatorConstLp_coeFn,
        show ⇑(eventIndicator μ sᶜ hs.compl) =ᵐ[μ] sᶜ.indicator (fun _ => (1 : ℝ)) from
          indicatorConstLp_coeFn] with x h k l n
      rw [h, Pi.sub_apply, k, l, n]
      by_cases hx : x ∈ s <;> simp [hx]
    unfold projectedIndicator
    rw [e, map_sub, starProjection_eq_self_iff.mpr one]
    filter_upwards [Lp.coeFn_sub (Lp.const 2 μ (1 : ℝ)) (V.starProjection (eventIndicator μ s hs)),
      Lp.coeFn_const 2 μ (1 : ℝ)] with x h k
    rw [h, Pi.sub_apply, k]
    rfl
  have pos : IsConditional μ V ↔ ∀ s hs, ∀ᵐ x ∂μ, 0 ≤ projectedIndicator μ V s hs x := by
    unfold IsConditional
    rw [exists_lpMeas_iff_nonneg_indicators V one]
    exact ⟨fun h s hs => (Lp.coeFn_nonneg _).mpr (h s hs),
           fun h s hs => (Lp.coeFn_nonneg _).mp (h s hs)⟩
  have interval : IsConditional μ V ↔ ∀ s hs, ∀ᵐ x ∂μ,
      0 ≤ projectedIndicator μ V s hs x ∧ projectedIndicator μ V s hs x ≤ 1 := by
    rw [pos]
    constructor
    · intro h s hs
      filter_upwards [h s hs, h sᶜ hs.compl, comp s hs] with x a b c
      exact ⟨a, by linarith⟩
    · intro h s hs
      exact (h s hs).mono fun _ e => e.1
  have closure : IsConditional μ V ↔ ∀ s hs, ∃ v : Lp ℝ 2 μ,
      v ∈ V ∧ ⇑v =ᵐ[μ] eventVariance μ V s hs := by
    constructor
    · intro h s hs
      obtain ⟨r, _, e⟩ := project_squared_residual μ V h s hs
      exact ⟨_, V.starProjection_apply_mem r, e⟩
    · intro h
      apply pos.mpr
      intro s hs
      have b := multiplier_le_one μ V one (projectedIndicator μ V sᶜ hs.compl)
        (projected_mul_range μ V (projected_mul_of_variance μ V h) sᶜ hs.compl)
      filter_upwards [b, comp s hs] with x u v
      linarith
  refine ⟨?_, interval, closure, isConditional_iff_subadditive μ V one,
    project_squared_residual μ V, ?_⟩
  · rw [interval]
    constructor
    · intro h s hs
      filter_upwards [h s hs] with x a
      unfold eventVariance
      nlinarith [mul_nonneg a.1 (sub_nonneg.mpr a.2)]
    · intro h s hs
      filter_upwards [h s hs] with x a
      unfold eventVariance at a
      constructor <;> nlinarith [sq_nonneg (projectedIndicator μ V s hs x),
        sq_nonneg (projectedIndicator μ V s hs x - 1)]
  · intro h
    apply closure.mpr
    intro s hs
    obtain ⟨r, _, e⟩ := h s hs
    exact ⟨_, V.starProjection_apply_mem r, e⟩

/-- The range is the L² space of a sub-σ-algebra exactly when the projection
agrees almost surely with conditional expectation on every L² input. -/
theorem isConditional_iff_operator :
    IsConditional μ V ↔ ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ ∀ X : Lp ℝ 2 μ,
      (V.starProjection X : Ω → ℝ) =ᵐ[μ] μ[X | m] := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m, hm, fun X => ?_⟩
    have eq := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
    rw [Lp.toLp_coeFn] at eq
    exact eq
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    ext X
    rw [← starProjection_eq_self_iff, mem_lpMeas_iff_aestronglyMeasurable]
    constructor
    · intro hx
      have e := h X
      rw [hx] at e
      exact ⟨_, stronglyMeasurable_condExp, e⟩
    · intro hx
      exact Lp.ext ((h X).trans (condExp_of_aestronglyMeasurable' hm hx
        ((Lp.memLp X).integrable one_le_two)))

/-- Proposition 1 in operator form. A single sub-σ-algebra must work for
all inputs. The two versions of condition (2) are stated separately. -/
theorem recognition_operator (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (one : Lp.const 2 μ 1 ∈ V) :
    let C := ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ ∀ X : Lp ℝ 2 μ,
      (V.starProjection X : Ω → ℝ) =ᵐ[μ] μ[X | m]
    (C ↔ ∀ s hs, ∀ᵐ x ∂μ, 0 ≤ eventVariance μ V s hs x) ∧
    (C ↔ ∀ s hs, ∀ᵐ x ∂μ,
      0 ≤ projectedIndicator μ V s hs x ∧ projectedIndicator μ V s hs x ≤ 1) ∧
    (C ↔ ∀ s hs, ∃ v : Lp ℝ 2 μ,
      v ∈ V ∧ (v : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs) ∧
    (C ↔ ∀ s t hs ht, Disjoint s t →
      squaredError μ V (s ∪ t) (hs.union ht) ≤ squaredError μ V s hs + squaredError μ V t ht) ∧
    (C ↔ ∀ s hs, ∃ r : Lp ℝ 2 μ,
      (r : Ω → ℝ) =ᵐ[μ] (fun x => (eventIndicator μ s hs x - projectedIndicator μ V s hs x) ^ 2) ∧
      (V.starProjection r : Ω → ℝ) =ᵐ[μ] eventVariance μ V s hs) := by
  dsimp only
  rw [← isConditional_iff_operator]
  exact recognition Ω μ V one

end GeometryOfInformation.ConditionalExpectation
