module
public import GeometryOfInformation.ConditionalExpectation.Lattice

/-! # Nonnegative projections of event indicators -/

public section

namespace GeometryOfInformation.ConditionalExpectation

open MeasureTheory Submodule Filter
open scoped RealInnerProductSpace

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]

private theorem positive_of_events
    (events : ∀ s : Set Ω, ∀ hs : MeasurableSet s,
      0 ≤ V.starProjection (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)))
    (X : Lp ℝ 2 μ) (hx : 0 ≤ X) : 0 ≤ V.starProjection X := by
  apply (Lp.coeFn_nonneg _).mp
  apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp _).integrable (by norm_num))
  intro s hs _
  rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s),
    ← inner_starProjection_left_eq_right, L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr (events s hs), (Lp.coeFn_nonneg _).mpr hx]
    with x hi hp
  rw [Real.inner_apply]
  exact mul_nonneg hi hp

private theorem fixed_of_le (one : Lp.const 2 μ 1 ∈ V)
    (X : Lp ℝ 2 μ) (le : X ≤ V.starProjection X) : X ∈ V := by
  let D := V.starProjection X - X
  have pos : 0 ≤ D := sub_nonneg.mpr le
  have eq : ⟪D, Lp.const 2 μ (1 : ℝ)⟫ = 0 := by
    rw [show D = -(X - V.starProjection X) from (neg_sub _ _).symm, inner_neg_left,
      V.starProjection_inner_eq_zero _ _ one, neg_zero]
  have zero : ∫ x, D x ∂μ = 0 := by
    rw [← eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x h
    rw [h, Real.inner_apply, Function.const_apply, mul_one]
  have dz : D = 0 := by
    apply Lp.ext
    exact ((integral_eq_zero_iff_of_nonneg_ae ((Lp.coeFn_nonneg _).mpr pos)
      ((Lp.memLp D).integrable (by norm_num))).mp zero).trans (Lp.coeFn_zero ..).symm
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp dz)

/-- On a finite measure space an orthogonal projection fixing one is
conditional expectation iff it sends each event indicator to a
nonnegative function. The upper bound follows by complementation. -/
theorem exists_lpMeas_iff_nonneg_indicators (one : Lp.const 2 μ 1 ∈ V) :
    (∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ V = @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) ↔
    ∀ s : Set Ω, ∀ hs : MeasurableSet s,
      0 ≤ V.starProjection (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) := by
  constructor
  · rintro ⟨m, hm, rfl⟩ s hs
    let X := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
    have h : 0 ≤ᵐ[μ] X := by
      filter_upwards [show X =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from
        indicatorConstLp_coeFn] with x hx
      simp [hx, Set.indicator]
      split <;> norm_num
    have eq := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
    rw [Lp.toLp_coeFn] at eq
    exact (Lp.coeFn_nonneg _).mp ((condExp_nonneg (m := m) h).trans eq.symm.le)
  · intro events
    apply (exists_lpMeas_iff_closed_unital_sup V).mpr
    have closed : IsClosed (V : Set (Lp ℝ 2 μ)) := by
      have eq : (V : Set (Lp ℝ 2 μ)) = {X | V.starProjection X = X} :=
        Set.ext fun _ => starProjection_eq_self_iff.symm
      rw [eq]
      exact isClosed_eq V.starProjection.continuous continuous_id
    refine ⟨closed, one, ?_⟩
    intro X hx Y hy
    have mono : Monotone V.starProjection := by
      intro A B hab
      have h := positive_of_events V events (B - A) (sub_nonneg.mpr hab)
      rwa [map_sub, sub_nonneg] at h
    apply fixed_of_le V one
    exact sup_le ((starProjection_eq_self_iff.mpr hx).symm.le.trans (mono le_sup_left))
      ((starProjection_eq_self_iff.mpr hy).symm.le.trans (mono le_sup_right))

/-- A missing square-integrable product forces a negative projected
indicator on a set of positive measure, even in infinite dimension. -/
theorem exists_negative_projection_of_missing_product (one : Lp.const 2 μ 1 ∈ V)
    (X Y : Lp ℝ 2 μ) (hx : X ∈ V) (hy : Y ∈ V)
    (prod : MemLp (fun x => X x * Y x) 2 μ)
    (missing : ¬ Represents V (fun x => X x * Y x)) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s,
      0 < μ {x | V.starProjection (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) x < 0} := by
  by_contra! h
  have pos : ∀ s : Set Ω, ∀ hs : MeasurableSet s,
      0 ≤ V.starProjection (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) := by
    intro s hs
    apply (Lp.coeFn_nonneg _).mp
    rw [EventuallyLE, ae_iff]
    simpa using nonpos_iff_eq_zero.mp (h s hs)
  obtain ⟨m, hm, e⟩ := (exists_lpMeas_iff_nonneg_indicators V one).mpr pos
  apply missing
  refine ⟨prod.toLp _, ?_, prod.coeFn_toLp⟩
  rw [e] at hx hy ⊢
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mul
      (mem_lpMeas_iff_aestronglyMeasurable.mp hy)).congr prod.coeFn_toLp.symm)

end GeometryOfInformation.ConditionalExpectation
