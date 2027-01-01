module
public import GeometryOfInformation.ConditionalExpectation.Recognition

/-! # Averaging and event prediction errors -/

public section

namespace GeometryOfInformation.ConditionalExpectation

open MeasureTheory Submodule
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]

/-- Rota's averaging criterion for orthogonal projections. The witness `Z`
represents `Y ΠX`. Its projection represents `(ΠY)(ΠX)`, so the latter
product is also square-integrable. Only `Y` is required to be bounded. -/
theorem isConditional_of_averaging (one : Lp.const 2 μ 1 ∈ V)
    (avg : ∀ X Y : Lp ℝ 2 μ, MemLp Y ∞ μ → ∃ Z : Lp ℝ 2 μ,
      ⇑Z =ᵐ[μ] (fun x => Y x * V.starProjection X x) ∧
      ⇑(V.starProjection Z) =ᵐ[μ] (fun x => V.starProjection Y x * V.starProjection X x)) :
    IsConditional μ V := by
  apply (recognition Ω μ V one).2.2.1.mpr
  intro s hs
  let I := eventIndicator μ s hs
  have bounded : MemLp I ∞ μ := by
    apply MemLp.of_bound (Lp.memLp I).aestronglyMeasurable 1
    filter_upwards [show ⇑I =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from
      indicatorConstLp_coeFn] with x hx
    by_cases h : x ∈ s <;> simp [hx, h]
  obtain ⟨Z, _, hz⟩ := avg I I bounded
  refine ⟨V.starProjection I - V.starProjection Z,
    V.sub_mem (V.starProjection_apply_mem _) (V.starProjection_apply_mem _), ?_⟩
  filter_upwards [Lp.coeFn_sub (V.starProjection I) (V.starProjection Z), hz] with x hx he
  rw [hx, Pi.sub_apply, he, ← sq]
  rfl

/-- For any orthogonal projection fixing constants, the squared error
of an event equals the mean of `p - p²`, even when this function changes sign. -/
theorem squaredError_eq_integral_eventVariance (one : Lp.const 2 μ 1 ∈ V) (s : Set Ω)
    (hs : MeasurableSet s) :
    squaredError μ V s hs = ∫ x, eventVariance μ V s hs x ∂μ := by
  let I := eventIndicator μ s hs
  let p := V.starProjection I
  have mean : (∫ x, p x ∂μ) = ‖I‖ ^ 2 := by
    calc
      _ = ⟪V.starProjection I, Lp.const 2 μ (1 : ℝ)⟫ := by
        rw [L2.inner_def]
        simp [p]
      _ = ⟪I, Lp.const 2 μ (1 : ℝ)⟫ := by
        rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr one]
      _ = ‖I‖ ^ 2 := by
        unfold I eventIndicator
        rw [← real_inner_self_eq_norm_sq, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
          Set.inter_self, L2.inner_indicatorConstLp_one]
        have h := ae_restrict_of_ae (s := s) (Lp.coeFn_const 2 μ (1 : ℝ))
        rw [integral_congr_ae h]
        simp
  have second : (∫ x, p x ^ 2 ∂μ) = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  change ‖I - p‖ ^ 2 = ∫ x, p x - p x ^ 2 ∂μ
  rw [integral_sub ((Lp.memLp p).integrable (by norm_num)) (Lp.memLp p).integrable_sq,
    mean, second]
  have split := V.norm_sq_eq_add_norm_sq_starProjection I
  rw [starProjection_orthogonal_val] at split
  exact eq_sub_of_add_eq' split.symm

end GeometryOfInformation.ConditionalExpectation
