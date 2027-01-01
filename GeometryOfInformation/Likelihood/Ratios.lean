module
public import Mathlib

/-! # Likelihood ratios before and after observation -/

public section

namespace GeometryOfInformation.Likelihood

open MeasureTheory ProbabilityTheory

section Observation

variable {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Integrating a product against the ratio changes the law from `P` to `Q`.
Constant and indicator factors recover means and event probabilities. -/
theorem integrals_mul_ratio (h : Q ≪ P) (X Y : Ω → ℝ) (s : Set Ω) (hs : MeasurableSet s) :
    let R := fun x => (Q.rnDeriv P x).toReal
    (∫ x, R x * X x * Y x ∂P) = (∫ x, X x * Y x ∂Q) ∧
    (∫ x, R x * 1 * X x ∂P) = (∫ x, X x ∂Q) ∧
    (∫ x, R x * 1 * s.indicator (fun _ => (1:ℝ)) x ∂P) = Q.real s := by
  intro R
  simp only [R,mul_assoc,integral_toReal_rnDeriv_mul h,integral_indicator hs,
    setIntegral_const,smul_eq_mul,mul_one,and_self]

/-- The likelihood ratio after observing `T`, evaluated at `T`, is the conditional
expectation of the original ratio. Absolute continuity suffices without a second moment. -/
theorem observed_ratio_eq_condExp (h : Q ≪ P) (T : Ω → S) (ht : Measurable T) :
    Q.map T ≪ P.map T ∧ (fun x => ((Q.map T).rnDeriv (P.map T) (T x)).toReal) =ᵐ[P]
      P[fun x => (Q.rnDeriv P x).toReal | MeasurableSpace.comap T mS] :=
  ⟨h.map ht, toReal_rnDeriv_map h ht⟩

/-- For a square-integrable ratio, the loss in Pearson divergence upon observing
`T` equals the mean squared prediction error. It vanishes exactly when `T` retains the ratio. -/
theorem pearson_loss_eq_integral_sq (h : Q ≪ P) (T : Ω → S) (ht : Measurable T)
    (h2 : MemLp (fun x => (Q.rnDeriv P x).toReal) 2 P) :
    let R := fun x => (Q.rnDeriv P x).toReal
    let M := P[R | MeasurableSpace.comap T mS]
    let D := (∫ x, (R x - 1)^2 ∂P) -
      (∫ y, (((Q.map T).rnDeriv (P.map T) y).toReal - 1)^2 ∂P.map T)
    D = (∫ x, (R x - M x)^2 ∂P) ∧ (D = 0 ↔ R =ᵐ[P] M) := by
  intro R M D
  have mean : ∫ x, R x ∂P = 1 := by
    rw [Measure.integral_toReal_rnDeriv h,probReal_univ]
  have obs : (∫ y, (((Q.map T).rnDeriv (P.map T) y).toReal - 1)^2 ∂P.map T) =
      ∫ x, (M x - 1)^2 ∂P := by
    have meas := (((Q.map T).measurable_rnDeriv (P.map T)).ennreal_toReal.sub
      (measurable_const (a := (1:ℝ)))).pow_const 2
    refine (integral_map ht.aemeasurable meas.aestronglyMeasurable).trans ?_
    apply integral_congr_ae
    filter_upwards [toReal_rnDeriv_map h ht] with x hx
    exact congrArg (fun y : ℝ => (y - 1)^2) hx
  have m2 : MemLp M 2 P := h2.condExp (by norm_num)
  have eq := integral_condVar_add_variance_condExp ht.comap_le h2
  rw [variance_eq_integral m2.aemeasurable, integral_condExp ht.comap_le,
    variance_eq_integral h2.aemeasurable,mean,condVar,integral_condExp ht.comap_le] at eq
  have loss : D = ∫ x, (R x - M x)^2 ∂P := by
    unfold D
    rw [obs, sub_eq_iff_eq_add]
    exact eq.symm
  refine ⟨loss, ?_⟩
  rw [loss]
  refine (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (h2.sub m2).integrable_sq).trans ?_
  simp only [Filter.EventuallyEq,Pi.zero_apply,Pi.sub_apply,sq_eq_zero_iff,sub_eq_zero]
  rfl

end Observation

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (ac : ν ≪ μ) (h2 : MemLp (fun x => (ν.rnDeriv μ x).toReal) 2 μ)

include ac h2 in
/-- Pairing a reference L² function with the ratio computes its mean under `ν`. -/
theorem inner_ratio_eq_integral (X : Lp ℝ 2 μ) :
    inner ℝ X (h2.toLp _) = ∫ x, X x ∂ν := by
  rw [L2.inner_def, ← integral_toReal_rnDeriv_mul ac]
  apply integral_congr_ae
  filter_upwards [h2.coeFn_toLp] with x hx
  simp only [Real.inner_apply,hx,mul_comm]

include ac h2 in
/-- Restricting the ratio to an event gives the corresponding set integral under `ν`. -/
theorem inner_indicator_ratio_eq_setIntegral (X : Lp ℝ 2 μ) {s : Set Ω} (hs : MeasurableSet s) :
    inner ℝ X ((h2.indicator hs.nullMeasurableSet).toLp _) = ∫ x in s, X x ∂ν := by
  rw [L2.inner_def, ← integral_indicator hs, ← integral_toReal_rnDeriv_mul ac]
  apply integral_congr_ae
  filter_upwards [(h2.indicator hs.nullMeasurableSet).coeFn_toLp] with x hx
  by_cases he : x ∈ s <;> simp [hx,he,mul_comm]

end GeometryOfInformation.Likelihood
