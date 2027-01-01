module
public import GeometryOfInformation.Multiplication.Products

/-! # Functions of an observation

Orthogonality tests characterize recoverability, conditional expectation
and independence of two observations.
-/

public section
namespace GeometryOfInformation.Multiplication

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section
variable {S : Type*} [mS : MeasurableSpace S]

/-- An L² variable is a function of U exactly when it is orthogonal to
every variable in the orthogonal complement of the functions of U. -/
theorem factors_iff (U : Ω → S) (hU : Measurable U) (X : Lp ℝ 2 μ) :
    (∃ g : S → ℝ, Measurable g ∧ X =ᵐ[μ] g ∘ U) ↔
      ∀ Y ∈ (lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ)ᗮ,
        (∫ x, 1 * X x * Y x ∂μ) = 0 := by
  have : Fact (MeasurableSpace.comap U mS ≤ mΩ) := ⟨hU.comap_le⟩
  rw [← measurable_iff_factors,← mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)]
  simp only [integral_one_mul_mul]
  conv_lhs => rw [← Submodule.orthogonal_orthogonal (lpMeas ℝ ℝ _ 2 μ),
    Submodule.mem_orthogonal]
  exact forall_congr' fun Y => forall_congr' fun _ => by rw [real_inner_comm]

variable [IsProbabilityMeasure μ]

/-- Conditional expectation is the unique function of U whose residual
is orthogonal to every square-integrable function of U. -/
theorem eq_condExp_iff (U : Ω → S) (hU : Measurable U) (X Y : Lp ℝ 2 μ) :
    Y =ᵐ[μ] μ[X | MeasurableSpace.comap U mS] ↔
      Y ∈ lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ ∧
      ∀ Z ∈ lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ,
        (∫ x, 1 * Z x * (X x - Y x) ∂μ) = 0 := by
  let H := lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ
  let M : Lp ℝ 2 μ := condExpL2 ℝ ℝ hU.comap_le X
  have hm : M ∈ H := (condExpL2 ℝ ℝ hU.comap_le X).property
  have ae : M =ᵐ[μ] μ[X | MeasurableSpace.comap U mS] := by
    have h := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hU.comap_le
    rw [Lp.toLp_coeFn] at h
    exact h
  have eq (Z : Lp ℝ 2 μ) (hz : Z ∈ H) :
      (∫ x, 1 * Z x * (X x - Y x) ∂μ) = inner ℝ Z (M-Y) := by
    have ez : inner ℝ M Z = inner ℝ X Z :=
      inner_condExpL2_eq_inner_fun hU.comap_le X Z
        (mem_lpMeas_iff_aestronglyMeasurable.mp hz)
    rw [inner_sub_right,real_inner_comm M Z,ez,real_inner_comm Z X,
      ← inner_sub_right,← integral_one_mul_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub X Y] with x hx
    exact congrArg (1 * Z x * ·) hx.symm
  constructor
  · intro e
    have em := Lp.ext (e.trans ae.symm)
    refine ⟨em.symm ▸ hm,fun Z hz => ?_⟩
    rw [eq Z hz,em,sub_self,inner_zero_right]
  · rintro ⟨hy,e⟩
    have h := H.sub_mem hm hy
    have hz := e (M-Y) h
    rw [eq _ h,inner_self_eq_zero,sub_eq_zero] at hz
    exact hz ▸ ae

theorem condExp_eq_zero_iff (U : Ω → S) (hU : Measurable U) (X : Lp ℝ 2 μ) :
    μ[X | MeasurableSpace.comap U mS] =ᵐ[μ] (0 : Ω → ℝ) ↔
      ∀ Z ∈ lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ,
        (∫ x, 1 * Z x * X x ∂μ) = 0 := by
  have zero : ((0 : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] 0 := Lp.coeFn_zero ..
  have t (Z : Lp ℝ 2 μ) : (∫ x, 1 * Z x * (X x - (0 : Lp ℝ 2 μ) x) ∂μ) =
      (∫ x, 1 * Z x * X x ∂μ) := by
    refine integral_congr_ae ?_
    simp
  have eq := eq_condExp_iff U hU X 0
  simp only [Submodule.zero_mem,true_and,t] at eq
  rw [← eq]
  exact ⟨fun h => zero.trans h.symm,fun h => h.symm.trans zero⟩

end

variable [IsProbabilityMeasure μ] {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T]

private theorem centered (U : Ω → S) (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (hm : AEStronglyMeasurable[MeasurableSpace.comap U mS] f μ) :
    ∃ X ∈ lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ, (∫ x, X x ∂μ) = 0 ∧
      X =ᵐ[μ] fun x => f x - ∫ z, f z ∂μ := by
  let c := ∫ z, f z ∂μ
  have h : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  refine ⟨h.toLp _,mem_lpMeas_iff_aestronglyMeasurable.mpr ?_,?_,h.coeFn_toLp⟩
  · exact (hm.sub aestronglyMeasurable_const).congr h.coeFn_toLp.symm
  · rw [integral_congr_ae h.coeFn_toLp, integral_sub (hf.integrable (by simp))
      (integrable_const c)]
    simp [c]

/-- Independence is equivalent to orthogonality of the centered functions
of the two observations. -/
theorem independent_iff (U : Ω → S) (V : Ω → T) (hu : Measurable U) (hv : Measurable V) :
    IndepFun U V μ ↔
      ∀ X ∈ lpMeas ℝ ℝ (MeasurableSpace.comap U mS) 2 μ, (∫ x, X x ∂μ) = 0 →
      ∀ Y ∈ lpMeas ℝ ℝ (MeasurableSpace.comap V mT) 2 μ, (∫ x, Y x ∂μ) = 0 →
        (∫ x, 1 * X x * Y x ∂μ) = 0 := by
  constructor
  · intro h X hx ex Y hy _
    obtain ⟨f,hf,ef⟩ := (measurable_iff_factors U _).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
    obtain ⟨g,hg,eg⟩ := (measurable_iff_factors V _).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hy)
    have ind := (h.comp hf hg).congr ef.symm eg.symm
    simp only [one_mul]
    rw [ind.integral_fun_mul_eq_mul_integral (Lp.aestronglyMeasurable X) (Lp.aestronglyMeasurable Y),
      ex,zero_mul]
  · intro h
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let A := U ⁻¹' s
    let B := V ⁻¹' t
    have ha : MeasurableSet A := hu hs
    have hb : MeasurableSet B := hv ht
    have ham : MeasurableSet[MeasurableSpace.comap U mS] A := ⟨s,hs,rfl⟩
    have hbm : MeasurableSet[MeasurableSpace.comap V mT] B := ⟨t,ht,rfl⟩
    let f := A.indicator (1 : Ω → ℝ)
    let g := B.indicator (1 : Ω → ℝ)
    have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator ha.nullMeasurableSet
    have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hb.nullMeasurableSet
    obtain ⟨X,hx,ex,fx⟩ := centered U _ hf
      (stronglyMeasurable_const.indicator ham).aestronglyMeasurable
    obtain ⟨Y,hy,ey,gy⟩ := centered V _ hg
      (stronglyMeasurable_const.indicator hbm).aestronglyMeasurable
    have z : covariance f g μ = 0 := by
      rw [← h X hx ex Y hy ey,covariance]
      refine integral_congr_ae ?_
      filter_upwards [fx,gy] with x e e'
      rw [one_mul,e,e']
    have eq : f*g = (A ∩ B).indicator (1 : Ω → ℝ) := by
      ext x
      by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [f,g,hA,hB]
    rw [covariance_eq_sub hf hg,eq,integral_indicator_one (ha.inter hb),
      integral_indicator_one ha,integral_indicator_one hb,sub_eq_zero] at z
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    exact z

end GeometryOfInformation.Multiplication
