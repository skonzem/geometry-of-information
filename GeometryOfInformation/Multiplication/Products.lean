module
public import Mathlib

/-! # Multiplication in real L²

With one argument fixed at 1, the integral of a triple product is the
inner product. Varying the third argument over an orthogonal complement
tests whether the product of the first two belongs to a given subspace.
For a nonclosed subspace the test detects membership in its closure.
-/

public section
namespace GeometryOfInformation.Multiplication

open MeasureTheory ProbabilityTheory Submodule
open scoped RealInnerProductSpace

/-- The statistical multiplication tensor S_μ(X,Y,Z) = E_μ[XYZ] for a probability
law μ and an integrable product. We use the same integral for general measures.
As with Mathlib's integral, the value outside the integrable domain is zero.
The product criteria below ensure integrability by pairing an L² product
with an L² test function. -/
noncomputable abbrev statisticalMultiplicationTensor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y Z : Ω → ℝ) : ℝ :=
  ∫ x, X x * Y x * Z x ∂μ

section
variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A random variable measurable up to null sets with respect to the
observation `U` can be written as a measurable function of `U`. -/
theorem measurable_iff_factors [mS : MeasurableSpace S] (U : Ω → S) (X : Ω → ℝ) :
    AEStronglyMeasurable[MeasurableSpace.comap U mS] X μ ↔
      ∃ g : S → ℝ, Measurable g ∧ X =ᵐ[μ] g ∘ U := by
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨g,hg,rfl⟩ := hf.exists_eq_measurable_comp
    exact ⟨g,hg.measurable,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨g ∘ U,(hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable,he⟩

theorem mean_zero_iff (X : Lp ℝ 2 μ) :
    (∫ x, X x ∂μ) = 0 ↔ (∫ x, (1 : ℝ) * 1 * X x ∂μ) = 0 := by simp

theorem integral_one_mul_mul (X Y : Lp ℝ 2 μ) :
    (∫ x, 1 * X x * Y x ∂μ) = inner ℝ X Y := by
  rw [L2.inner_def]
  simp only [one_mul,Real.inner_apply]

theorem orthogonal_iff (X Y : Lp ℝ 2 μ) :
    inner ℝ X Y = 0 ↔ (∫ x, 1 * X x * Y x ∂μ) = 0 := by rw [integral_one_mul_mul]

/-- A square-integrable representative of a product turns all its third
moments into inner products, independently of the choice of representative. -/
theorem integral_mul_mul_eq_inner {X Y Z : Lp ℝ 2 μ} (hz : ∀ᵐ x ∂μ, Z x = X x * Y x) (U : Lp ℝ 2 μ) :
    statisticalMultiplicationTensor μ X Y U = inner ℝ Z U := by
  rw [← integral_one_mul_mul]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [hx,one_mul]

theorem covariance_zero_iff (X Y : Lp ℝ 2 μ) :
    covariance X Y μ = 0 ↔
      (∫ x, 1 * (X x - ∫ z, X z ∂μ) * (Y x - ∫ z, Y z ∂μ) ∂μ) = 0 := by
  simp only [covariance,one_mul]

theorem mem_orthogonal_iff (U : Submodule ℝ (Lp ℝ 2 μ)) (Y : Lp ℝ 2 μ) :
    Y ∈ Uᗮ ↔ ∀ X ∈ U, (∫ x, 1 * X x * Y x ∂μ) = 0 := by
  simp only [Submodule.mem_orthogonal,integral_one_mul_mul]

end

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fourth moments suffice for the product to be square integrable. -/
theorem memLp_mul_of_memLp_four {X Y : Lp ℝ 2 μ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    MemLp (fun x => X x * Y x) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact hX.fun_mul hY

/-- The orthogonal tests see exactly the closure, even for a nonclosed target.
The factors may be arbitrary functions. The product must belong to L². -/
theorem mem_closure_iff (V : Submodule ℝ (Lp ℝ 2 μ)) (X Y : Ω → ℝ) :
    (∃ Z ∈ V.topologicalClosure, ∀ᵐ x ∂μ, Z x = X x * Y x) ↔
      MemLp (fun x => X x * Y x) 2 μ ∧
      ∀ U ∈ Vᗮ, statisticalMultiplicationTensor μ X Y U = 0 := by
  have eq (Z : Lp ℝ 2 μ) (hz : ∀ᵐ x ∂μ, Z x = X x * Y x) (U : Lp ℝ 2 μ) :
      statisticalMultiplicationTensor μ X Y U = inner ℝ Z U := by
    rw [← integral_one_mul_mul]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx,one_mul]
  rw [← V.orthogonal_closure]
  constructor
  · rintro ⟨Z,hZ,hz⟩
    refine ⟨(memLp_congr_ae hz).mp (Lp.memLp Z),fun U hu => ?_⟩
    rw [eq Z hz]
    exact (mem_orthogonal _ _).mp hu _ hZ
  · rintro ⟨h,H⟩
    refine ⟨h.toLp _,?_,h.coeFn_toLp⟩
    rw [← orthogonal_orthogonal V.topologicalClosure,mem_orthogonal']
    intro U hu
    rw [← eq _ h.coeFn_toLp]
    exact H U hu

/-- Closed target spaces may be infinite-dimensional. -/
theorem mul_mem_iff (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (X Y : Lp ℝ 2 μ) (h : MemLp (fun x => X x * Y x) 2 μ) :
    (∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x) ↔
    ∀ U ∈ Vᗮ, statisticalMultiplicationTensor μ X Y U = 0 := by
  constructor
  · rintro ⟨Z,hZ,hz⟩ U hu
    rw [integral_mul_mul_eq_inner hz]
    exact (Submodule.mem_orthogonal _ _).mp hu _ hZ
  · intro H
    refine ⟨h.toLp _,?_,h.coeFn_toLp⟩
    rw [← Submodule.orthogonal_orthogonal V,Submodule.mem_orthogonal']
    intro U hu
    rw [← integral_mul_mul_eq_inner (X := X) (Y := Y) h.coeFn_toLp]
    exact H U hu

/-- Multiplication by a fixed observable. -/
theorem mul_preserves_iff (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (X : Lp ℝ 2 μ) (hX : MemLp X 4 μ) (hV : ∀ Y ∈ V, MemLp Y 4 μ) :
    (∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x) ↔
    ∀ Y ∈ V, ∀ U ∈ Vᗮ, statisticalMultiplicationTensor μ X Y U = 0 :=
  forall_congr' fun Y => forall_congr' fun h => mul_mem_iff V X Y (memLp_mul_of_memLp_four hX (hV Y h))

/-- The two factors and the target may lie in different spaces. -/
theorem mul_maps_to_iff (U V W : Submodule ℝ (Lp ℝ 2 μ)) [W.HasOrthogonalProjection]
    (hU : ∀ X ∈ U, MemLp X 4 μ) (hV : ∀ Y ∈ V, MemLp Y 4 μ) :
    (∀ X ∈ U, ∀ Y ∈ V, ∃ Z ∈ W, ∀ᵐ x ∂μ, Z x = X x * Y x) ↔
    ∀ X ∈ U, ∀ Y ∈ V, ∀ Z ∈ Wᗮ, statisticalMultiplicationTensor μ X Y Z = 0 :=
  forall_congr' fun X => forall_congr' fun hx =>
    forall_congr' fun Y => forall_congr' fun hy => mul_mem_iff W X Y (memLp_mul_of_memLp_four (hU X hx) (hV Y hy))

/-- The complement is taken in all of L². -/
theorem mul_closed_iff (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (hV : ∀ X ∈ V, MemLp X 4 μ) :
    (∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x) ↔
    ∀ X ∈ V, ∀ Y ∈ V, ∀ Z ∈ Vᗮ, statisticalMultiplicationTensor μ X Y Z = 0 :=
  mul_maps_to_iff V V V hV hV

end

end GeometryOfInformation.Multiplication
