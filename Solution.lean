module
public import GeometryOfInformation.ConditionalExpectation.Recognition
public import GeometryOfInformation.Multiplication.FinitePartitions
public import GeometryOfInformation.Likelihood.FiniteStatistics

/-! # Projections and finite statistics

The first theorem recognizes conditional expectation from the errors in
predicting event indicators. The second characterizes spaces of functions
of a finite statistic. The third applies the same test to the span of the
likelihood ratios to recognize complete sufficiency.

All three statements concern real functions on arbitrary probability spaces.
Functions in L² are identified up to almost sure equality.
-/

public section
namespace GeometryOfInformation
open MeasureTheory Submodule

/-- Proposition 1 of Appendix B. The orthogonal projection onto V fixes 1.
Condition (1), denoted by C, says that this projection agrees with conditional
expectation given a single sub-σ-algebra on every L² input. The first two
equivalences give the two forms of (2). The remaining equivalences give (3),
(4) and (5) in order.

For an event A, p(A) is the projection of its indicator,
v(A) = p(A) − p(A)² and e(A) is the squared L² error. The last test
requires the squared residual itself to belong to L². -/
theorem ConditionalExpectation.event_indicator_criteria
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [V.HasOrthogonalProjection]
    (one : Lp.const 2 μ 1 ∈ V) :
    let I := fun (s : Set Ω) (hs : MeasurableSet s) =>
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
    let p := fun s hs => V.starProjection (I s hs)
    let v := fun s hs (x : Ω) => p s hs x - p s hs x ^ 2
    let e := fun s hs => ‖I s hs - p s hs‖ ^ 2
    let C := ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧
      ∀ X : Lp ℝ 2 μ, (V.starProjection X : Ω → ℝ) =ᵐ[μ] μ[X | m]
    (C ↔ ∀ s hs, ∀ᵐ x ∂μ, 0 ≤ v s hs x) ∧
    (C ↔ ∀ s hs, ∀ᵐ x ∂μ, 0 ≤ p s hs x ∧ p s hs x ≤ 1) ∧
    (C ↔ ∀ s hs, ∃ u ∈ V, (u : Ω → ℝ) =ᵐ[μ] v s hs) ∧
    (C ↔ ∀ s t hs ht, Disjoint s t → e (s ∪ t) (hs.union ht) ≤ e s hs + e t ht) ∧
    (C ↔ ∀ s hs, ∃ r : Lp ℝ 2 μ,
      (r : Ω → ℝ) =ᵐ[μ] (fun x => (I s hs x - p s hs x)^2) ∧
      (V.starProjection r : Ω → ℝ) =ᵐ[μ] v s hs) := by
  exact ConditionalExpectation.recognition_operator Ω μ V one

/-- For a finite-dimensional V contained in L⁴, the following are equivalent.
A says that V consists of all functions of a statistic with exactly dim V
cells of positive probability. M says that V contains 1 and is closed under
multiplication. Z says that V contains 1 and the integral of X Y W vanishes
for all X and Y in V and W orthogonal to V. -/
theorem Multiplication.finite_partition_criterion
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ V]
    (h4 : ∀ X ∈ V, MemLp X 4 μ) :
    let A := ∃ T : Ω → Fin (Module.finrank ℝ V), Measurable T ∧
      (∀ i, 0 < μ {x | T x = i}) ∧ V = lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ
    let M := Lp.const 2 μ 1 ∈ V ∧
      ∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x
    let Z := Lp.const 2 μ 1 ∈ V ∧
      ∀ X ∈ V, ∀ Y ∈ V, ∀ W ∈ Vᗮ, (∫ x, X x * Y x * W x ∂μ) = 0
    (A ↔ M) ∧ (M ↔ Z) ∧ (A ↔ Z) := by
  exact Multiplication.finite_partition_iff V h4

/-- A finite complete sufficient statistic exists if and only if
the integral of X Y W vanishes for X and Y in the likelihood span R
and W orthogonal to R. In that case one can take exactly dim R cells
of positive probability. The reference law μ belongs to the family and
dominates it, and R is finite dimensional and contained in L⁴(μ).

Here S n T means that T is measurable, that the conditional probability
of each event given T has a common version under the family, and that
every function of T with mean zero under all the laws vanishes μ-almost
surely. -/
theorem Likelihood.finite_complete_sufficiency_criterion
    {Ω Θ : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (ac : ∀ i, ν i ≪ μ) (h2 : ∀ i, MemLp (fun x => ((ν i).rnDeriv μ x).toReal) 2 μ)
    (ref : ∃ i, ν i = μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let S := fun (n : ℕ) (T : Ω → Fin n) => Measurable T ∧
      (∀ i, ∀ s : Set Ω, MeasurableSet s →
        μ[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance] =ᵐ[ν i]
          (ν i)[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance]) ∧
      (∀ g : Fin n → ℝ, (∀ i, (∫ x, g (T x) ∂ν i) = 0) → ∀ᵐ x ∂μ, g (T x) = 0)
    let A := ∃ n T, S n T
    let B := ∃ T, S (Module.finrank ℝ R) T ∧ ∀ i, 0 < μ {x | T x = i}
    let Z := ∀ X ∈ R, ∀ Y ∈ R, ∀ W ∈ Rᗮ, (∫ x, X x * Y x * W x ∂μ) = 0
    FiniteDimensional ℝ R → (∀ X ∈ R, MemLp X 4 μ) → (A ↔ Z) ∧ (B ↔ Z) := by
  exact Likelihood.exists_complete_sufficient_iff ν ac h2 ref

end GeometryOfInformation
