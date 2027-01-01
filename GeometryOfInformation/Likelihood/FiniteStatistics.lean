module
public import GeometryOfInformation.Likelihood.Completeness
public import GeometryOfInformation.Multiplication.FinitePartitions

/-! # Finite complete sufficient statistics -/

public section

namespace GeometryOfInformation.Likelihood

open MeasureTheory Submodule GeometryOfInformation.Multiplication

variable {Ω Θ I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Functions of a finite statistic form a finite-dimensional space even if some
values have zero probability. -/
theorem finiteDimensional_lpMeas_of_finite (T : Ω → I) (ht : Measurable T) :
    FiniteDimensional ℝ (lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ) := by
  let hg (g : I → ℝ) := memLp_of_finite (μ:=μ) T (fun i => ht (measurableSet_singleton i)) g 2
  let L : (I → ℝ) →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun g => (hg g).toLp _
    map_add' := by
      intro g f
      apply Lp.ext
      filter_upwards [(hg (g+f)).coeFn_toLp,(hg g).coeFn_toLp,(hg f).coeFn_toLp,
        Lp.coeFn_add ((hg g).toLp _) ((hg f).toLp _)] with x e a b c
      rw [e,c,Pi.add_apply,Pi.add_apply,a,b]
    map_smul' := by
      intro c g
      apply Lp.ext
      filter_upwards [(hg (c • g)).coeFn_toLp,(hg g).coeFn_toLp,
        Lp.coeFn_smul c ((hg g).toLp _)] with x e a b
      rw [e,RingHom.id_apply,b,Pi.smul_apply,Pi.smul_apply,a] }
  have eq : lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ = LinearMap.range L := by
    ext X
    rw [mem_lpMeas_iff_aestronglyMeasurable,measurable_iff_factors]
    constructor
    · rintro ⟨g,_,e⟩
      exact ⟨g,Lp.ext ((hg g).coeFn_toLp.trans e.symm)⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g,measurable_of_finite g,(hg g).coeFn_toLp⟩
  rw [eq]
  infer_instance

variable (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (ac : ∀ i, ν i ≪ μ) (h2 : ∀ i, MemLp (fun x => ((ν i).rnDeriv μ x).toReal) 2 μ)

include ac in
/-- For a finite statistic every function of the statistic lies in L². Sufficiency
and completeness then identify its space with the ratio span without taking a closure. -/
theorem finite_complete_sufficient_iff (T : Ω → I) (ht : Measurable T) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let H := lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ
    let A := ∀ i, ∀ s : Set Ω, MeasurableSet s →
      μ[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance] =ᵐ[ν i]
        (ν i)[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance]
    let C := ∀ g : I → ℝ, (∀ i, (∫ x, g (T x) ∂ν i) = 0) → ∀ᵐ x ∂μ, g (T x) = 0
    let D := ∀ X ∈ H, (∀ r ∈ R, (∫ x, 1 * r x * X x ∂μ) = 0) → X = 0
    (C ↔ D) ∧ (A ∧ C ↔ H = R) := by
  intro R H A C D
  have eq : C ↔ ∀ X ∈ H, (∀ i, (∫ x, X x ∂ν i) = 0) → X = 0 := by
    constructor
    · intro h X hx ex
      obtain ⟨g,_,eg⟩ := (measurable_iff_factors T X).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
      have z : (g ∘ T) =ᵐ[μ] (0 : Ω → ℝ) :=
        h g fun i => (integral_congr_ae ((ac i).ae_eq eg.symm)).trans (ex i)
      exact Lp.ext (eg.trans (z.trans (Lp.coeFn_zero ..).symm))
    · intro h g eg
      have hg := memLp_of_finite (μ:=μ) T (fun i => ht (measurableSet_singleton i)) g 2
      have hx : hg.toLp _ ∈ H := mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((measurable_iff_factors T _).mpr ⟨g,measurable_of_finite g,hg.coeFn_toLp⟩)
      have e := h _ hx fun i => (integral_congr_ae ((ac i).ae_eq hg.coeFn_toLp)).trans (eg i)
      have z : hg.toLp _ =ᵐ[μ] (0 : Ω → ℝ) := by rw [e]; exact Lp.coeFn_zero ..
      exact hg.coeFn_toLp.symm.trans z
  have hc := complete_sufficient_iff ν ac h2 ht.comap_le
  rw [eq]
  refine ⟨hc.1,hc.2.1.trans ?_⟩
  rw [← orthogonal_orthogonal_eq_closure]
  have : FiniteDimensional ℝ H := finiteDimensional_lpMeas_of_finite T ht
  constructor
  · intro e
    have le := (le_orthogonal_orthogonal R).trans e.ge
    have : FiniteDimensional ℝ R := FiniteDimensional.of_injective (Submodule.inclusion le)
      (Submodule.inclusion_injective le)
    exact e.trans (orthogonal_orthogonal R)
  · intro e
    change H = Rᗮᗮ
    rw [← e,orthogonal_orthogonal]

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- When the reference law belongs to the family, its own ratio supplies the unit. -/
theorem one_mem_ratio_span (ref : ∃ i, ν i = μ) :
    Lp.const 2 μ 1 ∈ span ℝ (Set.range fun i => (h2 i).toLp _) := by
  obtain ⟨i,hi⟩ := ref
  refine subset_span ⟨i,Lp.ext ?_⟩
  apply (h2 i).coeFn_toLp.trans
  rw [hi]
  filter_upwards [Measure.rnDeriv_self μ,Lp.coeFn_const 2 μ (1:ℝ)] with x e h
  simp [e]

include ac in
/-- A finite complete sufficient statistic exists iff products in the ratio span
are orthogonal to its complement. Membership of the reference law supplies the unit.
Fourth moments put products in L². The statistic can use exactly `dim R` positive-mass cells. -/
theorem exists_complete_sufficient_iff (ref : ∃ i, ν i = μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let S := fun (n : ℕ) (T : Ω → Fin n) => Measurable T ∧
      (∀ i, ∀ s : Set Ω, MeasurableSet s →
        μ[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance] =ᵐ[ν i]
          (ν i)[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T inferInstance]) ∧
      (∀ g : Fin n → ℝ, (∀ i, (∫ x, g (T x) ∂ν i) = 0) → ∀ᵐ x ∂μ, g (T x) = 0)
    let A := ∃ n T, S n T
    let B := ∃ T, S (Module.finrank ℝ R) T ∧ ∀ i, 0 < μ {x | T x = i}
    let Z := ∀ X ∈ R, ∀ Y ∈ R, ∀ W ∈ Rᗮ, statisticalMultiplicationTensor μ X Y W = 0
    FiniteDimensional ℝ R → (∀ X ∈ R, MemLp X 4 μ) → (A ↔ Z) ∧ (B ↔ Z) := by
  intro R S A B Z hfin h4
  have az : A → Z := by
    rintro ⟨n,T,ht,ha,hc⟩
    have e : lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ = R :=
      (finite_complete_sufficient_iff ν ac h2 T ht).2.mp ⟨ha,hc⟩
    have test := (le_lpMeas_iff_bounded_tests ht.comap_le R).mp e.ge
    rw [e] at test
    intro X hx Y hy
    have hy' := e.ge hy
    obtain ⟨g,_,eg⟩ := (measurable_iff_factors T Y).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hy')
    exact test X hx Y hy ((memLp_congr_ae eg).mpr
      (memLp_of_finite T (fun i => ht (measurableSet_singleton i)) g ⊤))
  have zb : Z → B := by
    intro hz
    obtain ⟨T,ht,hp,e⟩ := (finite_partition_iff R h4).2.2.mpr ⟨one_mem_ratio_span ν h2 ref,hz⟩
    exact ⟨T,⟨ht,(finite_complete_sufficient_iff ν ac h2 T ht).2.mpr e.symm⟩,hp⟩
  have ba : B → A := fun ⟨T,h,_⟩ => ⟨_,T,h⟩
  exact ⟨⟨az,ba ∘ zb⟩,⟨az ∘ ba,zb⟩⟩

end GeometryOfInformation.Likelihood
