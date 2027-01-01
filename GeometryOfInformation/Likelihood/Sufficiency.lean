module
public import GeometryOfInformation.Likelihood.Ratios
public import GeometryOfInformation.Multiplication.Products

/-! # Sufficiency and the likelihood-ratio span -/

public section

namespace GeometryOfInformation.Likelihood

open MeasureTheory GeometryOfInformation.Multiplication

section ChangeOfLaw

variable {Ω : Type} {m mΩ : MeasurableSpace Ω}
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hm : m ≤ mΩ) (ac : ν ≪ μ) (h2 : MemLp (fun x => (ν.rnDeriv μ x).toReal) 2 μ)

include hm ac h2 in
/-- If the conditional probabilities agree for every event, the ratio has an
`m`-measurable version under `μ`. Agreement is required only `ν`-a.e. -/
theorem ratio_mem_lpMeas_of_condExp_indicator_eq (h : ∀ s : Set Ω, MeasurableSet s →
    μ[s.indicator (fun _ => (1:ℝ)) | m] =ᵐ[ν] ν[s.indicator (fun _ => (1:ℝ)) | m]) :
    h2.toLp _ ∈ lpMeas ℝ ℝ m 2 μ := by
  let r : Lp ℝ 2 μ := h2.toLp _
  let z : Lp ℝ 2 μ := (condExpL2 ℝ ℝ (μ:=μ) hm r).val
  have eq : r = z := by
    apply Lp.ext
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp r).integrable (by norm_num))
      ((Lp.memLp z).integrable (by norm_num))
    intro s hs _
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) r,
      ← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) z]
    let X := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)
    change inner ℝ X (h2.toLp _) = inner ℝ X (condExpL2 ℝ ℝ (μ:=μ) hm (h2.toLp _)).val
    rw [← inner_condExpL2_left_eq_right hm, inner_ratio_eq_integral ac h2,
      inner_ratio_eq_integral ac h2]
    have ex : X =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have ep := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
    rw [Lp.toLp_coeFn] at ep
    rw [integral_congr_ae (ac.ae_eq ex),
      integral_congr_ae ((ac.ae_eq (ep.trans (condExp_congr_ae ex))).trans (h s hs)),
      integral_condExp hm]
  change r ∈ _
  rw [eq]
  exact (condExpL2 ℝ ℝ (μ:=μ) hm r).property

include hm ac h2 in
/-- An `m`-measurable ratio makes the reference conditional expectation valid under
`ν`. Square integrability of both factors gives integrability under the changed law. -/
theorem condExp_eq_of_ratio_mem_lpMeas (hr : h2.toLp _ ∈ lpMeas ℝ ℝ m 2 μ)
    (f : Ω → ℝ) (hf : MemLp f 2 μ) : μ[f | m] =ᵐ[ν] ν[f | m] := by
  have int (g : Ω → ℝ) (hg : MemLp g 2 μ) : Integrable g ν :=
    (integrable_toReal_rnDeriv_mul_iff ac).mp
      (memLp_one_iff_integrable.mp (h2.fun_mul hg))
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ:=ν) (f:=f) (g:=μ[f | m]) hm (int _ hf)
    (fun _ _ _ => (int μ[f | m] (hf.condExp (by norm_num))).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  have hg := h2.indicator (hm s hs).nullMeasurableSet
  obtain ⟨u,hu,eu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hr
  have hy : AEStronglyMeasurable[m] (hg.toLp _) μ := by
    refine ⟨s.indicator u,hu.indicator hs,?_⟩
    filter_upwards [hg.coeFn_toLp,h2.coeFn_toLp,eu] with x hx hr' he
    by_cases h : x ∈ s <;> simp [hx,h,← he,hr']
  have e := inner_condExpL2_eq_inner_fun (𝕜:=ℝ) hm (hf.toLp _) (hg.toLp _) hy
  rw [inner_indicator_ratio_eq_setIntegral ac h2 _ (hm s hs),
    inner_indicator_ratio_eq_setIntegral ac h2 _ (hm s hs)] at e
  rw [← integral_congr_ae (ae_restrict_of_ae (ac.ae_eq (hf.condExpL2_ae_eq_condExp (𝕜:=ℝ) hm))),
    ← integral_congr_ae (ae_restrict_of_ae (ac.ae_eq hf.coeFn_toLp))]
  exact e

end ChangeOfLaw

variable {Ω Θ : Type} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Test inclusion in a closed subspace by pairing with its orthogonal complement. -/
theorem le_iff_integral_one_mul_mul_eq_zero (R H : Submodule ℝ (Lp ℝ 2 μ))
    [H.HasOrthogonalProjection] :
    R ≤ H ↔ ∀ r ∈ R, ∀ v ∈ Hᗮ, (∫ x, 1 * r x * v x ∂μ) = 0 := by
  simp only [integral_one_mul_mul]
  constructor
  · exact fun h r hr v hv => (Submodule.mem_orthogonal _ _).mp hv _ (h hr)
  · intro h r hr
    rw [← Submodule.orthogonal_orthogonal H, Submodule.mem_orthogonal']
    exact h r hr

/-- Test inclusion in the functions measurable with respect to `m` by multiplying by
bounded functions of the same information. Boundedness keeps the product in L². -/
theorem le_lpMeas_iff_bounded_tests (hm : m ≤ mΩ) (R : Submodule ℝ (Lp ℝ 2 μ)) :
    let H := lpMeas ℝ ℝ m 2 μ
    R ≤ H ↔ ∀ r ∈ R, ∀ u ∈ H, MemLp u ⊤ μ →
      ∀ v ∈ Hᗮ, (∫ x, r x * u x * v x ∂μ) = 0 := by
  intro H
  have : Fact (m ≤ mΩ) := ⟨hm⟩
  constructor
  · intro h r hr u hu hb
    have hp : MemLp (fun x => r x * u x) 2 μ := (Lp.memLp r).fun_mul hb
    refine (mul_mem_iff H r u hp).mp ⟨_,?_,hp.coeFn_toLp⟩
    obtain ⟨f,hf,ef⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (h hr)
    obtain ⟨g,hg,eg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hf.mul hg,?_⟩
    filter_upwards [ef,eg,hp.coeFn_toLp] with x e e' E
    simp [E,e,e']
  · intro h
    have ho := memLp_const (μ:=μ) (p:=2) (1:ℝ)
    have hu : ho.toLp _ ∈ H := mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,stronglyMeasurable_const,ho.coeFn_toLp⟩
    refine (le_iff_integral_one_mul_mul_eq_zero R H).mpr ?_
    intro r hr v hv
    rw [← h r hr _ hu ((memLp_congr_ae ho.coeFn_toLp).mpr (memLp_const _)) v hv]
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp] with x hx
    simp

variable (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (ac : ∀ i, ν i ≪ μ) (h2 : ∀ i, MemLp (fun x => ((ν i).rnDeriv μ x).toReal) 2 μ)

include ac in
/-- For the reference law and its dominated alternatives, agreement of conditional
probabilities on events is equivalent to retaining the entire likelihood-ratio span.
The same reference versions then work for all reference L² inputs. -/
theorem sufficiency_iff (hm : m ≤ mΩ) :
    let R := Submodule.span ℝ (Set.range fun i => (h2 i).toLp _)
    let H := lpMeas ℝ ℝ m 2 μ
    let A := ∀ i, ∀ s : Set Ω, MeasurableSet s →
      μ[s.indicator (fun _ => (1:ℝ)) | m] =ᵐ[ν i] (ν i)[s.indicator (fun _ => (1:ℝ)) | m]
    let B := ∀ i, ∀ f : Ω → ℝ, MemLp f ⊤ μ → μ[f | m] =ᵐ[ν i] (ν i)[f | m]
    let C := ∀ i, ∀ f : Ω → ℝ, MemLp f 2 μ → μ[f | m] =ᵐ[ν i] (ν i)[f | m]
    let D := ∀ r ∈ R, ∀ u ∈ H, MemLp u ⊤ μ → ∀ v ∈ Hᗮ, (∫ x, r x * u x * v x ∂μ) = 0
    let E := ∀ r ∈ R, ∀ v ∈ Hᗮ, (∫ x, 1 * r x * v x ∂μ) = 0
    (A ↔ B) ∧ (A ↔ C) ∧ (A ↔ R ≤ H) ∧ (A ↔ D) ∧ (A ↔ E) := by
  intro R H A B C D E
  have : Fact (m ≤ mΩ) := ⟨hm⟩
  have ar : A → R ≤ H := by
    intro a
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ratio_mem_lpMeas_of_condExp_indicator_eq hm (ac i) (h2 i) (a i)
  have rc : R ≤ H → C := fun h i => condExp_eq_of_ratio_mem_lpMeas hm (ac i) (h2 i)
    (h (Submodule.subset_span (Set.mem_range_self i)))
  have cb : C → B := fun c i f hf => c i f (hf.mono_exponent le_top)
  have ba : B → A := fun b i s hs => b i _ ((memLp_const _).indicator hs.nullMeasurableSet)
  have eq : A ↔ R ≤ H := ⟨ar,ba ∘ cb ∘ rc⟩
  exact ⟨⟨cb ∘ rc ∘ ar,ba⟩,⟨rc ∘ ar,ba ∘ cb⟩,eq,eq.trans (le_lpMeas_iff_bounded_tests hm R),
    eq.trans (le_iff_integral_one_mul_mul_eq_zero R H)⟩

end GeometryOfInformation.Likelihood
