module
public import GeometryOfInformation.Likelihood.Completeness

/-! # Ancillary statistics and Basu’s theorem -/

public section

namespace GeometryOfInformation.Likelihood

open MeasureTheory ProbabilityTheory Submodule GeometryOfInformation.Multiplication

section Dominated

variable {Ω Θ S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (ac : ∀ i, ν i ≪ μ) (h2 : ∀ i, MemLp (fun x => ((ν i).rnDeriv μ x).toReal) 2 μ)

include ac h2 in
/-- A square-integrable likelihood ratio transfers reference L² inputs to L¹
under the alternative. -/
theorem integrable_of_ratio_memLp (X : Lp ℝ 2 μ) (i : Θ) : Integrable X (ν i) :=
  (integrable_toReal_rnDeriv_mul_iff (ac i)).mp
    (memLp_one_iff_integrable.mp ((h2 i).fun_mul (Lp.memLp X)))

include ac in
/-- Agreement with the reference mean is orthogonality after centering under `μ`. -/
theorem integral_eq_reference_iff (X : Lp ℝ 2 μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    (∀ i, (∫ x, X x ∂ν i) = ∫ x, X x ∂μ) ↔
      ∀ r ∈ R, (∫ x, 1 * r x * (X x - ∫ y, X y ∂μ) ∂μ) = 0 := by
  intro R
  let a := ∫ x, X x ∂μ
  have h := (Lp.memLp X).sub (memLp_const a)
  refine Iff.trans ?_ ((integral_zero_forall_iff ν ac h2 (h.toLp _)).trans ?_)
  · refine forall_congr' fun i => ?_
    rw [integral_congr_ae ((ac i).ae_eq h.coeFn_toLp)]
    change _ ↔ (∫ x, X x - a ∂ν i) = 0
    rw [integral_sub (integrable_of_ratio_memLp ν ac h2 X i) (integrable_const _),integral_const,
      probReal_univ,one_smul,sub_eq_zero]
  · refine forall_congr' fun r => forall_congr' fun _ => ?_
    apply iff_of_eq
    congr 1
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
    rfl

include ac in
/-- The law of `T` agrees with its reference law under every alternative exactly
when every centered L² function of `T` is orthogonal to the likelihood-ratio span. -/
theorem ancillary_iff (T : Ω → S) (ht : Measurable T) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let H := lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ
    let A := ∀ i, (ν i).map T = μ.map T
    let B := ∀ X ∈ H, ∀ i, (∫ x, X x ∂ν i) = ∫ x, X x ∂μ
    let C := ∀ X ∈ H, (∫ x, X x ∂μ) = 0 → ∀ r ∈ R, (∫ x, 1 * r x * X x ∂μ) = 0
    (A ↔ B) ∧ (A ↔ C) := by
  intro R H A B C
  have ab : A → B := by
    intro h X hx i
    obtain ⟨g,hg,eg⟩ := (measurable_iff_factors T X).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
    rw [integral_congr_ae ((ac i).ae_eq eg),integral_congr_ae eg]
    change (∫ x, g (T x) ∂ν i) = ∫ x, g (T x) ∂μ
    rw [← integral_map ht.aemeasurable hg.aestronglyMeasurable,
      ← integral_map ht.aemeasurable hg.aestronglyMeasurable,h i]
  have bc : B → C := by
    intro h X hx hz
    exact (integral_zero_forall_iff ν ac h2 X).mp fun i => (h X hx i).trans hz
  have cb : C → B := by
    intro h X hx
    let a := ∫ x, X x ∂μ
    have k := (Lp.memLp X).sub (memLp_const a)
    have g : k.toLp _ ∈ H := by
      obtain ⟨f,hf,ef⟩ := (measurable_iff_factors T X).mp (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
      refine mem_lpMeas_iff_aestronglyMeasurable.mpr ((measurable_iff_factors T _).mpr
        ⟨fun y => f y - a,hf.sub measurable_const,?_⟩)
      filter_upwards [k.coeFn_toLp,ef] with x e e'
      rw [e]
      exact congrArg (· - a) e'
    have z : (∫ x, k.toLp _ x ∂μ) = 0 := by
      rw [integral_congr_ae k.coeFn_toLp]
      change (∫ x, X x - a ∂μ) = 0
      rw [integral_sub ((Lp.memLp X).integrable (by norm_num)) (integrable_const _),
        integral_const,probReal_univ,one_smul,sub_eq_zero]
    refine (integral_eq_reference_iff ν ac h2 X).mpr ?_
    intro r hr
    rw [← h _ g z r hr]
    apply integral_congr_ae
    filter_upwards [k.coeFn_toLp] with x e
    rw [e]
    rfl
  have ba : B → A := by
    intro h i
    ext s hs
    rw [Measure.map_apply ht hs,Measure.map_apply ht hs]
    let X := indicatorConstLp 2 (ht hs) (measure_ne_top μ _) (1:ℝ)
    have ex : X =ᵐ[μ] (T ⁻¹' s).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have hx : X ∈ H := by
      refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,stronglyMeasurable_const.indicator
        (show MeasurableSet[MeasurableSpace.comap T inferInstance] (T ⁻¹' s) from ⟨s,hs,rfl⟩),ex⟩
    have e := h X hx i
    rw [integral_congr_ae ((ac i).ae_eq ex),integral_congr_ae ex,integral_indicator (ht hs),
      integral_indicator (ht hs),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e
  exact ⟨⟨ab,ba⟩,⟨bc ∘ ab,ba ∘ cb⟩⟩

end Dominated

variable {Ω Θ S R : Type*} {mΩ : MeasurableSpace Ω}
    [mS : MeasurableSpace S] [mR : MeasurableSpace R]

/-- A common version of each conditional event probability and bounded
completeness imply independence of every ancillary_iff statistic under every law.
No dominating measure or countability of the parameter space is required. -/
theorem basu (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (T : Ω → S) (A : Ω → R) (ht : Measurable T) (ha : Measurable A)
    (suff : ∀ s : Set Ω, MeasurableSet s →
      ∃ b : Ω → ℝ, Measurable[MeasurableSpace.comap T mS] b ∧
      ∀ i, b =ᵐ[ν i] (ν i)[s.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap T mS])
    (complete : ∀ f : Ω → ℝ, Measurable[MeasurableSpace.comap T mS] f →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ i, (∫ x, f x ∂ν i) = 0) →
      ∀ i, f =ᵐ[ν i] (0 : Ω → ℝ))
    (anc : ∀ i j, (ν i).map A = (ν j).map A) :
    ∀ i, IndepFun T A (ν i) := by
  intro i
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht'
  let E := A ⁻¹' t
  let D := T ⁻¹' s
  have he : MeasurableSet E := ha ht'
  have hd : MeasurableSet[MeasurableSpace.comap T mS] D := ⟨s,hs,rfl⟩
  let g := E.indicator (fun _ => (1:ℝ))
  let c := (ν i).real E
  have same (j : Θ) : (ν j).real E = c := by
    unfold c E Measure.real
    rw [← Measure.map_apply ha ht',← Measure.map_apply ha ht',anc j i]
  obtain ⟨b,hb,eb⟩ := suff E he
  let B := fun x => max 0 (min 1 (b x))
  have hB : Measurable[MeasurableSpace.comap T mS] B :=
    measurable_const.max (measurable_const.min hb)
  have eq (j : Θ) : B =ᵐ[ν j] (ν j)[g | MeasurableSpace.comap T mS] := by
    have hl : 0 ≤ᵐ[ν j] g := Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ E <;> simp [g,h]
    have hu : ∀ᵐ x ∂ν j, g x ≤ 1 := Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ E <;> simp [g,h]
    filter_upwards [eb j,condExp_nonneg (m := MeasurableSpace.comap T mS) hl,
      condExp_le_nonneg_const (m := MeasurableSpace.comap T mS) zero_le_one hu] with x e l u
    unfold B
    rw [e,min_eq_right u]
    exact max_eq_right l
  have avg (j : Θ) : (∫ x, B x - c ∂ν j) = 0 := by
    have h : Integrable B (ν j) := integrable_condExp.congr (eq j).symm
    rw [integral_sub h (integrable_const c),integral_congr_ae (eq j),
      integral_condExp ht.comap_le,integral_const,probReal_univ,one_smul,
       show (∫ x, g x ∂ν j) = (ν j).real E from integral_indicator_one he,same j,sub_self]
  have bound : ∃ C : ℝ, ∀ x, |B x - c| ≤ C := by
    refine ⟨1+|c|,fun x => (abs_sub _ _).trans (add_le_add_left ?_ _)⟩
    unfold B
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have e := complete _ (hB.sub measurable_const) bound avg i
  have ec : (ν i)[g | MeasurableSpace.comap T mS] =ᵐ[ν i] fun _ => c := by
    refine (eq i).symm.trans ?_
    filter_upwards [e] with x h
    exact sub_eq_zero.mp h
  have hg : Integrable g (ν i) := (integrable_const _).indicator he
  have h := setIntegral_condExp ht.comap_le hg hd
  rw [integral_congr_ae (ae_restrict_of_ae ec),setIntegral_const,
    setIntegral_indicator he,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact h.symm

end GeometryOfInformation.Likelihood
