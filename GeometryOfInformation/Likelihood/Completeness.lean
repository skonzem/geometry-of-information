module
public import GeometryOfInformation.Likelihood.Sufficiency

/-! # Completeness and the closed likelihood-ratio span -/

public section

namespace GeometryOfInformation.Likelihood

open MeasureTheory Submodule GeometryOfInformation.Multiplication

variable {Ω Θ : Type} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- It suffices to check orthogonality on the generators of a span. -/
theorem mem_orthogonal_span_iff (r : Θ → Lp ℝ 2 μ) (X : Lp ℝ 2 μ) :
    X ∈ (span ℝ (Set.range r))ᗮ ↔ ∀ i, inner ℝ X (r i) = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h i => h _ (subset_span (Set.mem_range_self i)),?_⟩
  intro h Y hY
  induction hY using Submodule.span_induction with
  | mem _ hY => obtain ⟨i,rfl⟩ := hY; exact h i
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
  | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]

omit [IsProbabilityMeasure μ] in
/-- A closed subspace `H` is the closure of `R` exactly when it contains `R` and no
nonzero vector in `H` is orthogonal to `R`. -/
theorem le_and_separates_iff_eq_double_orthogonal (R H : Submodule ℝ (Lp ℝ 2 μ))
    [H.HasOrthogonalProjection] :
    R ≤ H ∧ (∀ X ∈ H, X ∈ Rᗮ → X = 0) ↔ H = Rᗮᗮ := by
  constructor
  · rintro ⟨h,hz⟩
    have hh : Rᗮᗮ ≤ H := (orthogonal_orthogonal_monotone h).trans (orthogonal_orthogonal H).le
    have e := sup_orthogonal_inf_of_hasOrthogonalProjection hh
    have bot : Rᗮ ⊓ H = ⊥ := eq_bot_iff.mpr fun X hx => (Submodule.mem_bot _).mpr (hz X hx.2 hx.1)
    rw [triorthogonal_eq_orthogonal,bot,sup_bot_eq] at e
    exact e.symm
  · rintro rfl
    refine ⟨le_orthogonal_orthogonal _,fun X hx h => (inner_self_eq_zero (𝕜:=ℝ)).mp ?_⟩
    exact (Submodule.mem_orthogonal _ _).mp hx X h

variable (ν : Θ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (ac : ∀ i, ν i ≪ μ) (h2 : ∀ i, MemLp (fun x => ((ν i).rnDeriv μ x).toReal) 2 μ)

include ac in
/-- An L² function has zero mean under every alternative iff it is orthogonal to
the likelihood-ratio span. -/
theorem integral_zero_forall_iff (X : Lp ℝ 2 μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    (∀ i, (∫ x, X x ∂ν i) = 0) ↔ ∀ r ∈ R, (∫ x, 1 * r x * X x ∂μ) = 0 := by
  intro R
  rw [← mem_orthogonal_iff,mem_orthogonal_span_iff]
  exact forall_congr' fun i => by rw [inner_ratio_eq_integral (ac i) (h2 i)]

include ac in
/-- Apply the zero-mean test to a product. The product itself must belong to L²,
which does not follow from square integrability of its factors. -/
theorem integral_mul_zero_forall_iff (X Y : Lp ℝ 2 μ) (hp : MemLp (fun x => X x * Y x) 2 μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    (∀ i, (∫ x, X x * Y x ∂ν i) = 0) ↔ ∀ r ∈ R, (∫ x, r x * X x * Y x ∂μ) = 0 := by
  intro R
  refine Iff.trans ?_ ((integral_zero_forall_iff ν ac h2 (hp.toLp _)).trans ?_)
  · exact forall_congr' fun i => by rw [integral_congr_ae ((ac i).ae_eq hp.coeFn_toLp)]
  · refine forall_congr' fun r => forall_congr' fun _ => ?_
    apply iff_of_eq
    congr 1
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    simp [hx,mul_assoc]

set_option synthInstance.maxHeartbeats 100000 in
include ac in
/-- Sufficiency and L² completeness characterize the closed likelihood-ratio span.
Completeness tests means under all `ν i` and concludes equality in L² of the reference law. -/
theorem complete_sufficient_iff (hm : m ≤ mΩ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let H := lpMeas ℝ ℝ m 2 μ
    let A := ∀ i, ∀ s : Set Ω, MeasurableSet s →
      μ[s.indicator (fun _ => (1:ℝ)) | m] =ᵐ[ν i] (ν i)[s.indicator (fun _ => (1:ℝ)) | m]
    let C := ∀ X ∈ H, (∀ i, (∫ x, X x ∂ν i) = 0) → X = 0
    let D := ∀ X ∈ H, (∀ r ∈ R, (∫ x, 1 * r x * X x ∂μ) = 0) → X = 0
    let E := (∀ r ∈ R, ∀ v ∈ Hᗮ, (∫ x, 1 * r x * v x ∂μ) = 0) ∧
      (∀ u ∈ H, ∀ v ∈ Rᗮ, (∫ x, 1 * u x * v x ∂μ) = 0)
    (C ↔ D) ∧ (A ∧ C ↔ H = R.topologicalClosure) ∧ (A ∧ C ↔ E) := by
  intro R H A C D E
  have : Fact (m ≤ mΩ) := ⟨hm⟩
  have cd : C ↔ D := forall_congr' fun X => forall_congr' fun _ =>
    imp_congr_left (integral_zero_forall_iff ν ac h2 X)
  have ar : A ↔ R ≤ H := (sufficiency_iff ν ac h2 hm).2.2.1
  have eq : A ∧ C ↔ H = Rᗮᗮ := by
    rw [ar,cd,← le_and_separates_iff_eq_double_orthogonal]
    simp only [D,mem_orthogonal_iff]
  refine ⟨cd,eq.trans (by rw [orthogonal_orthogonal_eq_closure]),eq.trans ?_⟩
  have e : E ↔ R ≤ H ∧ H ≤ Rᗮᗮ := by
    unfold E
    rw [← le_iff_integral_one_mul_mul_eq_zero R H, le_iff_integral_one_mul_mul_eq_zero H Rᗮᗮ,
      triorthogonal_eq_orthogonal]
  rw [e]
  exact ⟨fun h => ⟨(le_orthogonal_orthogonal R).trans h.ge,h.le⟩,
    fun h => le_antisymm h.2 ((orthogonal_orthogonal_monotone h.1).trans
      (orthogonal_orthogonal H).le)⟩

/-! ## Common conditional expectations -/

include ac in
/-- Conditional means vanish under all alternatives iff every bounded retained test
gives zero against every ratio in the span. Indicators suffice for the reverse implication. -/
theorem common_condExp_zero_iff (hm : m ≤ mΩ) (X : Lp ℝ 2 μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    (∀ i, (ν i)[X | m] =ᵐ[ν i] 0) ↔ ∀ r ∈ R, ∀ u ∈ lpMeas ℝ ℝ m 2 μ,
      MemLp u ⊤ μ → (∫ x, r x * u x * X x ∂μ) = 0 := by
  intro R
  have int (i : Θ) (g : Ω → ℝ) (hg : MemLp g 2 μ) : Integrable g (ν i) :=
    (integrable_toReal_rnDeriv_mul_iff (ac i)).mp
      (memLp_one_iff_integrable.mp ((h2 i).fun_mul hg))
  constructor
  · intro h r hr u hu hb
    have hp : MemLp (fun x => u x * X x) 2 μ := hb.fun_mul (Lp.memLp X)
    refine (integral_mul_zero_forall_iff ν ac h2 u X hp).mp (fun i => ?_) r hr
    obtain ⟨g,hg,e⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
    have hmeas : AEStronglyMeasurable[m] u (ν i) := ⟨g,hg,(ac i).ae_eq e⟩
    have eq := condExp_mul_of_aestronglyMeasurable_left (g := ⇑X) hmeas (int i _ hp)
      (int i _ (Lp.memLp X))
    change ∫ x, (⇑u * ⇑X) x ∂ν i = 0
    rw [← integral_condExp hm (f := ⇑u * ⇑X),integral_congr_ae eq]
    simpa using integral_congr_ae (Filter.EventuallyEq.mul
      (Filter.EventuallyEq.refl (ae (ν i)) (⇑u)) (h i))
  · intro h i
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (int i _ (Lp.memLp X))
      (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable
    intro s hs _
    let b := (memLp_const (p:=2) (μ:=μ) (1:ℝ)).indicator (hm s hs).nullMeasurableSet
    have hu : b.toLp _ ∈ lpMeas ℝ ℝ m 2 μ :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,stronglyMeasurable_const.indicator hs,b.coeFn_toLp⟩
    have hb : MemLp (b.toLp _) ⊤ μ := (memLp_congr_ae b.coeFn_toLp).mpr
      ((memLp_const _).indicator (hm s hs).nullMeasurableSet)
    have t := (integral_mul_zero_forall_iff ν ac h2 (b.toLp _) X (hb.fun_mul (Lp.memLp X))).mpr
      (fun r hr => h r hr _ hu hb) i
    rw [show (∫ x in s, (0 : Ω → ℝ) x ∂ν i) = 0 from integral_zero ..,
      ← t,← integral_indicator (hm s hs)]
    apply integral_congr_ae
    filter_upwards [(ac i).ae_eq b.coeFn_toLp] with x hx
    by_cases a : x ∈ s <;> simp [hx,a]

include ac in
/-- A retained `Y` is a common conditional expectation of `X` iff its residual
passes all bounded tests. Each almost sure equality uses the corresponding law `ν i`. -/
theorem common_condExp_iff (hm : m ≤ mΩ) (X Y : Lp ℝ 2 μ) :
    let R := span ℝ (Set.range fun i => (h2 i).toLp _)
    let H := lpMeas ℝ ℝ m 2 μ
    (Y ∈ H ∧ ∀ i, (ν i)[X | m] =ᵐ[ν i] Y) ↔
      Y ∈ H ∧ ∀ r ∈ R, ∀ u ∈ H, MemLp u ⊤ μ →
        (∫ x, r x * u x * (X x - Y x) ∂μ) = 0 := by
  intro R H
  refine and_congr_right fun hy => ?_
  refine Iff.trans ?_ ((common_condExp_zero_iff ν ac h2 hm (X-Y)).trans ?_)
  · refine forall_congr' fun i => ?_
    have int (g : Lp ℝ 2 μ) : Integrable (⇑g) (ν i) :=
      (integrable_toReal_rnDeriv_mul_iff (ac i)).mp
        (memLp_one_iff_integrable.mp ((h2 i).fun_mul (Lp.memLp g)))
    obtain ⟨g,hg,e⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hy
    have eq := condExp_of_aestronglyMeasurable' hm ⟨g,hg,(ac i).ae_eq e⟩ (int Y)
    have es := (condExp_congr_ae ((ac i).ae_eq (Lp.coeFn_sub X Y)) (m:=m)).trans
      (condExp_sub (int X) (int Y) m)
    refine ⟨fun h => es.trans ?_,fun h => ?_⟩
    · filter_upwards [h,eq] with x hx he
      simp [hx,he]
    · filter_upwards [es.symm.trans h,eq] with x hx he
      simpa [he,sub_eq_zero] using hx
  · refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun u =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    apply iff_of_eq
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub X Y] with x hx
    rw [hx]
    rfl

end GeometryOfInformation.Likelihood
