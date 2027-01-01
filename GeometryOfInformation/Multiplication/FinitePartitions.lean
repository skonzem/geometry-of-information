module
public import GeometryOfInformation.Multiplication.Products

/-! # Cells of a finite-dimensional space closed under multiplication

Evaluate an orthonormal basis at an outcome. The resulting vector is nonzero
almost surely because the space contains the constant one. Symmetry of the
triple products forces distinct such vectors to be orthogonal. This bounds
the number of cells above by the dimension. Their indicators span the space,
giving the reverse bound and excluding null cells.

For the orthogonality argument see Attal and Émery (1994),
*Équations de structure pour des martingales vectorielles*, Proposition 1.
Their Theorem 2 gives the probabilities in centered coordinates.
-/

public section
namespace GeometryOfInformation.Multiplication
open MeasureTheory Finset Submodule
open scoped RealInnerProductSpace
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]

private theorem orthogonal_rows (A : I → I → I → ℝ) (h : ∀ i j k, A i j k = A i k j)
    (x y : EuclideanSpace ℝ I) (hne : x ≠ y)
    (hx : ∀ i j, x i * x j = ∑ k, A i j k * x k)
    (hy : ∀ i j, y i * y j = ∑ k, A i j k * y k) : ⟪x,y⟫ = 0 := by
  by_contra ne
  apply hne
  apply PiLp.ext
  intro i
  apply mul_right_cancel₀ ne
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, Finset.mul_sum]
  calc
    ∑ j, x i * (x j * y j) = ∑ j, ∑ k, A i j k * x k * y j := by
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, hx, Finset.sum_mul]
    _ = ∑ k, y i * (x k * y k) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [mul_comm (x k) (y k), ← mul_assoc, hy, Finset.sum_mul]
      exact sum_congr rfl fun j _ => by rw [h i j k, mul_right_comm]

private theorem basis_expansion (V : Submodule ℝ (Lp ℝ 2 μ))
    (b : OrthonormalBasis I ℝ V) (X : Lp ℝ 2 μ) (hx : X ∈ V) :
    ∀ᵐ x ∂μ, X x = ∑ i, ⟪(b i).val,X⟫ * (b i).val x := by
  have e := congrArg (fun f : V => f.val) (b.sum_repr' ⟨X,hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] at e
  have hs := Lp.coeFn_finsetSum univ (fun i => ⟪(b i).val,X⟫ • (b i).val)
  rw [e] at hs
  filter_upwards [hs,ae_all_iff.mpr fun i => Lp.coeFn_smul ⟪(b i).val,X⟫ (b i).val] with x h k
  rw [h, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rw [k]; rfl

variable [IsProbabilityMeasure μ]

theorem memLp_of_finite (T : Ω → I) (hm : ∀ i, MeasurableSet {x | T x = i})
    (g : I → ℝ) (p : ENNReal) : MemLp (fun x => g (T x)) p μ := by
  classical
  have e : (fun x => g (T x)) =
      fun x => ∑ i, {y | T y = i}.indicator (fun _ => g i) x := by
    funext x
    simp [Set.indicator]
  rw [e]
  exact memLp_finsetSum _ fun i _ => (memLp_const _).indicator (hm i).nullMeasurableSet

private theorem factor_span (T : Ω → I) (hm : ∀ i, MeasurableSet {x | T x = i})
    (V : Submodule ℝ (Lp ℝ 2 μ)) (card : Fintype.card I ≤ Module.finrank ℝ V)
    (sub : ∀ X ∈ V, ∃ g : I → ℝ, ∀ᵐ x ∂μ, X x = g (T x)) :
    Fintype.card I = Module.finrank ℝ V ∧ (∀ i, 0 < μ {x | T x = i}) ∧
    ∀ X : Lp ℝ 2 μ, X ∈ V ↔ ∃ g : I → ℝ, ∀ᵐ x ∂μ, X x = g (T x) := by
  classical
  let b := fun i => indicatorConstLp 2 (hm i) (measure_ne_top μ _) (1:ℝ)
  let W := span ℝ (Set.range b)
  have inc (X : Lp ℝ 2 μ) (h : ∃ g : I → ℝ, ∀ᵐ x ∂μ, X x = g (T x)) : X ∈ W := by
    obtain ⟨g,hg⟩ := h
    have eq : X = ∑ i, g i • b i := by
      have hb (i) : ∀ᵐ x ∂μ, (g i • b i) x = if T x = i then g i else 0 := by
        filter_upwards [Lp.coeFn_smul (g i) (b i),
          (show ⇑(b i) =ᵐ[μ] {x | T x = i}.indicator (fun _ => (1:ℝ)) from
            indicatorConstLp_coeFn)] with x hs hi
        simp [hs,hi,Set.indicator]
      apply Lp.ext
      filter_upwards [hg,Lp.coeFn_finsetSum univ (fun i => g i • b i),
        ae_all_iff.mpr hb] with x hx es hi
      rw [hx,es,Finset.sum_apply]
      simp [hi]
    rw [eq]
    exact W.sum_mem fun i _ => W.smul_mem _ (subset_span ⟨i,rfl⟩)
  have le : V ≤ W := fun X h => inc X (sub X h)
  have : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  have li : LinearIndependent ℝ b :=
    linearIndependent_iff_card_le_finrank_span.mpr (card.trans (Submodule.finrank_mono le))
  have eq : V = W := Submodule.eq_of_le_of_finrank_le le
    ((finrank_range_le_card b).trans card)
  have rank : Module.finrank ℝ W = Fintype.card I := finrank_span_eq_card li
  refine ⟨by rw [eq,rank],
    ?_, fun X => ⟨sub X,fun h => eq.symm ▸ inc X h⟩⟩
  intro i
  by_contra! h
  have off : ∀ᵐ x ∂μ, T x ≠ i := by
    rw [ae_iff]
    simpa using nonpos_iff_eq_zero.mp h
  apply li.ne_zero i
  apply Lp.ext
  filter_upwards [off, show ⇑(b i) =ᵐ[μ] {x | T x = i}.indicator (fun _ => (1:ℝ)) from
    indicatorConstLp_coeFn] with x hi e
  simp [e,hi]

/-- The basis evaluations satisfy all multiplication identities on one conull set. -/
private theorem rows (V : Submodule ℝ (Lp ℝ 2 μ))
    (one : Lp.const 2 μ 1 ∈ V)
    (mul : ∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x)
    (b : OrthonormalBasis I ℝ V) :
    ∃ s : Set (EuclideanSpace ℝ I),
      (∀ u ∈ s, u ≠ 0) ∧ (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ⟪u, v⟫ = 0) ∧
      ∀ᵐ x ∂μ, WithLp.toLp 2 (fun i => (b i).val x) ∈ s := by
  let v := fun i => (b i).val
  let A := fun i j k => statisticalMultiplicationTensor μ (v i) (v j) (v k)
  have sym (i j k) : A i j k = A i k j := by
    apply integral_congr_ae
    exact .of_forall fun _ => mul_right_comm _ _ _
  let s := {u : EuclideanSpace ℝ I | u ≠ 0 ∧ ∀ i j, u i * u j = ∑ k, A i j k * u k}
  refine ⟨s, fun _ hu => hu.1,
    fun u hu v hv e => orthogonal_rows A sym u v e hu.2 hv.2, ?_⟩
  have prod (i j : I) : ∀ᵐ x ∂μ, v i x * v j x = ∑ k, A i j k * v k x := by
    obtain ⟨Z,hZ,e⟩ := mul (v i) (b i).property (v j) (b j).property
    filter_upwards [e,basis_expansion V b Z hZ] with x h eq
    rw [← h,eq]
    apply sum_congr rfl
    intro k _
    rw [real_inner_comm Z, ← integral_mul_mul_eq_inner e]
  filter_upwards [basis_expansion V b _ one,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (prod i)] with x eq h
  refine ⟨?_,h⟩
  intro zero
  have z (i : I) : (b i).val x = 0 := congrArg (fun u : EuclideanSpace ℝ I => u i) zero
  simp [z] at eq

/-- For almost every evaluation row, the corresponding cell indicator is a
normalized inner product. Its mean is the reciprocal squared row norm.
The constant function need only belong to the space, since it can be
expanded in any orthonormal basis. -/
theorem row_indicator_and_probability (V : Submodule ℝ (Lp ℝ 2 μ))
    (one : Lp.const 2 μ 1 ∈ V)
    (mul : ∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x)
    (b : OrthonormalBasis I ℝ V) :
    let r := fun x => WithLp.toLp 2 (fun i => (b i).val x)
    ∀ᵐ x ∂μ, (∀ᵐ y ∂μ, {z | r z = r x}.indicator (fun _ => (1 : ℝ)) y =
      ⟪r x, r y⟫ / ‖r x‖ ^ 2) ∧ μ.real {y | r y = r x} = 1 / ‖r x‖ ^ 2 := by
  intro r
  obtain ⟨s, ne, orth, h⟩ := rows V one mul b
  have hr : Measurable r :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable.comp
      (Measurable.of_eval fun i => (Lp.stronglyMeasurable (b i).val).measurable)
  filter_upwards [h, basis_expansion V b _ one] with x hx hx1
  have ind : ∀ᵐ y ∂μ, {z | r z = r x}.indicator (fun _ => (1 : ℝ)) y =
      ⟪r x, r y⟫ / ‖r x‖ ^ 2 := by
    filter_upwards [h] with y hy
    by_cases e : r y = r x
    · rw [Set.indicator_of_mem e, e, real_inner_self_eq_norm_sq,
        div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (ne _ hx)))]
    · rw [Set.indicator_of_notMem e, orth _ hx _ hy (Ne.symm e), zero_div]
  refine ⟨ind, ?_⟩
  have avg : (∫ y, ⟪r x, r y⟫ ∂μ) = 1 := by
    simp only [PiLp.inner_apply, Real.inner_apply]
    change (∫ y, ∑ i, (b i).val x * (b i).val y ∂μ) = 1
    rw [integral_finsetSum _ (fun i _ =>
      ((Lp.memLp (b i).val).integrable (by norm_num)).const_mul ((b i).val x))]
    refine Eq.trans ?_ (hx1.symm.trans (by simp))
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul, mul_comm, ← integral_one_mul_mul]
    simp
  rw [← integral_indicator_one (measurableSet_eq_fun hr measurable_const)]
  refine (integral_congr_ae ind).trans ?_
  rw [integral_div, avg]

/-- A unital space closed under multiplication consists of all functions
of a statistic with one positive cell per dimension. -/
theorem exists_finite_partition (V : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ V]
    (one : Lp.const 2 μ 1 ∈ V)
    (mul : ∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x) :
    ∃ T : Ω → Fin (Module.finrank ℝ V), Measurable T ∧ (∀ i, 0 < μ {x | T x = i}) ∧
      V = lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ := by
  classical
  let b := stdOrthonormalBasis ℝ V
  let row := fun x => WithLp.toLp 2 (fun i => (b i).val x)
  obtain ⟨s, ne, orth, h⟩ := rows V one mul b
  have li : LinearIndependent ℝ (Subtype.val : s → _) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ne _ i.property)
      (fun i j e => orth _ i.property _ j.property (fun eq => e (Subtype.ext eq)))
  let : Finite s := li.finite
  let : Fintype s := Fintype.ofFinite s
  have card : Fintype.card s ≤ Module.finrank ℝ V := by
    simpa using li.fintype_card_le_finrank
  -- Assign exceptional outcomes to one of the available rows.
  obtain ⟨a,ha⟩ := h.exists
  let u := fun x => if row x ∈ s then row x else row a
  have hu (x : Ω) : u x ∈ s := by
    unfold u
    split
    · assumption
    · exact ha
  let T : Ω → s := fun x => ⟨u x,hu x⟩
  have hr : Measurable row :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable.comp
      (Measurable.of_eval fun i => (Lp.stronglyMeasurable (b i).val).measurable)
  have ht : Measurable T := by
    have hs : MeasurableSet s := (Set.toFinite s).measurableSet
    exact (Measurable.ite (hr hs) hr measurable_const).subtype_mk
  have sub (X) (hx : X ∈ V) : ∃ g : s → ℝ, ∀ᵐ x ∂μ, X x = g (T x) := by
    refine ⟨fun i => ∑ j, ⟪(b j).val,X⟫ * i.val j, ?_⟩
    filter_upwards [h,basis_expansion V b X hx] with x mem e
    have r : (T x).val = row x := ite_eq_left mem
    rw [r]
    exact e
  obtain ⟨eq,hp,hf⟩ := factor_span T (fun i => ht (measurableSet_singleton i)) V card sub
  let e := Fintype.equivFinOfCardEq eq
  refine ⟨e ∘ T,(measurable_of_finite e).comp ht,fun i => ?_,?_⟩
  · simpa only [Function.comp_apply, ← e.eq_symm_apply] using hp (e.symm i)
  · ext X
    rw [hf,mem_lpMeas_iff_aestronglyMeasurable,measurable_iff_factors]
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨g ∘ e.symm,measurable_of_finite _,?_⟩
      filter_upwards [hg] with x hx
      simp [hx]
    · rintro ⟨g,_,hg⟩
      exact ⟨g ∘ e,hg⟩

/-- For a finite-dimensional subspace of L⁴, the orthogonal tests detect
closure under multiplication. With the constant one, this characterizes
the spaces of functions of finite statistics. -/
theorem finite_partition_iff (V : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ V]
    (h4 : ∀ X ∈ V, MemLp X 4 μ) :
    let A := ∃ T : Ω → Fin (Module.finrank ℝ V), Measurable T ∧
      (∀ i, 0 < μ {x | T x = i}) ∧ V = lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 μ
    let M := Lp.const 2 μ 1 ∈ V ∧
      ∀ X ∈ V, ∀ Y ∈ V, ∃ Z ∈ V, ∀ᵐ x ∂μ, Z x = X x * Y x
    let Z := Lp.const 2 μ 1 ∈ V ∧
      ∀ X ∈ V, ∀ Y ∈ V, ∀ W ∈ Vᗮ, statisticalMultiplicationTensor μ X Y W = 0
    (A ↔ M) ∧ (M ↔ Z) ∧ (A ↔ Z) := by
  intro A M Z
  have am : A ↔ M := by
    constructor
    · rintro ⟨T,_,_,e⟩
      have char (X : Lp ℝ 2 μ) : X ∈ V ↔ ∃ g : Fin (Module.finrank ℝ V) → ℝ,
          Measurable g ∧ X =ᵐ[μ] g ∘ T := by
        conv_lhs => rw [e,mem_lpMeas_iff_aestronglyMeasurable,measurable_iff_factors]
      refine ⟨(char _).mpr ⟨fun _ => 1,measurable_const,Lp.coeFn_const _ _ _⟩,?_⟩
      intro X hx Y hy
      obtain ⟨a,ha,ea⟩ := (char _).mp hx
      obtain ⟨b,hb,eb⟩ := (char _).mp hy
      have h := memLp_mul_of_memLp_four (h4 _ hx) (h4 _ hy)
      refine ⟨h.toLp _,(char _).mpr ⟨a*b,ha.mul hb,?_⟩,h.coeFn_toLp⟩
      filter_upwards [ea,eb,h.coeFn_toLp] with x e1 e2 e3
      simp [e3,e1,e2]
    · rintro ⟨one,mul⟩
      exact exists_finite_partition V one mul
  have mz : M ↔ Z := and_congr_right fun _ => mul_closed_iff V h4
  exact ⟨am,mz,am.trans mz⟩

end GeometryOfInformation.Multiplication
