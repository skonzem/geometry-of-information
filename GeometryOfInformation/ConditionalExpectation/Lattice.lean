module
public import GeometryOfInformation.Multiplication.Products

/-! # Recognizing the L² space of a sub-σ-algebra by closure under maxima -/

public section

namespace GeometryOfInformation.ConditionalExpectation

open MeasureTheory Submodule Filter Topology

variable {Ω : Type} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {V : Submodule ℝ (Lp ℝ 2 μ)} {f g : Ω → ℝ}

/-- `Represents V f` means that `f` agrees almost everywhere with some element of `V`. -/
@[expose] def Represents (V : Submodule ℝ (Lp ℝ 2 μ)) (f : Ω → ℝ) : Prop :=
  ∃ X ∈ V, X =ᵐ[μ] f

namespace Represents

/-- Every representative is square-integrable. -/
theorem memLp (h : Represents V f) : MemLp f 2 μ := by
  obtain ⟨X, _, e⟩ := h
  exact (memLp_congr_ae e).mp (Lp.memLp X)

/-- The L² class of a representative belongs to the subspace. -/
theorem mem {X : Lp ℝ 2 μ} (h : Represents V f) (e : X =ᵐ[μ] f) : X ∈ V := by
  obtain ⟨Y, hy, d⟩ := h
  rwa [Lp.ext (e.trans d.symm)]

/-- Almost everywhere equality preserves representation. -/
theorem congr (h : Represents V f) (e : f =ᵐ[μ] g) : Represents V g := by
  obtain ⟨X, hx, d⟩ := h
  exact ⟨X, hx, d.trans e⟩

/-- Representatives are closed under subtraction. -/
theorem sub (hf : Represents V f) (hg : Represents V g) : Represents V (fun x => f x - g x) := by
  obtain ⟨X, hx, d⟩ := hf
  obtain ⟨Y, hy, e⟩ := hg
  exact ⟨_, V.sub_mem hx hy, (Lp.coeFn_sub _ _).trans (d.sub e)⟩

/-- Representatives are closed under scalar multiplication. -/
theorem scale (hf : Represents V f) (a : ℝ) : Represents V (fun x => a * f x) := by
  obtain ⟨X, hx, d⟩ := hf
  refine ⟨_, V.smul_mem a hx, ?_⟩
  filter_upwards [Lp.coeFn_smul a X, d] with x h e
  simp [h, e]

/-- Closure under suprema gives closure of representatives under pointwise maxima. -/
theorem sup (hf : Represents V f) (hg : Represents V g)
    (lat : ∀ X ∈ V, ∀ Y ∈ V, X ⊔ Y ∈ V) : Represents V (fun x => max (f x) (g x)) := by
  obtain ⟨X, hx, d⟩ := hf
  obtain ⟨Y, hy, e⟩ := hg
  refine ⟨_, lat _ hx _ hy, ?_⟩
  filter_upwards [Lp.coeFn_sup X Y, d, e] with x h a b
  rw [h, Pi.sup_apply, a, b]

/-- Dominated pointwise limits stay in a closed subspace. -/
theorem of_dominated_limit (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    {F : ℕ → Ω → ℝ} (hF : ∀ n, Represents V (F n)) (hf : MemLp f 2 μ)
    {B : Ω → ℝ} (hb : MemLp B 2 μ) (bd : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ B x)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : Represents V f := by
  have t := Multiplication.mem_closure_iff V f (fun _ => 1)
  simp only [Multiplication.statisticalMultiplicationTensor, mul_one, hc.submodule_topologicalClosure_eq] at t
  apply t.mpr
  refine ⟨hf, fun Y hy => ?_⟩
  have zero (n) : (∫ x, F n x * Y x ∂μ) = 0 := by
    have e := Multiplication.mem_closure_iff V (F n) (fun _ => 1)
    simp only [Multiplication.statisticalMultiplicationTensor, mul_one, hc.submodule_topologicalClosure_eq] at e
    exact (e.mp (hF n)).2 Y hy
  have h : Tendsto (fun n => ∫ x, F n x * Y x ∂μ) atTop (𝓝 (∫ x, f x * Y x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |B x * Y x|)
      (fun n => (hF n).memLp.aestronglyMeasurable.mul (Lp.memLp Y).aestronglyMeasurable)
      (hb.integrable_mul (Lp.memLp Y)).abs ?_ ?_
    · intro n
      filter_upwards [bd n] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _)
    · filter_upwards [lim] with x hx
      exact hx.mul_const _
  simp_rw [zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- A subspace containing one represents every constant. -/
theorem const [IsFiniteMeasure μ] (one : Lp.const 2 μ 1 ∈ V) (a : ℝ) :
    Represents V (fun _ => a) := by
  have h : Represents V (fun _ => 1) := ⟨_, one, Lp.coeFn_const _ _ _⟩
  simpa using h.scale a

end Represents

variable [IsFiniteMeasure μ]

private theorem indicator_limit (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    {s : Set Ω} (hs : MeasurableSet s) {F : ℕ → Ω → ℝ} (hF : ∀ n, Represents V (F n))
    (bd : ∀ n x, |F n x| ≤ 1)
    (lim : ∀ x, ∀ᶠ n in atTop, F n x = s.indicator (fun _ => 1) x) :
    Represents V (s.indicator (fun _ => 1)) :=
  Represents.of_dominated_limit hc hF ((memLp_const _).indicator hs.nullMeasurableSet)
    (memLp_const (1 : ℝ)) (fun n => .of_forall (bd n))
    (.of_forall fun x => tendsto_const_nhds.congr' ((lim x).mono fun _ e => e.symm))

private theorem event_union (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    (lat : ∀ X ∈ V, ∀ Y ∈ V, X ⊔ Y ∈ V)
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n) ∧ Represents V ((s n).indicator (fun _ => 1))) :
    Represents V ((⋃ i, s i).indicator (fun _ => 1)) := by
  classical
  let u (t : Finset ℕ) := ⋃ j ∈ t, s j
  have h (t : Finset ℕ) : Represents V ((u t).indicator (fun _ => 1)) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [u, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.indicator_empty]
      exact ⟨_, V.zero_mem, Lp.coeFn_zero ..⟩
    | @insert i t _ ih =>
      refine (((hs i).2).sup ih lat).congr (.of_forall fun x => ?_)
      have e : u (insert i t) = s i ∪ u t := by simp [u]
      rw [e]
      by_cases a : x ∈ s i <;> by_cases b : x ∈ u t <;> simp [Set.indicator, a, b]
  refine indicator_limit hc (MeasurableSet.iUnion fun n => (hs n).1)
    (fun n => h (Finset.range n)) ?_ ?_
  · intro n x
    by_cases hx : x ∈ u (Finset.range n) <;> simp [Set.indicator, hx]
  · intro x
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      filter_upwards [eventually_gt_atTop i] with n hn
      have a : x ∈ u (Finset.range n) := Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hn, hi⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem a]
    · filter_upwards with n
      have a : x ∉ u (Finset.range n) := by
        intro e
        obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp e
        exact hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem a]

private theorem threshold (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    (one : Lp.const 2 μ 1 ∈ V) (lat : ∀ X ∈ V, ∀ Y ∈ V, X ⊔ Y ∈ V)
    (X : Lp ℝ 2 μ) (hX : X ∈ V) (a : ℝ) :
    Represents V ((X ⁻¹' Set.Ioi a).indicator (fun _ => 1)) := by
  let g := fun x => max (X x - a) 0
  have h : Represents V X := ⟨X, hX, .rfl⟩
  have hg : Represents V g := (h.sub (Represents.const one a)).sup (Represents.const one 0) lat
  let F := fun (n : ℕ) x => 1 - max (1 - n * g x) 0
  have hr (n) : Represents V (F n) := (Represents.const one 1).sub
    (((Represents.const one 1).sub (hg.scale n)).sup (Represents.const one 0) lat)
  refine indicator_limit hc ((Lp.stronglyMeasurable X).measurable measurableSet_Ioi) hr ?_ ?_
  · intro n x
    have nn : 0 ≤ (n : ℝ) * g x := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    have u : max (1 - n * g x) 0 ≤ 1 := max_le (sub_le_self _ nn) zero_le_one
    unfold F
    rw [abs_of_nonneg (sub_nonneg.mpr u)]
    exact sub_le_self _ (le_max_right _ _)
  · intro x
    by_cases e : a < X x
    · have pos : 0 < g x := lt_max_of_lt_left (sub_pos.mpr e)
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / g x)
      filter_upwards [eventually_ge_atTop k] with n hn
      have b : 1 ≤ (n : ℝ) * g x := (div_le_iff₀ pos).mp (hk.le.trans (by exact_mod_cast hn))
      rw [Set.indicator_of_mem (show x ∈ X ⁻¹' Set.Ioi a from e)]
      simp [F, max_eq_right (sub_nonpos.mpr b)]
    · filter_upwards with n
      rw [Set.indicator_of_notMem (show x ∉ X ⁻¹' Set.Ioi a from e)]
      simp [F, g, max_eq_right (sub_nonpos.mpr (le_of_not_gt e))]

@[instance_reducible] private def events (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    (one : Lp.const 2 μ 1 ∈ V) (lat : ∀ X ∈ V, ∀ Y ∈ V, X ⊔ Y ∈ V) :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet s ∧ Represents V (s.indicator (fun _ => 1))
  measurableSet_empty := ⟨MeasurableSet.empty, by
    rw [Set.indicator_empty]
    exact ⟨_, V.zero_mem, Lp.coeFn_zero ..⟩⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by
    refine ((Represents.const one 1).sub hs.2).congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]⟩
  measurableSet_iUnion s hs :=
    ⟨MeasurableSet.iUnion fun n => (hs n).1, event_union hc lat s hs⟩

omit [IsFiniteMeasure μ] in
/-- A closed subspace containing the event indicators contains every square-integrable
observable measurable for those events. -/
theorem lpMeas_le_of_indicators (hc : IsClosed (V : Set (Lp ℝ 2 μ)))
    (hm : m ≤ mΩ) (ind : ∀ s, MeasurableSet[m] s → Represents V (s.indicator (fun _ => 1))) :
    @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ ≤ V := by
  intro X hx
  refine Lp.induction_stronglyMeasurable hm (by simp) (fun f => f ∈ V) ?_ ?_
    (hc.preimage continuous_subtypeVal) X (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine ((ind s hs).scale c).mem ?_
    apply Filter.EventuallyEq.trans indicatorConstLp_coeFn
    filter_upwards with x
    by_cases h : x ∈ s <;> simp [Set.indicator, h]
  · exact fun _ _ _ _ _ _ _ hf hg => V.add_mem hf hg

/-- Infinite-dimensional realization on any finite measure space. A subspace is
the full L² space of a sub-σ-algebra exactly when it is closed, contains one,
and is closed under pairwise maxima. No countability assumption is made. -/
theorem exists_lpMeas_iff_closed_unital_sup (V : Submodule ℝ (Lp ℝ 2 μ)) :
    (∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ V = @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) ↔
      IsClosed (V : Set (Lp ℝ 2 μ)) ∧ Lp.const 2 μ 1 ∈ V ∧
      ∀ X ∈ V, ∀ Y ∈ V, X ⊔ Y ∈ V := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨isClosed_aestronglyMeasurable hm,
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        (aestronglyMeasurable_const.congr (Lp.coeFn_const _ _ _).symm), ?_⟩
    intro X hx Y hy
    obtain ⟨f, hf, e⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
    obtain ⟨g, hg, d⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hy
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f ⊔ g, hf.sup hg, ?_⟩
    filter_upwards [Lp.coeFn_sup X Y, e, d] with x p q r
    rw [p, Pi.sup_apply, q, r, Pi.sup_apply]
  · rintro ⟨hc, one, lat⟩
    have hm : events hc one lat ≤ mΩ := fun _ hs => hs.1
    refine ⟨events hc one lat, hm, le_antisymm ?_ (lpMeas_le_of_indicators hc hm fun _ hs => hs.2)⟩
    intro X hx
    have meas : Measurable[events hc one lat] X := measurable_of_Ioi fun a =>
      ⟨(Lp.stronglyMeasurable X).measurable measurableSet_Ioi, threshold hc one lat X hx a⟩
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr meas.aestronglyMeasurable

end GeometryOfInformation.ConditionalExpectation
