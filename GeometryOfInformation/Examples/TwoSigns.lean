/-
Adapted from the four-square example in Scott R. Konzem,
"On a Multiplication Tensor Associated with a Probability Space".
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two signs under three laws

The four outcomes in the paper are ordered `++`, `+-`, `-+`, `--`, with
`true` denoting a positive sign. The third law moves from R to Q as
`ε` goes from zero to `1/50`. Loss and projection use Q at this endpoint.
-/

public section
noncomputable section
namespace GeometryOfInformation.Examples.TwoSigns

abbrev Pair := Bool × Bool
def X (w : Pair) : ℝ := if w.1 then 1 else -1
def Y (w : Pair) : ℝ := if w.2 then 1 else -1
def V (w : Pair) : ℝ := X w + 2 * Y w

/-- The laws P (`none`), L (`some false`) and the path R to Q (`some true`). -/
def laws (ε : ℝ) : Option Bool → Pair → ℝ
  | none, _ => 1/4
  | some false, w => (1 - X w * Y w / 2) / 4
  | some true, w => (1 + X w * Y w / 2 + ε * (2 * X w - Y w)) / 4

open Finset in
/-- Finite expectation as a linear functional. -/
def E (p : Pair → ℝ) : (Pair → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, p i * f i
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- A function of the statistic with zero mean under every law must vanish. -/
def Complete {S : Type*} (q : Option Bool → Pair → ℝ) (A : Pair → S) : Prop :=
  ∀ g : Pair → ℝ, (∀ i j, A i = A j → g i = g j) → (∀ θ, E (q θ) g = 0) → g = 0

/-- Use the likelihood criterion for sufficiency. For `q = laws ε`,
the reference `q none` is uniform and belongs to the family. -/
def Sufficient {S : Type*} (q : Option Bool → Pair → ℝ) (A : Pair → S) : Prop :=
  ∀ θ i j, A i = A j → q θ i / q none i = q θ j / q none j

theorem laws_positive_sum_one {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1/50) (θ : Option Bool) :
    (∀ w, 0 < laws ε θ w) ∧ E (laws ε θ) 1 = 1 := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> rcases θ with _|(_|_) <;> norm_num [laws,X,Y] <;> linarith
  · rcases θ with _|(_|_) <;> norm_num [E,Fintype.sum_prod_type,laws,X,Y]
    ring

/-- After the first two means vanish, the opposite corners cancel in pairs.
The third mean then leaves precisely the multiples of X + 2Y. -/
theorem zero_means_iff {ε : ℝ} (he : ε ≠ 0) (g : Pair → ℝ) :
    (∀ θ, E (laws ε θ) g = 0) ↔ ∃ c : ℝ, ∀ w, g w = c * V w := by
  constructor
  · intro h
    have a := h none
    have b := h (some false)
    have d := h (some true)
    norm_num [E,Fintype.sum_prod_type,laws,X,Y] at a b d
    have e : g (true,true) - g (false,false) +
        3 * (g (true,false) - g (false,true)) = 0 := by
      apply (mul_eq_zero.mp (show ε * (g (true,true) - g (false,false) +
        3 * (g (true,false) - g (false,true))) = 0 by linarith)).resolve_left he
    refine ⟨g (false,true),?_⟩
    rintro ⟨_|_,_|_⟩ <;> norm_num [V,X,Y] <;> linarith
  · rintro ⟨c,h⟩ θ
    rcases θ with _|(_|_) <;> simp [E,Fintype.sum_prod_type,laws,h,V,X,Y] <;> ring

/-- Every proper coarsening is complete because V separates the four corners.
Conversely even the last ratio alone separates them, so sufficiency requires
the whole observation. -/
theorem classify_statistics {ε : ℝ} (lo : 0 < ε) (hi : ε ≤ 1/50) {S : Type*} (A : Pair → S) :
    (Complete (laws ε) A ↔ ¬ Function.Injective A) ∧
    (Sufficient (laws ε) A ↔ Function.Injective A) := by
  constructor
  · constructor
    · intro hc inj
      have z := hc V (fun i j h => congrArg V (inj h))
        ((zero_means_iff lo.ne' V).mpr ⟨1,fun _ => (one_mul _).symm⟩)
      have := congrFun z (true,true)
      norm_num [V,X,Y] at this
    · intro hn g hg hz
      obtain ⟨c,hc⟩ := (zero_means_iff lo.ne' g).mp hz
      by_cases h : c = 0
      · funext w
        simp [hc,h]
      exfalso
      apply hn
      intro i j hij
      have eq := hg i j hij
      rw [hc,hc] at eq
      have e := mul_left_cancel₀ h eq
      rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;> norm_num [V,X,Y] at *
  · constructor
    · intro h i j hij
      have e := h (some true) i j hij
      rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
        norm_num [laws,X,Y] at e ⊢ <;> linarith
    · exact fun inj θ i j h => by rw [inj h]

/-- The sum (s = 1) and difference (s = -1) exchange completeness for
sufficiency precisely at the unperturbed law. -/
theorem sum_difference_criteria {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1/50)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let A := fun w => X w + s * Y w
    (Complete (laws ε) A ↔ ε ≠ 0) ∧ (Sufficient (laws ε) A ↔ ε = 0) := by
  intro A
  rcases lo.eq_or_lt with h|h
  · subst ε
    suffices ¬ Complete (laws 0) A ∧ Sufficient (laws 0) A by simpa
    constructor
    · intro hc
      have z := hc A (fun _ _ e => e) (by
        rintro (_|(_|_)) <;> norm_num [E,Fintype.sum_prod_type,laws,A,X,Y] <;> ring)
      have a := congrFun z (true,true)
      have b := congrFun z (true,false)
      norm_num [A,X,Y] at a b
      linarith
    · intro θ i j e
      have eq : X i * Y i = X j * Y j := by
        rcases hs with rfl|rfl <;> rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
          norm_num [A,X,Y] at e <;> norm_num [X,Y]
      rcases θ with _|(_|_) <;> simp [laws,eq]
  · have hn : ¬ Function.Injective A := by
      intro inj
      rcases hs with rfl|rfl
      · have := inj (a₁ := (true,false)) (a₂ := (false,true)) (by norm_num [A,X,Y])
        contradiction
      · have := inj (a₁ := (true,true)) (a₂ := (false,false)) (by norm_num [A,X,Y])
        contradiction
    rw [(classify_statistics h hi A).1,(classify_statistics h hi A).2]
    simp [hn,h.ne']

/-- Ratio of the perturbed law to the uniform reference. -/
def ratio (w : Pair) : ℝ := laws (1/50) (some true) w / laws (1/50) none w

/-- Mean squared error in predicting the likelihood ratio under the uniform law. -/
def loss (f : Pair → ℝ) : ℝ := E (laws (1/50) none) fun w => (ratio w - f w)^2

/-- Encode U = X − Y by sending 0, 2, −2 to 0, 1, 2 respectively. -/
def difference (w : Pair) : Fin 3 := if w.1 = w.2 then 0 else if w.1 then 1 else 2

def predict (i : Fin 3) : ℝ := if i = 0 then 3/2 else if i = 1 then 14/25 else 11/25

theorem loss_difference : loss (predict ∘ difference) = 1/5000 := by
  norm_num [loss, E, Fintype.sum_prod_type, ratio, laws, X, Y, predict, difference]

private theorem near {x : ℝ} (h : x^2 ≤ 4/5000) :
    -3/100 < x ∧ x < 3/100 := by
  constructor
  · nlinarith [sq_nonneg (x + 3/100)]
  · nlinarith [sq_nonneg (x - 3/100)]

/-- At this error level every prediction lies within .03 of its target.
Only the two agreements can share a symbol. -/
private theorem merge {S : Type*} [Fintype S] (hS : Fintype.card S ≤ 3)
    (Z : Pair → S) (g : S → ℝ) (h : loss (g ∘ Z) ≤ 1/5000) :
    Z (true,true) = Z (false,false) := by
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt Z (by
    simpa [Pair] using Nat.lt_succ_of_le hS)
  have close (w : Pair) := near (x := ratio w - g (Z w)) (by
    let e := fun z => (ratio z - g (Z z))^2
    change E (laws (1/50) none) e ≤ 1/5000 at h
    simp [E,Fintype.sum_prod_type,laws] at h
    change e w ≤ _
    have hn (z) : 0 ≤ e z := sq_nonneg _
    rcases w with ⟨_|_,_|_⟩ <;>
      linarith only [h, hn (false,false), hn (false,true), hn (true,false), hn (true,true)])
  have hx := close x
  have hy := close y
  rw [he] at hx
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    first | exact absurd rfl hxy | exact he | exact he.symm |
      (norm_num [ratio, laws, X, Y] at hx hy; linarith only [hx,hy])

/-- Among statistics with at most three symbols and arbitrary
decoders, the difference gives the unique optimal prediction on the four squares. -/
theorem optimal_three_values {S : Type*} [Fintype S] (hS : Fintype.card S ≤ 3)
    (Z : Pair → S) (g : S → ℝ) :
    1/5000 ≤ loss (g ∘ Z) ∧
      (loss (g ∘ Z) = 1/5000 ↔ g ∘ Z = predict ∘ difference) := by
  by_cases h : loss (g ∘ Z) ≤ 1/5000
  · have he := merge hS Z g h
    have decomposition : loss (g ∘ Z) = 1/5000 +
        (2*(g (Z (false,false)) - 3/2)^2 + (g (Z (true,false)) - 14/25)^2 +
         (g (Z (false,true)) - 11/25)^2)/4 := by
      norm_num [loss,E,Fintype.sum_prod_type,ratio,laws,X,Y,he]
      ring
    have ha := sq_nonneg (g (Z (false,false)) - 3/2)
    have hb := sq_nonneg (g (Z (true,false)) - 14/25)
    have hc := sq_nonneg (g (Z (false,true)) - 11/25)
    have eq : loss (g ∘ Z) = 1/5000 := by linarith
    refine ⟨eq.ge, fun _ => ?_, fun _ => eq⟩
    funext w
    rcases w with ⟨_|_,_|_⟩ <;> norm_num [predict,difference,he] <;>
      apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith
  · exact ⟨(lt_of_not_ge h).le, fun e => (h e.le).elim, fun e => by rw [e,loss_difference]⟩

def both (w : Pair) : ℝ := if w = (true,true) then 1 else 0

/-- Linear span of the ratios of L, P and Q with respect to P. -/
def ratioSpan : Submodule ℝ (Pair → ℝ) :=
  Submodule.span ℝ (Set.range fun θ => laws (1/50) θ / laws (1/50) none)

/-- Polynomial interpolation recovers the event of two positive signs. -/
theorem both_eq_polynomial (w : Pair) :
    both w = ((ratio w - 14/25) / (38/25 - 14/25)) *
      ((ratio w - 11/25) / (38/25 - 11/25)) *
      ((ratio w - 37/25) / (38/25 - 37/25)) := by
  rcases w with ⟨_|_,_|_⟩ <;> norm_num [both, ratio, laws, X, Y]

/-- The orthogonal projection onto the ratio span is the event indicator
minus 3/20 of the missing direction, with a negative entry at (-,+). -/
theorem projection_negative :
    let f := both - (3/20 : ℝ) • V
    f ∈ ratioSpan ∧ (∀ u ∈ ratioSpan, E (laws (1/50) none) (u * (both - f)) = 0) ∧
    f (false,true) = -3/20 := by
  intro f
  let r := fun θ => laws (1/50) θ / laws (1/50) none
  have mem (θ) : r θ ∈ ratioSpan := Submodule.subset_span ⟨θ,rfl⟩
  refine ⟨?_, ?_, by norm_num [f,both,V,X,Y]⟩
  · have eq : f = (5/2 : ℝ) • r (some true) + (2 : ℝ) • r (some false) -
        (17/4 : ℝ) • r none := by
      funext w
      rcases w with ⟨_|_,_|_⟩ <;> norm_num [f,both,V,X,Y,r,laws]
    rw [eq]
    exact ratioSpan.sub_mem (ratioSpan.add_mem (ratioSpan.smul_mem _ (mem _))
      (ratioSpan.smul_mem _ (mem _))) (ratioSpan.smul_mem _ (mem _))
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨θ,rfl⟩ := hx
      rcases θ with _|(_|_) <;> norm_num [E,Fintype.sum_prod_type,laws,f,both,V,X,Y]
    | zero => rw [zero_mul,map_zero]
    | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,zero_add]
    | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]

end GeometryOfInformation.Examples.TwoSigns
