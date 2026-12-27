/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerTime

/-! The difference property for returns on each tested progression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


def returns (J : E →L[ℝ] E) (X : Rot E) (i : ℕ) := 1/100 < bias J (X^i)
def strength (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :=
  |tau (P.starProjection*op (X^i))|

omit [DecidableEq (Rot E)] in
theorem strength_unit [Nontrivial E] (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :
    0 ≤ strength P X i ∧ strength P X i ≤ 1 :=
  ⟨abs_nonneg _,(tau_bound _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (norm_op _)))⟩

omit [FiniteDimensional ℝ E] in
theorem power_progression (big : 120000000 ≤ t) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t) (h : k ≤ orderCap t*orderCap t) :
    X^(r*k) ∈ normalRange D T q (heightN t (j+1)*n) :=
  range_le one (order_bound big lo (by omega) u h n) (range_pow one x _)

omit [FiniteDimensional ℝ E] in
theorem power_inside (big : 120000000 ≤ t) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t) :
    X^r ∈ normalRange D T q (heightN t (j+1)*n) := by
  have p : 0 < orderCap t := pow_pos (by omega : 0 < t) _
  simpa only [mul_one] using power_progression big one x lo u
    (show 1 ≤ orderCap t*orderCap t from Nat.mul_pos p p)

theorem HighLaw.step [Nontrivial E] (h : HighLaw D T J t n q) (s : ScalarList J K)
    (big : 120000000 ≤ t) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t l*n)) (lo : 3 ≤ l) (hi : l ≤ 140000)
    (u : r ≤ orderTime t) :
    ∀ i ≤ orderCap t*orderCap t, ∀ j < i,
      returns J X (r*i) → returns J X (r*j) → returns J X (r*(i-j)) := by
  intro i e j f a b
  have w (k : ℕ) (d : k ≤ orderCap t*orderCap t) (hit : returns J X (r*k)) :
      1-bias J (X^(r*k)) ≤ (1/100)^2 :=
    (h _ (range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l+1 ≤ 150000)))
      (power_progression big one x lo u d)) hit).trans (by norm_num)
  have v : 1-bias J ((X^(r*j))⁻¹) ≤ (1/100)^2 := by
    rw [bias_reverse s]
    exact w j (f.le.trans e) b
  have g := bias_step s (by norm_num) le_rfl (w i e a) v
  rw [show X^(r*i)*(X^(r*j))⁻¹ = X^(r*(i-j)) by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,← mul_add,Nat.sub_add_cancel f.le]] at g
  exact g

end Front
end BGT.Gap.Power.Rotations
