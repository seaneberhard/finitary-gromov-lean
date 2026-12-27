/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontStableTest

/-! Transport of a product test through left and right composition. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]


theorem prod_after (X Y : Rot E) (z w : Ω → E) :
    testProd z w (X*Y) = testProd z (fun i => X.symm (w i)) Y := by
  apply prod_congr rfl
  intro i _
  change ⟪X (Y (z i)),w i⟫ = _
  rw [← X.symm.inner_map_map,X.symm_apply_apply]

theorem StableTest.after (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (V*U)) -
      μ.mean (fun U => testProd z w₁ (V*(X*U)))| ≤ δ := by
  simp only [prod_after V]
  exact h ord z _ l fun i => (V.symm.norm_map _).le.trans (r i)

theorem StableTest.before (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (U*V)) -
      μ.mean (fun U => testProd z w₁ (X*(U*V)))| ≤ δ :=
  h ord (fun j => V (z j)) w₁ (fun j => (V.norm_map _).le.trans (l j)) r

theorem StableTest.mul (h : StableTest μ X k δ) (g : StableTest μ Y k η) :
    StableTest μ (X*Y) k (δ+η) := by
  intro I _ ord z w l r
  simp only [mul_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add (h ord z w l r) (g.after ord l r X))

theorem StableTest.weaken (h : StableTest μ X k δ) (o : l ≤ k) (e : δ ≤ η) :
    StableTest μ X l η :=
  by intro _ _ ord z w a b; exact (h (ord.trans o) z w a b).trans e

theorem StableTest.poly {F : Rot E → ℝ} (h : StableTest μ X k δ) (p : 0 ≤ δ)
    (o : l ≤ k) (u : PolyTest l a F) :
    |μ.mean F - μ.mean (fun U => F (X*U))| ≤ a*δ := by
  apply u (expect μ - (expect μ).comp (changeBy X)) _ p
  intro I _ m z w v n
  exact h (m.trans o) z w v n

end Front
end BGT.Gap.Power.Rotations
