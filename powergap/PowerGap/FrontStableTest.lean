/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRotationTail

/-! Approximate left invariance at a prescribed order for one isometry. -/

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


def StableTest (μ : Law E) (X : Rot E) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |μ.mean (testProd z w) - μ.mean (fun U => testProd z w (X*U))| ≤ δ

omit [FiniteDimensional ℝ E]

theorem prod_test (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1) (U : Rot E) :
    ‖testProd z w₁ U‖ ≤ 1 := by
  rw [testProd,Real.norm_eq_abs,abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => (inner_estimate _ (b i)).trans ((U.norm_map _).le.trans (a i)))).trans_eq (by simp)

theorem prod_move (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1)
    (rp : 0 ≤ ρ) (ord : Fintype.card Ω ≤ k) (close : ‖op X-op Y‖ ≤ ρ) :
    ‖testProd z w₁ X-testProd z w₁ Y‖ ≤ (k:ℝ)*ρ := by
  have e := product_change univ
    (fun i => ⟪X (z i),w₁ i⟫) (fun i => ⟪Y (z i),w₁ i⟫)
    rp zero_le_one (fun i => (inner_estimate _ (b i)).trans ((X.norm_map _).le.trans (a i)))
      (fun i => (inner_estimate _ (b i)).trans ((Y.norm_map _).le.trans (a i))) fun i => by
        rw [← inner_sub_left,one_mul]
        exact (inner_estimate _ (b i)).trans (((op X-op Y).le_opNorm (z i)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (a i)).trans close))
  rw [card_univ,one_pow,mul_one] at e
  rw [Real.norm_eq_abs]
  exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) rp)

theorem stable_basic (a : μ.Compares D ρ ε β) (p : 0 ≤ ε) (r : 0 ≤ ρ)
    (x : X ∈ D) (k : ℕ) :
    StableTest μ X k (2*ε+(1+ε)*(k*ρ)+2*β) := by
  intro I _ ord z w l m
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact a.vector p x (prod_test l m) (fun _ _ => prod_move l m r ord) (by positivity)

end Front
end BGT.Gap.Power.Rotations
