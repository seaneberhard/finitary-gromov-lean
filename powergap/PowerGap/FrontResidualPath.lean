/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPathEnergy

/-! An ordered product of projections whose range is almost in every exceptional subspace after taking the adjoint. -/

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


def Residual (D : Finset (Rot E)) (Q : Submodule ℝ E) (P : E →L[ℝ] E) (ε : ℝ) :=
  ∀ V ∈ D, ‖P*tilted Qᗮ V‖ ≤ ε

theorem residual_path (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (p : 0 ≤ δ) (k : ℕ) (cost : dR E < (k:ℝ)*δ^2) :
    ∃ n ≤ k, ∃ M, ProjectionPath D Q n M ∧ Residual D Q M δ := by
  by_contra! h
  have c (j : ℕ) (hj : j ≤ k) :
      ∃ M, ProjectionPath D Q j M ∧ ‖vec M‖^2+(j:ℝ)*δ^2 ≤ dR E := by
    induction j with
    | zero =>
      refine ⟨_,.start,?_⟩
      rw [vec_square,adjoint_one,mul_one,realTr_one,Nat.cast_zero,zero_mul,add_zero]
    | succ j ih =>
      obtain ⟨M,u,v⟩ := ih (by omega)
      have r := h j (by omega) M u
      unfold Residual at r
      push Not at r
      obtain ⟨V,a,b⟩ := r
      have l := pow_le_pow_left₀ p (b.le.trans (norm_lt_vec _)) 2
      refine ⟨_,.step a u,?_⟩
      rw [Nat.cast_succ]
      linarith only [v,l,path_energy Q M V]
  obtain ⟨M,_,a⟩ := c k le_rfl
  exact cost.not_ge ((le_add_of_nonneg_left (sq_nonneg _)).trans a)

end Front
end BGT.Gap.Power.Rotations
