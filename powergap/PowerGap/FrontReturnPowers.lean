/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnDistance

/-! Following the powers on a fixed summand and paying the complementary rank once. -/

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

omit [DecidableEq (Rot E)]


omit [FiniteDimensional ℝ E] in
theorem contract_powers [Nontrivial E] (u : ‖N‖ ≤ 1) (i : ℕ) : ‖N^i‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) u)

theorem powers_near [Nontrivial E] (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖(op (X^i)-N^i)*P.starProjection‖ ≤ (i:ℝ)*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    have f : Commute P.starProjection N := j
    have h : (op (X^(i+1))-N^(i+1))*P.starProjection =
        op X*((op (X^i)-N^i)*P.starProjection)+(op X-N)*P.starProjection*N^i := by
      rw [pow_succ',pow_succ',map_mul op, mul_assoc (op X-N),(f.pow_right i).eq,
        ← mul_assoc,← mul_assoc,← add_mul,mul_sub,sub_mul (op X) N]
      abel
    rw [h,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op X)).trans ih)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract_powers u i)).trans b)

theorem powers_frame [Nontrivial E] (g : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E) (tp : 0 < t)
    (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖frame (op (X^i)-N^i)‖^2 ≤ 2*((i:ℝ)*ε) + ((t:ℝ)^50000)⁻¹*4 := by
  let A := op (X^i)-N^i
  have h : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (contract_powers u _)).trans_eq (by norm_num))
  have r : ‖adjoint A‖ ≤ 2 := (adjoint.norm_map _).le.trans h
  have x : ‖adjoint A*A*P.starProjection‖ ≤ 2*((i:ℝ)*ε) := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul r (powers_near u j b i) (norm_nonneg _) (by norm_num))
  have v : ‖adjoint A*A‖ ≤ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul r h (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rw [frame_square]
  exact (le_abs_self _).trans ((trace_near g tp x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity))))

end Front
end BGT.Gap.Power.Rotations
