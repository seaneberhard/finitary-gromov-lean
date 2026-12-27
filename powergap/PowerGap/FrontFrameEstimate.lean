/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNearScalar

/-! Product bounds in the normalized Hilbert–Schmidt norm. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}


theorem frame_right_bound (M N : E →L[ℝ] E) : ‖frame (M*N)‖ ≤ ‖frame M‖*‖N‖ := by
  by_cases m : N = 0
  · rw [m,mul_zero,norm_zero,mul_zero]
    exact (frame_small _).trans_eq norm_zero
  have p := norm_pos_iff.mpr m
  have b : ‖‖N‖⁻¹ • N‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']
  have h := vec_right_contraction M b
  rw [mul_smul_comm,vec_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    inv_mul_le_iff₀ p,mul_comm ‖N‖] at h
  rw [frame,frame,norm_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem frame_complement [Nontrivial E] (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (m : ‖N‖ ≤ ‖M‖)
    (q : ‖vec (M-N)‖^2 ≤ dR E*(9*a)^2+dR Q*‖M-N‖^2) :
    ‖frame (M-N)‖ ≤ 9*a+‖M‖/50 := by
  have r := (norm_sub_le M N).trans (show ‖M‖+‖N‖ ≤ 2*‖M‖ by linarith only [m])
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r 2) (dR_nonneg Q)
  have u := mul_le_mul_of_nonneg_right small (sq_nonneg ‖M‖)
  have dp := dR_pos (E:=E)
  have w := mul_nonneg dp.le (mul_nonneg p (norm_nonneg M))
  rw [vec_scale] at q
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  linarith only [q,v,u,w]

theorem scalar_residual [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op X) a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ ‖offset X‖ ∧
      ‖frame (offset X-N)‖ ≤ 9*a+‖offset X‖/50 := by
  obtain ⟨N,l,m,b⟩ := uniform_scalar s f dim p (outside_subtract u (scalar_one J K))
  exact ⟨N,l,m,frame_complement small p m b⟩

end Front
end BGT.Gap.Power.Rotations
