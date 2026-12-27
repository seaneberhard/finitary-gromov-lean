/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalSpread

/-! Consecutive commutators when the first word is small only in normalized Hilbert--Schmidt norm. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem hs_left (M N : E →L[ℝ] E) : ‖vec (M*N)‖^2 ≤ ‖M‖^2 * ‖vec N‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  rw [vec_norm e,vec_norm e,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm (N (e i))) 2

theorem hs_right (M N : E →L[ℝ] E) : ‖vec (M*N)‖^2 ≤ ‖N‖^2 * ‖vec M‖^2 := by
  rw [← vec_adjoint (M*N),transpose_mul]
  exact (hs_left _ _).trans_eq (by rw [adjoint.norm_map,vec_adjoint])

theorem hs_pair (X : Rot E) (M : E →L[ℝ] E) :
    ‖vec M‖^2 ≤ 2*realTr (adjoint M*(op X*M)) + ‖M‖^2*‖vec (offset X)‖^2 := by
  have g := hs_right (offset X) M
  have h := (abs_le.mp (abs_real_inner_le_norm (vec M) (vec (offset X*M)))).1
  have p := sq_nonneg (‖vec M‖ - ‖vec (offset X*M)‖)
  rw [show vec (offset X*M) = vec (op X*M) - vec M by
    rw [offset,sub_mul,one_mul,vec_sub],inner_sub_right,real_inner_self_eq_norm_sq,
    vec_trace,← vec_sub,show op X*M-M = offset X*M by rw [offset,sub_mul,one_mul]] at h
  change -(‖vec M‖*‖vec (offset X*M)‖) ≤ _ at h
  linarith only [g,h,p]

theorem energy_reverse (h : EnergyBound (turnComm X Y) ε)
    (v : ‖vec (offset X)‖^2 ≤ dR E/8)
    (p : 0 < dR E) :
    ‖offset (turnComm X Y)‖^2 ≤ 16*commError (op (turnComm X Y)) Y + 2*ε := by
  let A := offset (turnComm X Y)
  have t := comm_pairing X Y (adjoint A)
  rw [commError_adjoint] at t
  have b := hs_pair X A
  have e := mul_le_mul_of_nonneg_left v (sq_nonneg ‖A‖)
  unfold EnergyBound at h
  unfold A at b e t
  rw [error_offset] at t
  apply le_of_mul_le_mul_left _ p
  linarith only [t,h,b,e]

end Front
end BGT.Gap.Power.Rotations
