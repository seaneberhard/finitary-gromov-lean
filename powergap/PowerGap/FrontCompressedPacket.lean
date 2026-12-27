/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPacketBounds

/-! Contraction of spectral packets on both sides. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}


omit [Fintype ι] in
theorem packet_image (T : E →L[ℝ] E) (u : Finset ι) (y : ι → E) :
    T * packet u y * adjoint T = packet u (fun i => T (y i)) := by
  rw [packet,packet,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ext x
  change T (rankOne ℝ (y i) (y i) (adjoint T x)) =
    rankOne ℝ (T (y i)) (T (y i)) x
  rw [rankOne_apply,rankOne_apply,adjoint_inner_right,map_smul]

omit [Fintype ι] in
theorem compress_packet {y : ι → E} (con : ‖T‖ ≤ 1)
    (lo : ‖vec (W-packet u y)‖^2 ≤ θ)
    (mass : ∑ i ∈ u, ‖T (y i)‖^2 ≤ μ) :
    ‖vec (T*W*adjoint T)‖^2 ≤ 2*μ^2 + 2*θ := by
  have k := packet_image T u y
  have h : T*W*adjoint T = packet u (fun i => T (y i)) + T*(W-packet u y)*adjoint T := by
    rw [mul_sub,sub_mul,k]
    abel
  have l := (vec_right_contraction (T*(W-packet u y)) ((adjoint.norm_map T).le.trans con)).trans
    (vec_left_contraction con _)
  rw [h,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((packet_upper u _).trans mass) _) (by norm_num)) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) l 2).trans lo) (by norm_num))


end Front
end BGT.Gap.Power.Rotations
