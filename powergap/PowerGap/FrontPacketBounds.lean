/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpectralFamily

/-! Second moment of the lower spectral piece and mass of the compressed upper piece. -/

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


omit [FiniteDimensional ℝ E] in
theorem decomp_diag (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i) :
    Decomposes W univ (weighted f w₀) := by
  classical
  have e : W = packet univ (weighted f w₀) := by
    apply basis_ext f
    intro i
    rw [diag.eval,weighted_at f nn,ite_eq_left (mem_univ _)]
  rw [e]
  intro x y
  rw [packet,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => by rw [rankOne_apply,real_inner_smul_left]

theorem packet_low (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i)
    (lo : ∀ i ∉ u, w₀ i ≤ θ) (tp : 0 ≤ θ) (tr : ∑ i, w₀ i ≤ 1) :
    ‖vec (W-packet u (weighted f w₀))‖^2 ≤ θ := by
  classical
  rw [vec_norm f]
  refine le_trans ?_ (mul_le_of_le_one_right tp tr)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_apply,diag.eval,weighted_at f nn]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sub_self,norm_zero]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg tp (nn i)
  rw [ite_eq_right h,sub_zero,norm_smul,f.orthonormal.norm_eq_one,mul_one,
    Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (lo i h) (nn i)

theorem vec_dyad (x : E) : ‖vec (rankOne ℝ x x)‖ = ‖x‖^2 := by
  rw [← mat_pure,vec_mat,norm_tmul,sq]

omit [Fintype ι] in
theorem packet_upper (u : Finset ι) (y : ι → E) :
    ‖vec (packet u y)‖ ≤ ∑ i ∈ u, ‖y i‖^2 := by
  rw [packet,vec_total]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => vec_dyad _)


end Front
end BGT.Gap.Power.Rotations
