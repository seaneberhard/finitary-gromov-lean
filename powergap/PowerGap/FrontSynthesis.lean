/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleSides

/-! Synthesis in the three input coordinates of the double contraction. -/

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


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}


variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (g : D₀ → ℝ)

def lin (b : OrthonormalBasis D₀ ℝ E) (f : D₀ → ℝ) := ∑ i, f i • b i

omit [FiniteDimensional ℝ E] in
theorem lin_entry (i : D₀) : ⟪b₀ i,lin b₀ g⟫ = g i := by
  classical
  rw [lin,inner_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,b₀.orthonormal.norm_eq_one,
      one_pow,mul_one]
  intro j _ h
  rw [real_inner_smul_right,b₀.orthonormal.2 (Ne.symm h),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem lin_norm : ‖lin b₀ g‖^2 = ∑ i, g i^2 := by
  rw [← b₀.sum_sq_inner_right (lin b₀ g)]
  simp only [lin_entry]

theorem double_first_vector (j k : D₀) :
    ∑ i, g i • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (lin b₀ g) := by
  simp only [lin,map_sum,map_smul,double_vector]

theorem double_second_vector (i k : D₀) :
    ∑ j, g j • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] lin b₀ g)) (b₀ i) := by
  simp only [lin,tmul_sum,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

theorem double_third_vector (i j : D₀) :
    ∑ k, g k • doubleRow b₀ z i j k =
      mat (mat (raw z) (lin b₀ g ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [lin,sum_tmul,TensorProduct.smul_tmul,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

end Front
end BGT.Gap.Power.Rotations
