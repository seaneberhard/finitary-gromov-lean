/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BasisMeans

/-! The averaged conditional second moment at one input vector, with monotonicity and Lipschitz constants independent of the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

def interim (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) :=
  ∫ g, matrixAt ν L x M g ∂stdGaussian F

theorem matrix_int (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Integrable (matrixAt ν L x M) (stdGaussian F) :=
  unit_integrable ((output_cont ν lp.le p M).comp
    (reward_cont lp)).aestronglyMeasurable (fun g => output_le ν L M (reward L g) p)

omit [BorelSpace F] in
theorem interim_le (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    ‖interim ν L x M‖ ≤ 1 :=
  integral_uniform (fun g => output_le ν L M (reward L g) p)

theorem interim_inner (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ⟪interim ν L x M,N⟫ = ∫ g, ⟪matrixAt ν L x M g,N⟫ ∂stdGaussian F :=
  inner_avg (matrix_int ν lp p M) _

theorem interim_id (ν : Law F) (lp : 0 < L) (p : ‖x‖ = 1) (M : F ⊗[ℝ] F) :
    ⟪interim ν L x M,vec (1 : F →L[ℝ] F)⟫ = 1 := by
  rw [interim_inner ν lp p.le]
  simp [matrixAt,output,second_id,p]

theorem interim_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ‖interim ν L x M-interim ν L x N‖ ≤ 4*L*‖M-N‖ :=
  integral_difference (matrix_int ν lp p M) (matrix_int ν lp p N)
    (fun g => output_change_penalty ν lp.le p (reward L g) M N)

theorem interim_mono (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ⟪interim ν L x M-interim ν L x N,M-N⟫ ≤ 0 := by
  rw [inner_sub_left,interim_inner ν lp p,interim_inner ν lp p,sub_nonpos]
  apply integral_mono ((matrix_int ν lp p M).inner_const _) ((matrix_int ν lp p N).inner_const _)
  intro g
  exact sub_nonpos.mp ((inner_sub_left _ _ _).ge.trans
    (output_mono ν lp x (reward L g) M N))

end Sketch
end BGT.Gap.Power.Rotations
