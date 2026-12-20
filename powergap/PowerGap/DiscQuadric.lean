/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscBilinear

/-! The first moment of a square Hankel sum for a matrix coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}

theorem rect_bound (a : m ≤ N) (l : m ≤ 2^h)
    {v u : ℕ → E} {f : ℕ → ℝ} (p : ∀ i j, f (i+j) = ⟪v i,u j⟫)
    (q : ∀ i, ‖v i‖ ≤ 1) (r : ∀ j, ‖u j‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖hankelSq m f (z₀ k)‖ ≤ ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  let e := stdOrthonormalBasis ℝ E
  have L := vector_energy e a l q w
  have R := vector_energy e a l r w
  have A (k : ℕ) :
      2*‖hankelSq m f (z₀ k)‖ ≤ (∑ t, ‖realPoly m (fun i => ⟪e t,v i⟫) (z₀ k)‖^2) +
        (∑ t, ‖realPoly m (fun j => ⟪e t,u j⟫) (z₀ k)‖^2) := by
    rw [rect_decomp e p,← sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [norm_mul,← mul_assoc]
    exact two_mul_le_add_sq _ _
  have B := sum_le_sum (s := range N) (fun k _ => A k)
  rw [← mul_sum,sum_add_distrib] at B
  linarith only [B,L,R]

def powerCoeff (T : E →L[ℝ] E) (x y : E) (j : ℕ) := ⟪x,(T^j) y⟫

theorem coeff_rect (a : m ≤ N) (l : m ≤ 2^h)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖hankelSq m (powerCoeff T x y) (z₀ k)‖ ≤ ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  apply rect_bound a l (v := fun i => adjoint (T^i) x) (u := fun j => (T^j) y) _ _ _ w
  · intro i j
    rw [powerCoeff,pow_add,adjoint_inner_left]
    rfl
  · intro i
    refine ((adjoint (T^i)).le_opNorm x).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_small q _)).trans r
  intro j
  exact ((T^j).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q _)).trans s)
end Disc

end Sketch
end BGT.Gap.Power.Rotations
