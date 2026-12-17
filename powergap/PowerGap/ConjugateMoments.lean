/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LoopEquation

/-! Reversibility gives the two convolution bounds for exactly the same pair of matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

theorem adj_op_inv (U : Rot E) : adjoint (op U) = op U⁻¹ := counit _

theorem spun_one (U : Rot E) : spun 1 U = 1 := by
  rw [spun,mul_one,adj_op_inv,← map_mul,mul_inv_cancel,map_one]

theorem spun_mul (X Y : E →L[ℝ] E) (U : Rot E) : spun (X*Y) U = spun X U*spun Y U := by
  have h : adjoint (op U)*op U = 1 := by rw [adj_op_inv,← map_mul,inv_mul_cancel,map_one]
  rw [spun,spun,spun,mul_assoc (op U*X),← mul_assoc (adjoint (op U)),
    ← mul_assoc (adjoint (op U)),h,one_mul]
  simp only [mul_assoc]

theorem spun_pow (X : E →L[ℝ] E) (U : Rot E) (m : ℕ) : spun (X^m) U = (spun X U)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,spun_one]
  | succ m ih => rw [pow_succ,spun_mul,ih,← pow_succ]

theorem spun_cancel (X : E →L[ℝ] E) (U : Rot E) : spun (spun X U⁻¹) U = X := by
  rw [spun,spun,adj_op_inv,adj_op_inv,inv_inv,← mul_assoc,← mul_assoc,
    ← map_mul,mul_inv_cancel,map_one,one_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem moments_spin (s : ScalarList J K) (h : Commute J (op U)) (X Y : E →L[ℝ] E) :
    momentsOf J (spun X U) (spun Y U) = momentsOf J X Y := by
  funext i j
  rw [momentsOf,momentsOf,← spun_mul,← spun_pow,← spun_pow,← spun_mul,
    ctau_spin h.eq (scalar_skew (scalar_cases s).1)]

theorem reversed_equations {ε : ℝ} (s : ScalarList J K)
    (x : Commute J X) (z : Commute J Z) (h : Commute J (op U))
    (v : GoodTrace L ε (units4 J K) Z X U⁻¹) :
    Meets L (2*ε) (momentsOf J (spun Z U) X) (momentsOf J X (spun Z U)) := by
  have j := scalar_skew (scalar_cases s).1
  have c := commute_adj h j
  rw [adj_op_inv] at c
  have w := v.meets s z (commute_spun c j x)
  rw [← moments_spin s h Z (spun X U⁻¹),← moments_spin s h (spun X U⁻¹) Z,spun_cancel] at w
  exact w

theorem moments_zero (J X Y : E →L[ℝ] E) (k : ℕ) :
    momentsOf J X Y 0 k = ctau J ((X*Y)^k) := by rw [momentsOf,pow_zero,one_mul]

theorem moments_swap (s : ScalarList J K) (x : Commute J X) (Y : E →L[ℝ] E) (k : ℕ) :
    momentsOf J Y X 0 k = momentsOf J X Y 0 k := by
  rw [moments_zero,moments_zero,ctau_swap s x]

theorem moments_bound (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (m k : ℕ) :
    ‖momentsOf J X Y m k‖ ≤ 1 :=
  ctau_small s (mul_small (pow_small x m) (pow_small (mul_small x y) k))

theorem moments_base (J X Y : E →L[ℝ] E) (m : ℕ) :
    momentsOf J X Y m 0 = ctau J (X^m) := by rw [momentsOf,pow_zero,mul_one]

end Sketch
end BGT.Gap.Power.Rotations
