/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramStep

/-! The fourth moment is controlled uniformly in the dimension by the second moments of the sum and its adjoint. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem cut_four {U : V →L[ℝ] V} (h : ‖U‖ ≤ 2) (x : V) :
    ‖U x‖^2 ≤ 4*‖x‖^2 := by
  have e := (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq (by ring)

theorem Centered.extra (h : Centered p D) (x : V) (n : ℕ) {a : A} (ha : a ∈ p.supp) :
    (p.batch n).avg (fun b =>
        ‖acc D n b x‖^2 + ‖acc D n b (gramVec (D a) x)‖^2 +
        4*‖adjoint (acc D n b) (D a x)‖^2 +
        4*‖adjoint (D a) (acc D n b x)‖^2 + 2*‖gramVec (D a) x‖^2) ≤
      (196*n+32)*‖x‖^2 := by
  have r := cut_four (h.bound a ha) x
  have v : ‖gramVec (D a) x‖^2 ≤ 16*‖x‖^2 := by
    unfold gramVec
    linarith only [cut_four (h.star.bound a ha) (D a x),r]
  have m : (p.batch n).avg (fun b => ‖adjoint (D a) (acc D n b x)‖^2) ≤
      4*(4*n*‖x‖^2) := by
    refine ((p.batch n).mono (fun b _ => cut_four (h.star.bound a ha) (acc D n b x))).trans ?_
    rw [Pool.mul]
    exact mul_le_mul_of_nonneg_left (h.second_le x n) (by norm_num)
  rw [Pool.add,Pool.add,Pool.add,Pool.add,Pool.const,Pool.mul,Pool.mul]
  simp only [acc_star]
  linarith only [h.second_le x n,h.second_le (gramVec (D a) x) n,
    h.star.second_le (D a x) n,m,v,
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem Centered.fourth (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖gramVec (acc D n b) x‖^2) ≤ 100*n^2*‖x‖^2 := by
  induction n with
  | zero => simp [draw_zero,gramVec,acc]
  | succ n ih =>
    rw [draw_succ]
    refine ((p.batch n).mono (fun b _ => h.step (acc D n b) x)).trans ?_
    rw [Pool.add,Pool.swap (p.batch n) p]
    refine (add_le_add ih (p.bound (fun a ha => h.extra x n ha))).trans ?_
    rw [Nat.cast_succ]
    linarith only [sq_nonneg ‖x‖,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖x‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
