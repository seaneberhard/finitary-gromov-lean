/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IndependentBatch

/-! Center finite samples of orthogonal operators. Both sums and adjoint sums have zero cross terms. -/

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
theorem Pool.apply (p : Pool A) (D : A → V →L[ℝ] V) (x : V) :
    p.avg (fun a => D a x) = (p.avg D) x := by
  simp only [avg,sum_apply,smul_apply]

theorem Pool.star (p : Pool A) (D : A → V →L[ℝ] V) :
    p.avg (fun a => adjoint (D a)) = adjoint (p.avg D) := by
  simp only [avg,map_sum,map_smulₛₗ,starRingEnd_apply,star_trivial]

structure Centered (p : Pool A) (D : A → V →L[ℝ] V) : Prop where
  vanish : p.avg D = 0
  bound : ∀ a ∈ p.supp, ‖D a‖ ≤ 2

omit [FiniteDimensional ℝ V] in
theorem Centered.on_vec (h : Centered p D) (x : V) : p.avg (fun a => D a x) = 0 := by
  rw [p.apply,h.vanish,zero_apply]

theorem Centered.star (h : Centered p D) : Centered p (fun a => adjoint (D a)) where
  vanish := by rw [p.star,h.vanish,map_zero]
  bound a ha := (adjoint.norm_map _).trans_le (h.bound a ha)

def acc (D : A → V →L[ℝ] V) : (n : ℕ) → Batch A n → V →L[ℝ] V
  | 0, _ => 0
  | n+1, y => acc D n y.1 + D y.2

theorem acc_star (D : A → V →L[ℝ] V) (n : ℕ) (z : Batch A n) :
    adjoint (acc D n z) = acc (fun a => adjoint (D a)) n z := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc,map_add,ih]

omit [FiniteDimensional ℝ V] in
theorem Centered.second (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) =
      n*p.avg (fun a => ‖D a x‖^2) := by
  induction n with
  | zero => simp [draw_zero,acc]
  | succ n ih =>
    rw [draw_succ]
    simp only [acc,add_apply,p.orthogonal _ _ (h.on_vec x),Pool.add,Pool.const,
      ih,Nat.cast_succ,add_mul,one_mul]

omit [FiniteDimensional ℝ V] in
theorem Centered.second_le (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) ≤ 4*n*‖x‖^2 := by
  rw [h.second,mul_comm (4:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine p.bound fun a ha => ?_
  have e := ((D a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.bound a ha) (norm_nonneg x))
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
