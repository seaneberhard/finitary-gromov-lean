/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallProjection

/-! Replacing a letter with its projection in a pair of traces costs the normalized rank loss twice. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

def tracePair (S B M D : E →L[ℝ] E) := tau (adjoint S*M) * tau (B*S*D)

def adjustedPair (S B M D : E →L[ℝ] E) :=
  tracePair S B M D - (dR E)⁻¹ * tau (B * adjoint (M*adjoint S) * S * D)

theorem tracePair_change (x : Thin (S-A) ε) (s : ‖S‖ ≤ 1) (a : ‖A‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |tracePair S B M D - tracePair A B M D| ≤ 2*ε := by
  have h : |tau (adjoint S*M)-tau (adjoint A*M)| ≤ ε := by
    rw [← map_sub,← sub_mul,← map_sub,tau_comm]
    exact x.adj M m
  have l : |tau (B*S*D)-tau (B*A*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← mul_sub]
    exact x.sandwich y d
  have aux {u v q r : ℝ} (p : |u-q| ≤ ε) (f : |v-r| ≤ ε) (w : |v| ≤ 1) (z : |q| ≤ 1) :
      |u*v-q*r| ≤ 2*ε := by
    rw [show u*v-q*r = (u-q)*v+q*(v-r) by ring,two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) w).trans p
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) z).trans f
  exact aux h l (trace_small (mul_small y s) d) (trace_small ((adjoint.norm_map _).le.trans a) m)

theorem adjustedPair_change (p : ‖P‖ ≤ 1) (x : Thin (1-P) ε) (s : ‖S‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    |adjustedPair (P*S) B M D - tracePair S B M D| ≤ 2*ε+(dR E)⁻¹ := by
  have q : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using x.right s
  have a := mul_small p s
  have f := tracePair_change q s a y m d
  rw [abs_sub_comm] at f
  rw [adjustedPair,sub_right_comm]
  refine (abs_sub _ _).trans (add_le_add f ?_)
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (dR_nonneg E)) (trace_small
    (mul_small (mul_small y ((adjoint.norm_map _).le.trans
      (mul_small m ((adjoint.norm_map _).le.trans a)))) a) d)

end Sketch
end BGT.Gap.Power.Rotations
