/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DefectOperator
public import PowerGap.JointSample
public import PowerGap.Tilt

/-! Scaling the symmetric first moment test to unnormalized squared displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def Mixes (law : Law E) (r : ℝ) : Prop :=
  ∀ B M : E →L[ℝ] E, ‖B‖ ≤ 4 → ‖M‖ ≤ 4 → adjoint M = M →
    law.mean (fun U => tau (B*spun M U)) ≤ tau B * tau M + 16*r^2

omit [FiniteDimensional ℝ E] in
theorem quarter (h : ‖B‖ ≤ 4) : ‖(1/4:ℝ) • B‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem scaled_mean (law : Law E) (B M : E →L[ℝ] E) :
    law.mean (fun U => tau (((1/4:ℝ) • B)*spun ((1/4:ℝ) • M) U)) =
      (1/4:ℝ)*((1/4:ℝ)*law.mean (fun U => tau (B*spun M U))) := by
  simp only [spun,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,law.factor]

variable {t i h q : ℕ} {big : 2400001 ≤ t} {Q : Submodule ℝ E}
  {A : Type} [Finite A] [DecidableEq (Rot E)] {s : Finset A} {R : A → Rot E}
  {J K : E →L[ℝ] E}

theorem mixes_of_design (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (tiny : 64*(dR Q+1)*(dR E)⁻¹ ≤ r^2) : Mixes law r := by
  let := Ready.nontrivial p
  intro B M b m s
  have a : adjoint ((1/4:ℝ) • M) = (1/4:ℝ) • M := by
    rw [map_smulₛₗ,conj_trivial,s]
  have e := (le_abs_self _).trans ((d.linear p (quarter m) a (quarter b)).trans tiny)
  rw [scaled_mean,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
